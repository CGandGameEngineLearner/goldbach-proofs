import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Group

/-!
# Conjugate duality and the two Asai signs

The two cosets determine an extension of the tensor action. Restricting
the tensor product universal property to invariant functionals identifies
the two twists with complementary sign spaces when two is invertible.
The change of representative acts on the second input of a pairing.
-/

namespace Liuxiv.AsaiSignInvolution

open scoped TensorProduct

variable {Γ : Type*} [Group Γ] {Λ : Subgroup Γ} {s : Γ}

/-- A subgroup with exactly two right cosets, with a chosen representative. -/
structure IndexTwoData {Γ : Type*} [Group Γ] (Λ : Subgroup Γ) (s : Γ) : Prop where
  not_mem : s ∉ Λ
  coset_cover : ∀ γ : Γ, γ ∈ Λ ∨ γ * s⁻¹ ∈ Λ

namespace IndexTwoData

theorem sq_mem (h : IndexTwoData Λ s) : s * s ∈ Λ := by
  have hm := (h.coset_cover s⁻¹).resolve_left (fun hx => h.not_mem (Λ.inv_mem_iff.mp hx))
  simpa using Λ.inv_mem hm

def sqElem (h : IndexTwoData Λ s) : Λ := ⟨s * s, h.sq_mem⟩

theorem conj_mem (h : IndexTwoData Λ s) {x : Γ} (hx : x ∈ Λ) : s * x * s⁻¹ ∈ Λ :=
  (h.coset_cover (s * x)).resolve_left fun ht => h.not_mem ((Λ.mul_mem_cancel_right hx).mp ht)

def conjAut (h : IndexTwoData Λ s) : Λ →* Λ where
  toFun x := ⟨s * x.1 * s⁻¹, h.conj_mem x.2⟩
  map_one' := Subtype.ext (show s * 1 * s⁻¹ = 1 by group)
  map_mul' x y := Subtype.ext (show s * (x.val * y.val) * s⁻¹ =
    s * x.val * s⁻¹ * (s * y.val * s⁻¹) by group)

theorem mul_left_mem (h : IndexTwoData Λ s) (h₀ : Λ) : IndexTwoData Λ (h₀.1 * s) where
  not_mem := fun ht => h.not_mem ((Λ.mul_mem_cancel_left h₀.2).mp ht)
  coset_cover γ := (h.coset_cover γ).imp_right fun ht => by
    rw [mul_inv_rev, ← mul_assoc]
    exact Λ.mul_mem ht (Λ.inv_mem h₀.2)

private theorem casesOnCosets (h : IndexTwoData Λ s) (γ : Γ) :
    ∃ a : Λ, γ = a.val ∨ γ = a.val * s := by
  rcases h.coset_cover γ with ha | ha
  · exact ⟨⟨γ, ha⟩, Or.inl rfl⟩
  · exact ⟨⟨_, ha⟩, Or.inr (inv_mul_cancel_right γ s).symm⟩

private theorem conj_sq (h : IndexTwoData Λ s) : h.conjAut h.sqElem = h.sqElem :=
  Subtype.ext (show s * (s * s) * s⁻¹ = s * s by group)

private theorem square_conj (h : IndexTwoData Λ s) (a : Λ) :
    h.sqElem * a = h.conjAut (h.conjAut a) * h.sqElem :=
  Subtype.ext (show s * s * a.val = s * (s * a.val * s⁻¹) * s⁻¹ * (s * s) by group)

variable {M : Type*} [Monoid M]

private noncomputable def onCosets (h : IndexTwoData Λ s) (f : Λ →* M) (t : M)
    (γ : Γ) : M := by
  classical
  exact if hx : γ ∈ Λ then f ⟨γ, hx⟩ else f ⟨_, (h.coset_cover γ).resolve_left hx⟩ * t

private theorem on_mem (h : IndexTwoData Λ s) (f : Λ →* M) (t : M) (a : Λ) :
    h.onCosets f t a = f a := by
  unfold onCosets
  split
  · rfl
  · exact absurd a.property (by assumption)

private theorem on_other (h : IndexTwoData Λ s) (f : Λ →* M) (t : M) (a : Λ) :
    h.onCosets f t (a.val * s) = f a * t := by
  unfold onCosets
  split
  · next ha => exact (h.not_mem ((Λ.mul_mem_cancel_left a.2).mp ha)).elim
  · congr 2
    exact Subtype.ext (mul_inv_cancel_right _ _)

/-- The square relation and the conjugation relation suffice for extension. -/
private noncomputable def extend (h : IndexTwoData Λ s) (f : Λ →* M) (t : M)
    (hs : t * t = f h.sqElem) (hc : ∀ a, t * f a = f (h.conjAut a) * t) : Γ →* M where
  toFun := h.onCosets f t
  map_one' := (h.on_mem f t 1).trans (map_one _)
  map_mul' := by
    intro x y
    obtain ⟨a, ha⟩ := h.casesOnCosets x
    obtain ⟨b, hb⟩ := h.casesOnCosets y
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [← Subgroup.coe_mul, on_mem, on_mem, on_mem, map_mul]
    · rw [← mul_assoc, ← Subgroup.coe_mul, on_other, on_mem, on_other, map_mul, mul_assoc]
    · have he : a.val * s * b.val = (a * h.conjAut b).val * s := by
        change _ = a.val * (s * b.val * s⁻¹) * s
        group
      rw [he, on_other, on_other, on_mem, map_mul, mul_assoc, ← hc, mul_assoc]
    · have he : a.val * s * (b.val * s) = (a * h.conjAut b * h.sqElem).val := by
        change _ = a.val * (s * b.val * s⁻¹) * (s * s)
        group
      rw [he, on_mem, on_other, on_other, map_mul, map_mul, ← hs]
      rw [← mul_assoc (f a * t) (f b) t, mul_assoc (f a) t (f b), hc]
      simp only [mul_assoc]

private theorem extend_rep (h : IndexTwoData Λ s) (f : Λ →* M) (t : M)
    (hs : t * t = f h.sqElem) (hc : ∀ a, t * f a = f (h.conjAut a) * t) :
    h.extend f t hs hc s = t := by
  have e := h.on_other f t 1
  rw [Subgroup.coe_one, one_mul, map_one, one_mul] at e
  exact e

/-- The character of the quotient of order two, with values in arbitrary units. -/
noncomputable def quadChar {k : Type*} [CommRing k] (h : IndexTwoData Λ s) : Γ →* kˣ :=
  h.extend 1 (-1) (by simp) (by intro a; simp)

theorem quadChar_mem {k : Type*} [CommRing k] (h : IndexTwoData Λ s) (a : Λ) :
    h.quadChar (k := k) a = 1 := h.on_mem 1 (-1) a

theorem quadChar_rep {k : Type*} [CommRing k] (h : IndexTwoData Λ s) :
    h.quadChar (k := k) s = -1 := h.extend_rep 1 (-1) (by simp) (by intro a; simp)

theorem quadChar_not_mem {k : Type*} [CommRing k] (h : IndexTwoData Λ s)
    {γ : Γ} (hγ : γ ∉ Λ) : h.quadChar (k := k) γ = -1 := by
  obtain ⟨a, rfl | rfl⟩ := h.casesOnCosets γ
  · exact absurd a.property hγ
  · rw [map_mul, h.quadChar_mem, h.quadChar_rep, one_mul]

end IndexTwoData

section Pairings

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]

private theorem rep_mul {H : Type*} [Monoid H] (ρ : H →* Module.End k V)
    (a b : H) (x : V) : ρ (a * b) x = ρ a (ρ b x) := by
  rw [map_mul]
  rfl

private theorem rep_one {H : Type*} [Monoid H] (ρ : H →* Module.End k V)
    (x : V) : ρ 1 x = x := by
  rw [map_one]
  rfl

/-- Pairings invariant under the action on one factor and its conjugate on the other. -/
def conjDualForms (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V) :
    Submodule k (V →ₗ[k] V →ₗ[k] k) where
  carrier := {B | ∀ (x : Λ) (v w : V), B (ρ x v) (ρ (h.conjAut x) w) = B v w}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hb hc x v w => congrArg₂ (· + ·) (hb x v w) (hc x v w)
  smul_mem' := fun a _ hb x v w => congrArg (a * ·) (hb x v w)

private theorem form_ext {h : IndexTwoData Λ s} {ρ : Λ →* Module.End k V}
    {B C : conjDualForms h ρ} (he : ∀ v w : V, B.val v w = C.val v w) : B = C :=
  Subtype.ext (LinearMap.ext fun v => LinearMap.ext (he v))

/-- Twisted transposition by the chosen representative. -/
def signInvolution (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V) :
    Module.End k (conjDualForms h ρ) where
  toFun B := ⟨B.val.flip.comp (ρ h.sqElem), by
    intro x v w
    change B.val (ρ (h.conjAut x) w) (ρ h.sqElem (ρ x v)) = B.val w (ρ h.sqElem v)
    rw [← rep_mul, h.square_conj, rep_mul]
    exact B.property _ _ _⟩
  map_add' _ _ := form_ext fun _ _ => rfl
  map_smul' _ _ := form_ext fun _ _ => rfl

theorem signInvolution_apply (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V)
    (B : conjDualForms h ρ) (v w : V) :
    (signInvolution h ρ B).1 v w = B.1 w (ρ h.sqElem v) := rfl

theorem signInvolution_involutive (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V)
    (B : conjDualForms h ρ) : signInvolution h ρ (signInvolution h ρ B) = B := by
  apply form_ext
  intro v w
  rw [signInvolution_apply, signInvolution_apply]
  have he := B.property h.sqElem v w
  rw [h.conj_sq] at he
  exact he

theorem signInvolution_eq_smul_iff (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V)
    (B : conjDualForms h ρ) {ε : k} (hε : ε * ε = 1) :
    signInvolution h ρ B = ε • B ↔ ∀ v w : V, B.1 w v = ε * B.1 v (ρ h.sqElem w) := by
  constructor
  · intro he v w
    change B.1 w v = ε * (signInvolution h ρ B).1 w v
    rw [he]
    change B.1 w v = ε * (ε * B.1 w v)
    rw [← mul_assoc, hε, one_mul]
  · intro he
    apply form_ext
    intro v w
    change B.1 w (ρ h.sqElem v) = ε * B.1 v w
    rw [he w v, ← mul_assoc, hε, one_mul]

private def transport {t : Γ} (h : IndexTwoData Λ s) (h' : IndexTwoData Λ t)
    (ρ : Λ →* Module.End k V) (a : Λ)
    (ha : ∀ x, a * h'.conjAut x = h.conjAut x * a) :
    conjDualForms h ρ →ₗ[k] conjDualForms h' ρ where
  toFun B := ⟨B.val.compl₂ (ρ a), by
    intro x v w
    change B.val (ρ x v) (ρ a (ρ (h'.conjAut x) w)) = B.val v (ρ a w)
    rw [← rep_mul, ha, rep_mul]
    exact B.property x _ _⟩
  map_add' _ _ := form_ext fun _ _ => rfl
  map_smul' _ _ := form_ext fun _ _ => rfl

/-- Changing the coset representative by left multiplication shifts the second input. -/
def changeRepEquiv (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V) (h₀ : Λ) :
    conjDualForms h ρ ≃ₗ[k] conjDualForms (h.mul_left_mem h₀) ρ where
  toLinearMap := transport h (h.mul_left_mem h₀) ρ h₀⁻¹ (by
    intro x
    apply Subtype.ext
    change h₀.val⁻¹ * (h₀.val * s * x.val * (h₀.val * s)⁻¹) =
      s * x.val * s⁻¹ * h₀.val⁻¹
    group)
  invFun := transport (h.mul_left_mem h₀) h ρ h₀ (by
    intro x
    apply Subtype.ext
    change h₀.val * (s * x.val * s⁻¹) =
      h₀.val * s * x.val * (h₀.val * s)⁻¹ * h₀.val
    group)
  left_inv := by
    intro B
    apply form_ext
    intro v w
    change B.val v (ρ h₀⁻¹ (ρ h₀ w)) = B.val v w
    rw [← rep_mul, inv_mul_cancel, rep_one]
  right_inv := by
    intro B
    apply form_ext
    intro v w
    change B.val v (ρ h₀ (ρ h₀⁻¹ w)) = B.val v w
    rw [← rep_mul, mul_inv_cancel, rep_one]

theorem changeRepEquiv_apply (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V)
    (h₀ : Λ) (B : conjDualForms h ρ) (v w : V) :
    (changeRepEquiv h ρ h₀ B).val v w = B.val v (ρ h₀⁻¹ w) := rfl

theorem changeRepEquiv_comm_signInvolution (h : IndexTwoData Λ s)
    (ρ : Λ →* Module.End k V) (h₀ : Λ) (B : conjDualForms h ρ) :
    signInvolution (h.mul_left_mem h₀) ρ (changeRepEquiv h ρ h₀ B) =
      changeRepEquiv h ρ h₀ (signInvolution h ρ B) := by
  have ht : h₀⁻¹ * (h.mul_left_mem h₀).sqElem = h.conjAut h₀ * h.sqElem := by
    apply Subtype.ext
    change h₀.val⁻¹ * (h₀.val * s * (h₀.val * s)) = s * h₀.val * s⁻¹ * (s * s)
    group
  apply form_ext
  intro v w
  rw [signInvolution_apply, changeRepEquiv_apply, changeRepEquiv_apply, signInvolution_apply,
    ← rep_mul, ht, rep_mul]
  have e := B.property h₀ (ρ h₀⁻¹ w) (ρ h.sqElem v)
  rw [← rep_mul, mul_inv_cancel, rep_one] at e
  exact e

private noncomputable def tensorOn (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V) :
    Λ →* Module.End k (V ⊗[k] V) where
  toFun a := TensorProduct.map (ρ a) (ρ (h.conjAut a))
  map_one' := by
    apply TensorProduct.ext'
    intro v w
    rw [TensorProduct.map_tmul, map_one h.conjAut, rep_one, rep_one]
    rfl
  map_mul' := by
    intro x y
    apply TensorProduct.ext'
    intro v w
    change TensorProduct.map _ _ _ =
      TensorProduct.map (ρ x) (ρ (h.conjAut x))
        (TensorProduct.map (ρ y) (ρ (h.conjAut y)) (v ⊗ₜ[k] w))
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      map_mul h.conjAut, rep_mul, rep_mul]

private theorem tensorOn_apply (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V)
    (a : Λ) (v w : V) :
    tensorOn h ρ a (v ⊗ₜ[k] w) = (ρ a v) ⊗ₜ[k] (ρ (h.conjAut a) w) :=
  TensorProduct.map_tmul _ _ _ _

private noncomputable def swapOn (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V) :
    Module.End k (V ⊗[k] V) :=
  (TensorProduct.map (LinearMap.id : V →ₗ[k] V) (ρ h.sqElem)).comp
    (TensorProduct.comm k V V).toLinearMap

private theorem swapOn_apply (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V)
    (v w : V) : swapOn h ρ (v ⊗ₜ[k] w) = w ⊗ₜ[k] (ρ h.sqElem v) := by
  change TensorProduct.map (LinearMap.id : V →ₗ[k] V) (ρ h.sqElem)
    (TensorProduct.comm k V V (v ⊗ₜ[k] w)) = _
  rw [TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.id_apply]

private theorem swap_square (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V) :
    swapOn h ρ * swapOn h ρ = tensorOn h ρ h.sqElem := by
  apply TensorProduct.ext'
  intro v w
  change swapOn h ρ (swapOn h ρ (v ⊗ₜ[k] w)) = _
  rw [swapOn_apply, swapOn_apply, tensorOn_apply, h.conj_sq]

private theorem swap_conj (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V) (a : Λ) :
    swapOn h ρ * tensorOn h ρ a = tensorOn h ρ (h.conjAut a) * swapOn h ρ := by
  apply TensorProduct.ext'
  intro v w
  change swapOn h ρ (tensorOn h ρ a (v ⊗ₜ[k] w)) =
    tensorOn h ρ (h.conjAut a) (swapOn h ρ (v ⊗ₜ[k] w))
  rw [tensorOn_apply, swapOn_apply, swapOn_apply, tensorOn_apply,
    ← rep_mul, h.square_conj, rep_mul]

/-- The positive Asai action, extended from the conjugate tensor product. -/
noncomputable def asaiPlus (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V) :
    Γ →* Module.End k (V ⊗[k] V) :=
  h.extend (tensorOn h ρ) (swapOn h ρ) (swap_square h ρ) (swap_conj h ρ)

theorem asaiPlus_apply_mem (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V)
    (a : Λ) (v w : V) :
    asaiPlus h ρ a (v ⊗ₜ[k] w) = ρ a v ⊗ₜ[k] ρ (h.conjAut a) w := by
  have e : asaiPlus h ρ a = tensorOn h ρ a := h.on_mem _ _ a
  rw [e, tensorOn_apply]

theorem asaiPlus_apply_rep (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V)
    (v w : V) : asaiPlus h ρ s (v ⊗ₜ[k] w) = w ⊗ₜ[k] ρ h.sqElem v := by
  have e : asaiPlus h ρ s = swapOn h ρ :=
    h.extend_rep _ _ (swap_square h ρ) (swap_conj h ρ)
  rw [e, swapOn_apply]

/-- The negative Asai action is the twist by the quadratic character. -/
noncomputable def asaiMinus (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V) :
    Γ →* Module.End k (V ⊗[k] V) where
  toFun γ := (h.quadChar (k := k) γ : k) • asaiPlus h ρ γ
  map_one' := by rw [map_one, map_one, Units.val_one, one_smul]
  map_mul' := by
    intro x y
    rw [map_mul, map_mul, Units.val_mul, mul_smul, smul_mul_assoc, mul_smul_comm]

theorem asaiMinus_apply_mem (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V)
    (a : Λ) (v w : V) :
    asaiMinus h ρ a (v ⊗ₜ[k] w) = ρ a v ⊗ₜ[k] ρ (h.conjAut a) w := by
  change ((h.quadChar (k := k) a : k) • asaiPlus h ρ a) _ = _
  rw [h.quadChar_mem, Units.val_one, one_smul, asaiPlus_apply_mem]

theorem asaiMinus_apply_rep (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V)
    (v w : V) : asaiMinus h ρ s (v ⊗ₜ[k] w) = -(w ⊗ₜ[k] ρ h.sqElem v) := by
  change ((h.quadChar (k := k) s : k) • asaiPlus h ρ s) _ = _
  rw [h.quadChar_rep, Units.val_neg, Units.val_one, LinearMap.smul_apply, neg_one_smul k,
    asaiPlus_apply_rep]

/-- Functionals invariant under the whole group. -/
def invFunctionals {W : Type*} [AddCommGroup W] [Module k W]
    (σ : Γ →* Module.End k W) : Submodule k (W →ₗ[k] k) where
  carrier := {f | ∀ γ x, f (σ γ x) = f x}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg γ x => congrArg₂ (· + ·) (hf γ x) (hg γ x)
  smul_mem' := fun a _ hf γ x => congrArg (a * ·) (hf γ x)

/-- The pairings on which twisted transposition has the specified sign. -/
def signEigenspace (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V)
    (ε : k) : Submodule k (conjDualForms h ρ) where
  carrier := {B | signInvolution h ρ B = ε • B}
  zero_mem' := by
    change signInvolution h ρ 0 = ε • 0
    rw [map_zero, smul_zero]
  add_mem' := by
    intro B D hb hd
    change signInvolution h ρ B = ε • B at hb
    change signInvolution h ρ D = ε • D at hd
    change signInvolution h ρ (B + D) = ε • (B + D)
    rw [map_add, hb, hd, smul_add]
  smul_mem' := by
    intro a B hb
    change signInvolution h ρ B = ε • B at hb
    change signInvolution h ρ (a • B) = ε • (a • B)
    rw [map_smul, hb, smul_comm]

/-- A functional is invariant once it is invariant on the subgroup and on the
representative. Both tests can be done on pure tensors. -/
private theorem inv_from_tensors (h : IndexTwoData Λ s)
    (σ : Γ →* Module.End k (V ⊗[k] V)) (F : V ⊗[k] V →ₗ[k] k)
    (ha : ∀ (a : Λ) (v w : V), F (σ a (v ⊗ₜ[k] w)) = F (v ⊗ₜ[k] w))
    (hs : ∀ v w : V, F (σ s (v ⊗ₜ[k] w)) = F (v ⊗ₜ[k] w)) :
    F ∈ invFunctionals σ := by
  have hm : ∀ a : Λ, F.comp (σ a) = F := fun a => TensorProduct.ext' (ha a)
  have ht : F.comp (σ s) = F := TensorProduct.ext' hs
  intro γ x
  obtain ⟨a, rfl | rfl⟩ := h.casesOnCosets γ
  · exact LinearMap.congr_fun (hm a) x
  · rw [rep_mul]
    exact (LinearMap.congr_fun (hm a) (σ s x)).trans (LinearMap.congr_fun ht x)

private noncomputable def invEquiv (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V)
    (σ : Γ →* Module.End k (V ⊗[k] V)) (ε : k) (hε : ε * ε = 1)
    (ha : ∀ (a : Λ) (v w : V), σ a (v ⊗ₜ[k] w) = ρ a v ⊗ₜ[k] ρ (h.conjAut a) w)
    (hs : ∀ v w : V, σ s (v ⊗ₜ[k] w) = ε • (w ⊗ₜ[k] ρ h.sqElem v)) :
    invFunctionals σ ≃ₗ[k] signEigenspace h ρ ε where
  toFun F := by
    let B : conjDualForms h ρ := ⟨TensorProduct.curry F.val, by
      intro a v w
      change F.val (ρ a v ⊗ₜ[k] ρ (h.conjAut a) w) = F.val (v ⊗ₜ[k] w)
      rw [← ha]
      exact F.property _ _⟩
    refine ⟨B, (signInvolution_eq_smul_iff h ρ B hε).mpr ?_⟩
    intro v w
    have he := F.property s (w ⊗ₜ[k] v)
    rw [hs, map_smul] at he
    exact he.symm
  invFun B := by
    refine ⟨TensorProduct.lift B.val.val, inv_from_tensors h σ _ ?_ ?_⟩
    · intro a v w
      rw [ha, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      exact B.val.property a _ _
    · intro v w
      rw [hs, map_smul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      exact ((signInvolution_eq_smul_iff h ρ B.val hε).mp B.property w v).symm
  map_add' _ _ := Subtype.ext (form_ext fun _ _ => rfl)
  map_smul' _ _ := Subtype.ext (form_ext fun _ _ => rfl)
  left_inv := fun F => Subtype.ext (TensorProduct.ext' fun v w =>
    TensorProduct.lift.tmul (f' := TensorProduct.curry F.val) v w)
  right_inv := fun B => Subtype.ext (form_ext fun v w =>
    TensorProduct.lift.tmul (f' := B.val.val) v w)

/-- Restriction of currying to invariant functionals for the positive action. -/
noncomputable def asaiPlusInvEquiv (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V) :
    invFunctionals (asaiPlus h ρ) ≃ₗ[k] signEigenspace h ρ (1 : k) :=
  invEquiv h ρ _ 1 (one_mul _) (asaiPlus_apply_mem h ρ)
    (fun v w => by rw [asaiPlus_apply_rep, one_smul])

/-- Restriction of the same map to invariant functionals for the twisted action. -/
noncomputable def asaiMinusInvEquiv (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V) :
    invFunctionals (asaiMinus h ρ) ≃ₗ[k] signEigenspace h ρ (-1 : k) :=
  invEquiv h ρ _ (-1) (by simp) (asaiMinus_apply_mem h ρ)
    (fun v w => by rw [asaiMinus_apply_rep, neg_one_smul k])

theorem asaiPlusInvEquiv_apply (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V)
    (F : invFunctionals (asaiPlus h ρ)) (v w : V) :
    (asaiPlusInvEquiv h ρ F).val.val v w = F.val (v ⊗ₜ[k] w) := rfl

theorem asaiMinusInvEquiv_apply (h : IndexTwoData Λ s) (ρ : Λ →* Module.End k V)
    (F : invFunctionals (asaiMinus h ρ)) (v w : V) :
    (asaiMinusInvEquiv h ρ F).val.val v w = F.val (v ⊗ₜ[k] w) := rfl

end Pairings

section Dichotomy

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The two projectors are one half times the sum and difference with the involution. -/
theorem signEigenspace_isCompl (h2 : (2 : K) ≠ 0) (h : IndexTwoData Λ s)
    (ρ : Λ →* Module.End K V) :
    IsCompl (signEigenspace h ρ (1 : K)) (signEigenspace h ρ (-1 : K)) := by
  let : AddCommGroup (conjDualForms h ρ) :=
    Submodule.addCommGroup (R := K) (M := V →ₗ[K] V →ₗ[K] K) _
  let F := signInvolution h ρ
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr ?_)⟩
  · intro B hB hB'
    change F B = (1 : K) • B at hB
    change F B = (-1 : K) • B at hB'
    rw [one_smul] at hB
    rw [neg_one_smul K, hB] at hB'
    have hz : (2 : K) • B = 0 := by
      rw [two_smul]
      exact (congrArg (· + B) hB').trans (neg_add_cancel B)
    exact (smul_eq_zero.mp hz).resolve_left h2
  · intro B
    have hi : F (F B) = B := signInvolution_involutive h ρ B
    have hplus : B + F B ∈ signEigenspace h ρ (1 : K) := by
      change F (B + F B) = (1 : K) • (B + F B)
      rw [map_add, hi, add_comm, one_smul]
    have hminus : B - F B ∈ signEigenspace h ρ (-1 : K) := by
      change F (B - F B) = (-1 : K) • (B - F B)
      rw [map_sub, hi, neg_one_smul K, neg_sub]
    apply Submodule.mem_sup.mpr
    refine ⟨_, (signEigenspace h ρ 1).smul_mem (2 : K)⁻¹ hplus,
      _, (signEigenspace h ρ (-1)).smul_mem (2 : K)⁻¹ hminus, ?_⟩
    rw [← smul_add, add_add_sub_cancel, ← two_smul K, inv_smul_smul₀ h2]

/-- A line of pairings supplies exactly one invariant functional on exactly one twist. -/
theorem asai_sign_dichotomy (h2 : (2 : K) ≠ 0) (h : IndexTwoData Λ s)
    (ρ : Λ →* Module.End K V) (hdim : Module.finrank K (conjDualForms h ρ) = 1) :
    (Module.finrank K (invFunctionals (asaiPlus h ρ)) = 1 ∧
      Module.finrank K (invFunctionals (asaiMinus h ρ)) = 0) ∨
    (Module.finrank K (invFunctionals (asaiPlus h ρ)) = 0 ∧
      Module.finrank K (invFunctionals (asaiMinus h ρ)) = 1) := by
  let : AddCommGroup (conjDualForms h ρ) :=
    Submodule.addCommGroup (R := K) (M := V →ₗ[K] V →ₗ[K] K) _
  have : Module.Finite K (conjDualForms h ρ) :=
    Module.finite_of_finrank_pos (by rw [hdim]; exact Nat.zero_lt_one)
  have hr := Submodule.finrank_add_eq_of_isCompl (signEigenspace_isCompl h2 h ρ)
  rw [hdim] at hr
  rw [(asaiPlusInvEquiv h ρ).finrank_eq, (asaiMinusInvEquiv h ρ).finrank_eq]
  omega

end Dichotomy

namespace Examples

/-- The index-two inclusion of even integers into all integers, in multiplicative notation. -/
def evenSubgroup : Subgroup (Multiplicative ℤ) where
  carrier := {x | x.toAdd % 2 = 0}
  one_mem' := by decide
  mul_mem' := by
    intro x y hx hy
    change x.toAdd % 2 = 0 at hx
    change y.toAdd % 2 = 0 at hy
    change (x.toAdd + y.toAdd) % 2 = 0
    omega
  inv_mem' := by
    intro x hx
    change x.toAdd % 2 = 0 at hx
    change (-x.toAdd) % 2 = 0
    omega

theorem evenData : IndexTwoData evenSubgroup (Multiplicative.ofAdd 1) where
  not_mem := by change (1 : ℤ) % 2 ≠ 0; decide
  coset_cover := by
    intro x
    change x.toAdd % 2 = 0 ∨ (x.toAdd + -1) % 2 = 0
    omega

variable {K : Type*} [Field K]

/-- On the line, the generator 2 acts as multiplication by ε. -/
def line (ε : K) (he : ε * ε = 1) : evenSubgroup →* Module.End K K where
  toFun x := if x.val.toAdd % 4 = 0 then 1 else ε • 1
  map_one' := by change (if (0 : ℤ) % 4 = 0 then _ else _) = _; simp
  map_mul' := by
    intro x y
    have hx : x.val.toAdd % 2 = 0 := x.property
    have hy : y.val.toAdd % 2 = 0 := y.property
    change (if (x.val.toAdd + y.val.toAdd) % 4 = 0 then _ else _) = _
    split_ifs <;> first | omega | rfl | simp [← mul_smul, he]

private theorem conj_fixed (x : evenSubgroup) : evenData.conjAut x = x := by
  apply Subtype.ext
  change Multiplicative.ofAdd 1 * x.val * (Multiplicative.ofAdd 1)⁻¹ = x.val
  rw [mul_comm, inv_mul_cancel_left]

private theorem square_act (ε : K) (he : ε * ε = 1) (v : K) :
    line ε he evenData.sqElem v = ε * v := by
  change (if (2 : ℤ) % 4 = 0 then (1 : Module.End K K) else ε • 1) v = _
  split
  · next h => exact absurd h (by decide)
  · rfl

private def pairing (ε : K) (he : ε * ε = 1) : conjDualForms evenData (line ε he) :=
  ⟨LinearMap.mul K K, by
    intro x v w
    rw [conj_fixed]
    change ((if x.val.toAdd % 4 = 0 then 1 else ε • (1 : Module.End K K)) v) *
      ((if x.val.toAdd % 4 = 0 then 1 else ε • (1 : Module.End K K)) w) = v * w
    split
    · rfl
    · change ε * v * (ε * w) = v * w
      rw [mul_mul_mul_comm, he, one_mul]⟩

private theorem eval_form (ε : K) (he : ε * ε = 1)
    (B : conjDualForms evenData (line ε he)) (v w : K) :
    B.val v w = v * (w * B.val 1 1) := by
  have h : B.val (v • (1 : K)) (w • (1 : K)) = v * (w * B.val 1 1) := by
    rw [map_smul B.val, LinearMap.smul_apply, map_smul (B.val 1)]
    rfl
  simpa only [smul_eq_mul, mul_one] using h

private theorem rank_pairing (ε : K) (he : ε * ε = 1) :
    Module.finrank K (conjDualForms evenData (line ε he)) = 1 := by
  let e : conjDualForms evenData (line ε he) →ₗ[K] K :=
    { toFun := fun B => B.val 1 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hb : Function.Bijective e := by
    constructor
    · intro B D h
      apply form_ext
      intro v w
      rw [eval_form ε he B, eval_form ε he D]
      exact congrArg (fun c => v * (w * c)) h
    · intro a
      refine ⟨a • pairing ε he, ?_⟩
      change a * (1 * 1) = a
      rw [one_mul, mul_one]
  exact (LinearEquiv.ofBijective e hb).finrank_eq.trans (Module.finrank_self K)

private theorem rank_signed (ε : K) (he : ε * ε = 1) :
    Module.finrank K (signEigenspace evenData (line ε he) ε) = 1 := by
  have hall : signEigenspace evenData (line ε he) ε = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro B
    apply form_ext
    intro v w
    change B.val w (line ε he evenData.sqElem v) = ε * B.val v w
    rw [square_act, eval_form ε he B, eval_form ε he B v w]
    ac_rfl
  rw [hall, finrank_top, rank_pairing]

/-- The trivial action of the even integers gives the positive sign. -/
theorem positive_case (h2 : (2 : K) ≠ 0) :
    let ρ := line (1 : K) (one_mul 1)
    Module.finrank K (invFunctionals (asaiPlus evenData ρ)) = 1 ∧
      Module.finrank K (invFunctionals (asaiMinus evenData ρ)) = 0 := by
  intro ρ
  have hp : Module.finrank K (invFunctionals (asaiPlus evenData ρ)) = 1 :=
    (asaiPlusInvEquiv _ _).finrank_eq.trans (rank_signed _ _)
  exact (asai_sign_dichotomy h2 evenData ρ (rank_pairing _ _)).resolve_right
    (fun hn => Nat.one_ne_zero (hp.symm.trans hn.1))

/-- The character sending the generator 2 to -1 gives the negative sign. -/
theorem negative_case (h2 : (2 : K) ≠ 0) :
    let ρ := line (-1 : K) (by simp)
    Module.finrank K (invFunctionals (asaiPlus evenData ρ)) = 0 ∧
      Module.finrank K (invFunctionals (asaiMinus evenData ρ)) = 1 := by
  intro ρ
  have hm : Module.finrank K (invFunctionals (asaiMinus evenData ρ)) = 1 :=
    (asaiMinusInvEquiv _ _).finrank_eq.trans (rank_signed _ _)
  exact (asai_sign_dichotomy h2 evenData ρ (rank_pairing _ _)).resolve_left
    (fun hp => Nat.one_ne_zero (hm.symm.trans hp.2))

end Examples

end Liuxiv.AsaiSignInvolution
