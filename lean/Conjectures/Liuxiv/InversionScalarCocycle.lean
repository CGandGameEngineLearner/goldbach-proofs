import Mathlib.Algebra.Ring.Int.Units
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic

/-!
# Inversion cocycles and central twists

Source. Jihao Liu, *Global Langlands functoriality over function fields*,
liuxiv 2612.0205v1, §6 Theorem 6.4 (p. 119) and §7 Theorem 7.4 (p. 177).
https://jihaoliu.org/abs/2612.0205v1/
The interface and example follow whyself's approved proposal, goldbach-proofs PR #15840.

The restriction of a normalized cocycle is a character with two conditions.
The condition on the square of the coset representative is used when
multiplying two elements of the nontrivial coset. No splitting is assumed.
-/

namespace Liuxiv.InversionScalarCocycle

universe u v w
variable {Γ : Type u} [Group Γ] {A : Type v} [CommGroup A]

/-- The action through a quadratic character by inversion. -/
def invAct (ε : Γ →* ℤˣ) (γ : Γ) (a : A) : A :=
  if ε γ = 1 then a else a⁻¹

variable (ε : Γ →* ℤˣ)

private theorem act_comp (g h : Γ) (a : A) :
    invAct ε (g * h) a = invAct ε g (invAct ε h a) := by
  rcases Int.units_eq_one_or (ε g) with hg | hg <;>
    rcases Int.units_eq_one_or (ε h) with hh | hh <;>
    simp [invAct, map_mul, hg, hh]

private theorem act_mul (g : Γ) (a b : A) :
    invAct ε g (a * b) = invAct ε g a * invAct ε g b := by
  by_cases hg : ε g = 1 <;> simp [invAct, hg, mul_comm]

private theorem act_inv (g : Γ) (a : A) :
    invAct ε g a⁻¹ = (invAct ε g a)⁻¹ := by
  by_cases hg : ε g = 1 <;> simp [invAct, hg]

/-- Crossed homomorphisms for the inversion action, under pointwise product. -/
def InversionCocycle (A : Type v) [CommGroup A] : Subgroup (Γ → A) where
  carrier := {z | ∀ g h, z (g * h) = z g * invAct ε g (z h)}
  one_mem' := by
    intro g h
    simp [invAct]
  mul_mem' := by
    intro z t hz ht g h
    simp only [Pi.mul_apply, hz g h, ht g h, act_mul, mul_mul_mul_comm (z g)]
  inv_mem' := by
    intro z hz g h
    simp only [Pi.inv_apply, hz g h, act_inv, mul_inv]

/-- The principal cocycle of a scalar. -/
def coboundaryHom (A : Type v) [CommGroup A] : A →* InversionCocycle ε A where
  toFun a := ⟨fun g => a * (invAct ε g a)⁻¹, by
    intro g h
    dsimp only
    rw [act_comp, act_mul, act_inv]
    simp [mul_assoc]⟩
  map_one' := by
    apply Subtype.ext
    funext g
    simp [invAct]
  map_mul' a b := by
    apply Subtype.ext
    funext g
    change a * b * (invAct ε g (a * b))⁻¹ =
      a * (invAct ε g a)⁻¹ * (b * (invAct ε g b)⁻¹)
    rw [act_mul, mul_inv, mul_mul_mul_comm]

/-- The subgroup of principal cocycles. -/
def InversionCoboundary (A : Type v) [CommGroup A] : Subgroup (InversionCocycle ε A) :=
  (coboundaryHom ε A).range

theorem coboundaryHom_apply_ker (a : A) {h : Γ} (hh : h ∈ ε.ker) :
    (coboundaryHom ε A a).1 h = 1 := by
  change a * (invAct ε h a)⁻¹ = 1
  simp [invAct, MonoidHom.mem_ker.mp hh]

theorem coboundaryHom_apply_neg (a : A) {c : Γ} (hc : ε c = -1) :
    (coboundaryHom ε A a).1 c = a ^ 2 := by
  change a * (invAct ε c a)⁻¹ = _
  simp [invAct, hc, sq]

theorem cocycle_one (z : InversionCocycle ε A) : z.1 1 = 1 := by
  have hz := z.property 1 1
  simpa [invAct] using hz.symm

theorem cocycle_mul_coset (z : InversionCocycle ε A) {h : Γ} (hh : h ∈ ε.ker) (c : Γ) :
    z.1 (h * c) = z.1 h * z.1 c := by
  rw [z.property, invAct, ite_eq_left (MonoidHom.mem_ker.mp hh)]

/-- The action on the kernel is trivial, so restriction is a character. -/
def cocycleRestrictHom (z : InversionCocycle ε A) : ε.ker →* A where
  toFun h := z.1 h
  map_one' := cocycle_one ε z
  map_mul' h k := cocycle_mul_coset ε z h.property k

theorem cocycle_sq_eq_one (z : InversionCocycle ε A) {c : Γ} (hc : ε c = -1) :
    z.1 (c * c) = 1 := by
  rw [z.property]
  simp [invAct, hc]

theorem cocycle_inv_of_neg (z : InversionCocycle ε A) {c : Γ} (hc : ε c = -1) :
    z.1 c⁻¹ = z.1 c := by
  have eq := z.property c c⁻¹
  rw [mul_inv_cancel, cocycle_one] at eq
  apply Eq.symm
  apply mul_inv_eq_one.mp
  simpa [invAct, hc] using eq.symm

theorem cocycle_conj_eq_inv (z : InversionCocycle ε A) {c : Γ} (hc : ε c = -1)
    {h : Γ} (hh : h ∈ ε.ker) : z.1 (c * h * c⁻¹) = (z.1 h)⁻¹ := by
  rw [z.property, z.property c h, cocycle_inv_of_neg ε z hc]
  simp [invAct, map_mul, hc, MonoidHom.mem_ker.mp hh, mul_right_comm]

/-- Each element is in the kernel or in its right translate by the chosen element. -/
private theorem coset_cases {c : Γ} (hc : ε c = -1) (x : Γ) :
    (∃ h : ε.ker, x = h.val) ∨ (∃ h : ε.ker, x = h.val * c) := by
  rcases Int.units_eq_one_or (ε x) with hx | hx
  · exact .inl ⟨⟨x, MonoidHom.mem_ker.mpr hx⟩, rfl⟩
  · have hx' : x * c⁻¹ ∈ ε.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hc, hx, mul_inv_cancel]
    exact .inr ⟨⟨x * c⁻¹, hx'⟩, (inv_mul_cancel_right x c).symm⟩

private theorem cocycle_ext {c : Γ} (hc : ε c = -1) (z t : InversionCocycle ε A)
    (hker : ∀ h ∈ ε.ker, z.1 h = t.1 h) (he : z.1 c = t.1 c) : z = t := by
  apply Subtype.ext
  funext x
  rcases coset_cases ε hc x with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact hker _ h.property
  · rw [cocycle_mul_coset ε z h.property, cocycle_mul_coset ε t h.property,
      hker _ h.property, he]

theorem exists_coboundary_eq_value_at {c : Γ} (hc : ε c = -1)
    (hsqrt : ∀ a : A, ∃ b : A, b ^ 2 = a) (z : InversionCocycle ε A) (w : A) :
    ∃ a : A, (coboundaryHom ε A a * z).1 c = w ∧
      ∀ h ∈ ε.ker, (coboundaryHom ε A a * z).1 h = z.1 h := by
  obtain ⟨a, ha⟩ := hsqrt (w * (z.1 c)⁻¹)
  refine ⟨a, ?_, ?_⟩
  · change (coboundaryHom ε A a).1 c * z.1 c = w
    rw [coboundaryHom_apply_neg ε a hc, ha, inv_mul_cancel_right]
  · intro h hh
    change (coboundaryHom ε A a).1 h * z.1 h = z.1 h
    rw [coboundaryHom_apply_ker ε a hh, one_mul]

theorem exists_normalized_cohomologous {c : Γ} (hc : ε c = -1)
    (hsqrt : ∀ a : A, ∃ b : A, b ^ 2 = a) (z : InversionCocycle ε A) :
    ∃ z' : InversionCocycle ε A, z' * z⁻¹ ∈ InversionCoboundary ε A ∧
      z'.1 c = 1 ∧ ∀ h ∈ ε.ker, z'.1 h = z.1 h := by
  obtain ⟨a, ha, he⟩ := exists_coboundary_eq_value_at ε hc hsqrt z 1
  exact ⟨_, ⟨a, (mul_inv_cancel_right _ _).symm⟩, ha, he⟩

theorem coboundary_of_trivial_on_ker {c : Γ} (hc : ε c = -1)
    (hsqrt : ∀ a : A, ∃ b : A, b ^ 2 = a) (z : InversionCocycle ε A)
    (htriv : ∀ h ∈ ε.ker, z.1 h = 1) : z ∈ InversionCoboundary ε A := by
  obtain ⟨a, ha⟩ := hsqrt (z.1 c)
  refine ⟨a, cocycle_ext ε hc _ _ ?_ ?_⟩
  · intro h hh
    rw [coboundaryHom_apply_ker ε a hh, htriv h hh]
  · rw [coboundaryHom_apply_neg ε a hc, ha]

theorem cohomologous_iff_eq_on_ker {c : Γ} (hc : ε c = -1)
    (hsqrt : ∀ a : A, ∃ b : A, b ^ 2 = a) (z₁ z₂ : InversionCocycle ε A) :
    z₁ * z₂⁻¹ ∈ InversionCoboundary ε A ↔ ∀ h ∈ ε.ker, z₁.1 h = z₂.1 h := by
  constructor
  · rintro ⟨a, ha⟩ h hh
    have he := coboundaryHom_apply_ker ε a hh
    rw [ha] at he
    exact mul_inv_eq_one.mp he
  · intro he
    apply coboundary_of_trivial_on_ker ε hc hsqrt
    exact fun h hh => mul_inv_eq_one.mpr (he h hh)

private theorem sq_mem (c : Γ) : c * c ∈ ε.ker := by
  rw [MonoidHom.mem_ker, map_mul]
  rcases Int.units_eq_one_or (ε c) with h | h <;> simp [h]

private theorem conj_mem (c : Γ) (h : ε.ker) : c * h.val * c⁻¹ ∈ ε.ker := by
  simp [MonoidHom.mem_ker, map_mul, MonoidHom.mem_ker.mp h.property]

/-- Characters of the kernel which invert under conjugation and kill the square.
Both conditions are needed even when the index is two. -/
def AntiEquivHom {c : Γ} (_hc : ε c = -1) (A : Type v) [CommGroup A] :
    Subgroup (ε.ker →* A) where
  carrier := {f | f ⟨c * c, sq_mem ε c⟩ = 1 ∧
    ∀ h : ε.ker, f ⟨c * h.val * c⁻¹, conj_mem ε c h⟩ = (f h)⁻¹}
  one_mem' := by simp
  mul_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨by simp [hf, hg], fun h => by simp [hf' h, hg' h, mul_comm]⟩
  inv_mem' := by
    rintro f ⟨hf, hf'⟩
    exact ⟨by simp [hf], fun h => by simp [hf' h]⟩

/-- Remove a final copy of c exactly on the nontrivial coset. -/
private def kernelPart {c : Γ} (hc : ε c = -1) (x : Γ) : ε.ker :=
  ⟨if ε x = 1 then x else x * c⁻¹, by
    rcases Int.units_eq_one_or (ε x) with hx | hx <;>
      simp [MonoidHom.mem_ker, hx, map_mul, hc]⟩

private theorem part_pos {c : Γ} (hc : ε c = -1) (h : ε.ker) :
    kernelPart ε hc h.val = h := by
  apply Subtype.ext
  simp [kernelPart, MonoidHom.mem_ker.mp h.property]

private theorem part_neg {c : Γ} (hc : ε c = -1) (h : ε.ker) :
    kernelPart ε hc (h.val * c) = h := by
  apply Subtype.ext
  simp [kernelPart, MonoidHom.mem_ker.mp h.property, map_mul, hc]

private theorem normalized_lift_mul {c : Γ} (hc : ε c = -1) (f : AntiEquivHom ε hc A)
    (x y : Γ) : f.1 (kernelPart ε hc (x * y)) =
      f.1 (kernelPart ε hc x) * invAct ε x (f.1 (kernelPart ε hc y)) := by
  rcases coset_cases ε hc x with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    rcases coset_cases ε hc y with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← Subgroup.coe_mul, part_pos, part_pos, part_pos, map_mul]
    simp [invAct, MonoidHom.mem_ker.mp h.property]
  · rw [← mul_assoc, ← Subgroup.coe_mul, part_neg, part_pos, part_neg, map_mul]
    simp [invAct, MonoidHom.mem_ker.mp h.property]
  · let t : ε.ker := ⟨c * k.val * c⁻¹, conj_mem ε c k⟩
    have he : h.val * c * k.val = (h * t).val * c := by
      simp [t, mul_assoc]
    rw [he, part_neg, part_neg, part_pos, map_mul, show f.1 t = _ from f.property.2 k]
    simp [invAct, map_mul, MonoidHom.mem_ker.mp h.property, hc]
  · let t : ε.ker := ⟨c * k.val * c⁻¹, conj_mem ε c k⟩
    let s : ε.ker := ⟨c * c, sq_mem ε c⟩
    have he : h.val * c * (k.val * c) = (h * t * s).val := by
      simp [t, s, mul_assoc]
    rw [he, part_pos, part_neg, part_neg, map_mul, map_mul,
      show f.1 t = _ from f.property.2 k, show f.1 s = 1 from f.property.1, mul_one]
    simp [invAct, map_mul, MonoidHom.mem_ker.mp h.property, hc]

/-- The normalized lift is multiplicative in the character, without choosing roots. -/
def liftAntiEquivHom {c : Γ} (hc : ε c = -1) (A : Type v) [CommGroup A] :
    AntiEquivHom ε hc A →* InversionCocycle ε A where
  toFun f := ⟨fun x => f.1 (kernelPart ε hc x), normalized_lift_mul ε hc f⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem liftAntiEquivHom_apply_ker {c : Γ} (hc : ε c = -1)
    (f : AntiEquivHom ε hc A) (h : ε.ker) :
    (liftAntiEquivHom ε hc A f).1 h.val = f.1 h := by
  change f.1 (kernelPart ε hc h.val) = _
  rw [part_pos]

theorem liftAntiEquivHom_apply_neg {c : Γ} (hc : ε c = -1)
    (f : AntiEquivHom ε hc A) : (liftAntiEquivHom ε hc A f).1 c = 1 := by
  change f.1 (kernelPart ε hc c) = _
  have he : kernelPart ε hc c = 1 := by simpa using part_neg ε hc 1
  rw [he, map_one]

/-- Restrict a cocycle, retaining both properties of its restriction. -/
def restriction {c : Γ} (hc : ε c = -1) (A : Type v) [CommGroup A] :
    InversionCocycle ε A →* AntiEquivHom ε hc A where
  toFun z := ⟨cocycleRestrictHom ε z,
    cocycle_sq_eq_one ε z hc, fun h => cocycle_conj_eq_inv ε z hc h.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem restriction_lift {c : Γ} (hc : ε c = -1) (f : AntiEquivHom ε hc A) :
    restriction ε hc A (liftAntiEquivHom ε hc A f) = f := by
  apply Subtype.ext
  apply MonoidHom.ext
  exact liftAntiEquivHom_apply_ker ε hc f

private theorem range_eq_kernel {c : Γ} (hc : ε c = -1)
    (hsqrt : ∀ a : A, ∃ b : A, b ^ 2 = a) :
    InversionCoboundary ε A = (restriction ε hc A).ker := by
  apply SetLike.ext
  intro z
  rw [MonoidHom.mem_ker]
  constructor
  · rintro ⟨a, rfl⟩
    apply Subtype.ext
    apply MonoidHom.ext
    intro h
    exact coboundaryHom_apply_ker ε a h.property
  · intro hz
    apply coboundary_of_trivial_on_ker ε hc hsqrt
    intro h hh
    exact congrArg (fun f : AntiEquivHom ε hc A => f.1 ⟨h, hh⟩) hz

/-- Restriction induces the classification on cohomology. -/
noncomputable def cohomologyEquivAntiEquivHom {c : Γ} (hc : ε c = -1)
    (hsqrt : ∀ a : A, ∃ b : A, b ^ 2 = a) :
    (InversionCocycle ε A ⧸ InversionCoboundary ε A) ≃* AntiEquivHom ε hc A :=
  (QuotientGroup.quotientMulEquivOfEq (range_eq_kernel ε hc hsqrt)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (restriction ε hc A)
      (fun f => ⟨liftAntiEquivHom ε hc A f, restriction_lift ε hc f⟩))

theorem cohomologyEquivAntiEquivHom_mk {c : Γ} (hc : ε c = -1)
    (hsqrt : ∀ a : A, ∃ b : A, b ^ 2 = a) (z : InversionCocycle ε A) :
    cohomologyEquivAntiEquivHom ε hc hsqrt (QuotientGroup.mk z) = restriction ε hc A z :=
  rfl

section Twists

variable {G : Type w} [Group G] (θ : MulAut G) (Z : A →* G)

/-- The twisted product identity. The proofs only need how θ acts on scalars. -/
def IsTwistedHom (σ : Γ → G) : Prop :=
  ∀ g h, σ (g * h) = σ g * (if ε g = 1 then σ h else θ (σ h))

private theorem scalar_action (hθ_Z : ∀ a : A, θ (Z a) = (Z a)⁻¹)
    (g : Γ) (a : A) : Z (invAct ε g a) = if ε g = 1 then Z a else θ (Z a) := by
  by_cases hg : ε g = 1 <;> simp [invAct, hg, hθ_Z]

private theorem twisted_product (hZ_cent : ∀ (a : A) (g : G), Commute (Z a) g)
    (hθ_Z : ∀ a : A, θ (Z a) = (Z a)⁻¹) {σ : Γ → G} (hσ : IsTwistedHom ε θ σ)
    (z : Γ → A) (g h : Γ) :
    Z (z g * invAct ε g (z h)) * σ (g * h) =
      Z (z g) * σ g * (if ε g = 1 then Z (z h) * σ h else θ (Z (z h) * σ h)) := by
  rw [map_mul, hσ, mul_assoc, (hZ_cent (invAct ε g (z h)) (σ g)).left_comm,
    ← mul_assoc,
    scalar_action ε θ Z hθ_Z]
  by_cases hg : ε g = 1 <;> simp [hg, map_mul]

theorem twistByCocycle_isTwistedHom (hZ_cent : ∀ (a : A) (g : G), Commute (Z a) g)
    (hθ_Z : ∀ a : A, θ (Z a) = (Z a)⁻¹) {σ : Γ → G} (hσ : IsTwistedHom ε θ σ)
    (z : InversionCocycle ε A) :
    IsTwistedHom ε θ (fun γ => Z (z.1 γ) * σ γ) := by
  intro g h
  dsimp only
  rw [z.property]
  exact twisted_product ε θ Z hZ_cent hθ_Z hσ z.1 g h

theorem scalarRatio_isInversionCocycle (hZ_inj : Function.Injective Z)
    (hZ_cent : ∀ (a : A) (g : G), Commute (Z a) g)
    (hθ_Z : ∀ a : A, θ (Z a) = (Z a)⁻¹) {σ₁ σ₂ : Γ → G}
    (hσ₁ : IsTwistedHom ε θ σ₁) (hσ₂ : IsTwistedHom ε θ σ₂)
    (z : Γ → A) (hratio : ∀ γ : Γ, σ₂ γ = Z (z γ) * σ₁ γ) :
    z ∈ InversionCocycle ε A := by
  intro g h
  apply hZ_inj
  apply mul_right_cancel (b := σ₁ (g * h))
  rw [twisted_product ε θ Z hZ_cent hθ_Z hσ₁ z, ← hratio, ← hratio, ← hratio]
  exact hσ₂ g h

theorem twistByCoboundary_eq_twistedConj (hZ_cent : ∀ (a : A) (g : G), Commute (Z a) g)
    (hθ_Z : ∀ a : A, θ (Z a) = (Z a)⁻¹) (σ : Γ → G) (a : A) (γ : Γ) :
    Z ((coboundaryHom ε A a).1 γ) * σ γ =
      Z a * σ γ * (if ε γ = 1 then Z a else θ (Z a))⁻¹ := by
  change Z (a * (invAct ε γ a)⁻¹) * σ γ = _
  rw [map_mul, (hZ_cent _ _).right_comm, map_inv, scalar_action ε θ Z hθ_Z]

end Twists

/-! ## A positive-real example

The group structure is local. In a client file, activate
`posRealCommGroup` locally to use the example.
-/

/-- Positive real scalars, isolated from other structures on subtypes of ℝ. -/
structure PosReal where
  val : ℝ
  pos : 0 < val

private theorem pos_ext {a b : PosReal} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  congr

noncomputable local instance posRealCommGroup : CommGroup PosReal where
  one := ⟨1, one_pos⟩
  mul x y := ⟨x.val * y.val, mul_pos x.pos y.pos⟩
  inv x := ⟨x.val⁻¹, inv_pos.mpr x.pos⟩
  mul_assoc x y z := pos_ext (mul_assoc x.val y.val z.val)
  one_mul x := pos_ext (one_mul x.val)
  mul_one x := pos_ext (mul_one x.val)
  inv_mul_cancel x := pos_ext (inv_mul_cancel₀ x.pos.ne')
  mul_comm x y := pos_ext (mul_comm x.val y.val)

theorem posReal_exists_sq (a : PosReal) : ∃ b : PosReal, b ^ 2 = a := by
  refine ⟨⟨Real.sqrt a.val, Real.sqrt_pos.mpr a.pos⟩, ?_⟩
  rw [sq]
  apply pos_ext
  exact (sq (Real.sqrt a.val)).symm.trans (Real.sq_sqrt a.pos.le)

/-- The nontrivial character of the group of order two. -/
def zmod2Sign : Multiplicative (ZMod 2) →* ℤˣ where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' := by
    intro g h
    have rep (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = Multiplicative.ofAdd 1 := by
      have hx : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
      exact (hx x.toAdd).imp (congrArg Multiplicative.ofAdd) (congrArg Multiplicative.ofAdd)
    rcases rep g with rfl | rfl <;> rcases rep h with rfl | rfl <;> decide

theorem zmod2Sign_nontrivial : zmod2Sign (Multiplicative.ofAdd 1) = -1 := by
  decide

theorem ex_zmod2_inversion_cocycle_is_coboundary (z : InversionCocycle zmod2Sign PosReal) :
    z ∈ InversionCoboundary zmod2Sign PosReal := by
  apply coboundary_of_trivial_on_ker zmod2Sign zmod2Sign_nontrivial posReal_exists_sq
  intro h hh
  have he := MonoidHom.mem_ker.mp hh
  change (if h = 1 then (1 : ℤˣ) else -1) = 1 at he
  by_cases h1 : h = 1
  · rw [h1, cocycle_one]
  · simp [h1] at he

end Liuxiv.InversionScalarCocycle
