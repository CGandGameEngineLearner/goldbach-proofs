import Conjectures.Liuxiv.WeilPlaceConjugacy
import Conjectures.Liuxiv.AdmissibleSatakeTransfer

/-!
# Twisted Frobenius classes across different extensions of a place

Liuxiv 2612.0205v2, Set-up 2.1, pp. 7–9, Proposition 2.5, pp. 15–16,
and (25.11), p. 391. Changing a prolongation changes the splitting coordinate.
Compare classes using the action of the splitting image of a Weil transporter.
-/

noncomputable section
namespace Liuxiv.FrobeniusClassTransport
open AbsoluteInertia FunctionFieldWeilProjection ValuationOrbit WeilPlaceConjugacy
open SemidirectProduct LGroupHomomorphism SplittingQuotientJordan
open FunctorialityFromReciprocity AdmissibleSatakeTransfer
variable {Δ G H : Type*} [Group Δ] [Group G] [Group H]
  (φ : Δ →* MulAut G) (τ : Δ →* MulAut H)

section Twist
variable {δ ε ζ : Δ} (z : Δ) (e : ε = z * δ * z⁻¹)

include e in
theorem twist_move {x y : G} (h : TwistedConj φ δ x y) :
    TwistedConj φ ε (φ z x) (φ z y) := by
  obtain ⟨g, rfl⟩ := h
  have eq : φ ε (φ z g) = φ z (φ δ g) := by
    change (φ ε * φ z) g = (φ z * φ δ) g
    rw [← map_mul, ← map_mul, e, mul_assoc, inv_mul_cancel, mul_one]
  exact ⟨φ z g, by rw [eq, map_mul, map_mul, map_inv]⟩

def transport (e : ε = z * δ * z⁻¹) :
    Quot (TwistedConj φ δ) ≃ Quot (TwistedConj φ ε) where
  toFun := Quot.map (φ z) (fun _ _ h => twist_move φ z e h)
  invFun := Quot.map (φ z⁻¹) (fun _ _ h => twist_move φ z⁻¹ (by rw [e]; group) h)
  left_inv := by
    intro s
    induction s using Quot.inductionOn with
    | _ g =>
      change Quot.mk _ (φ z⁻¹ (φ z g)) = Quot.mk _ g
      rw [map_inv, MulAut.inv_apply_self]
  right_inv := by
    intro s
    induction s using Quot.inductionOn with
    | _ g =>
      change Quot.mk _ (φ z (φ z⁻¹ g)) = Quot.mk _ g
      rw [map_inv, MulAut.apply_inv_self]

theorem transport_mk (e : ε = z * δ * z⁻¹) (g : G) :
    transport φ z e (Quot.mk _ g) = Quot.mk _ (φ z g) := rfl

theorem transport_one (s : Quot (TwistedConj φ δ)) :
    transport φ 1 (show δ = 1 * δ * 1⁻¹ by simp) s = s := by
  induction s using Quot.inductionOn with
  | _ g => rw [transport_mk, map_one]; rfl

theorem transport_mul (y : Δ) (e : ε = z * δ * z⁻¹) (f : ζ = y * ε * y⁻¹)
    (s : Quot (TwistedConj φ δ)) :
    transport φ y f (transport φ z e s) =
      transport φ (y * z) (show ζ = _ by rw [f, e]; group) s := by
  induction s using Quot.inductionOn with
  | _ g => rw [transport_mk, transport_mk, transport_mk, map_mul]; rfl
end Twist

section Jordan
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : (G ⋊[φ] Δ) →* Module.End K V)

theorem ss_conj (z s : G ⋊[φ] Δ) (h : (B s).IsSemisimple) :
    (B (z * s * z⁻¹)).IsSemisimple := by
  let E := LinearMap.GeneralLinearGroup.toLinearEquiv (B.toHomUnits z)
  apply (LinearEquiv.isSemisimple_iff (B s) _ E ?_).mp h
  change B z * B s = B _ * B z
  rw [← map_mul, ← map_mul, mul_assoc (z * s), inv_mul_cancel, mul_one]

theorem unip_conj (z s : G ⋊[φ] Δ) (h : IsNilpotent (B s - 1)) :
    IsNilpotent (B (z * s * z⁻¹) - 1) := by
  let E := LinearMap.GeneralLinearGroup.toLinearEquiv (B.toHomUnits z)
  have hn := h.map (E.conjAlgEquiv K)
  rw [map_sub, map_one] at hn
  rw [map_mul, map_mul]
  exact hn

theorem left_conj (z x : G ⋊[φ] Δ) :
    (z * x * z⁻¹).left =
      z.left * φ z.right x.left * (φ (z.right * x.right * z.right⁻¹) z.left)⁻¹ := by
  simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left]

variable [CharZero K] [FiniteDimensional K V] (hB : HasJordan B)
  (hi : Function.Injective (B.comp inl))

include hi in
theorem jordan_conj (z x : G ⋊[φ] Δ) :
    ssPart B hB (z * x * z⁻¹) = z * ssPart B hB x * z⁻¹ := by
  obtain ⟨u, j⟩ := ssPart_spec B hB x
  refine ssPart_unique B hB hi _ _ (z * inl u * z⁻¹) ?_ ?_
    (ss_conj φ B z _ j.2.2.1) ⟨(z * inl u * z⁻¹).left, ?_, unip_conj φ B z _ j.2.2.2⟩
  · simpa only [MulAut.conj_apply] using
      (congrArg (MulAut.conj z) j.1).trans (map_mul (MulAut.conj z) _ _)
  · simpa only [MulAut.conj_apply] using j.2.1.map (MulAut.conj z)
  · exact SemidirectProduct.ext rfl (by simp)

include hi in
theorem jordan_class (z x y : G ⋊[φ] Δ) (δ ε t : Δ)
    (hx : x.right = δ) (hz : z.right = t) (e : ε = t * δ * t⁻¹)
    (hy : y = z * x * z⁻¹) :
    transport φ t e (Quot.mk _ (ssPart B hB x).left) =
      Quot.mk _ (ssPart B hB y).left := by
  rw [transport_mk, hy, jordan_conj φ B hB hi, left_conj]
  apply Quot.sound
  exact ⟨z.left, by rw [ssPart_right φ B hB, hz, hx, e]⟩

end Jordan

section Natural
variable {W : Type*} [Group W] (p : W →* Δ)
  (d : WeilCocycleData (φ.comp p) (τ.comp p))

/-- The cocycle at the transporter supplies precisely a twisted conjugator. -/
theorem natural (u a b : W) (e : p b = p u * p a * (p u)⁻¹)
    (ea : d.a b = d.a (u * a * u⁻¹)) (s : Quot (TwistedConj φ (p a))) :
    transport τ (p u) e (rFrobClass p φ τ d a s) =
      rFrobClass p φ τ d b (transport φ (p u) e s) := by
  induction s using Quot.inductionOn with
  | _ g =>
    rw [rFrobClass_mk, transport_mk, transport_mk, rFrobClass_mk]
    apply Quot.sound
    refine ⟨d.a u, ?_⟩
    have eq := cosetMap_conj_transport_eq d u a g
    simp only [cosetMap, MonoidHom.comp_apply, map_mul p, map_inv p] at eq
    rw [cosetMap, ea, e]
    exact eq

end Natural

section Places
open scoped Pointwise
open WeilGroupDegree ProfiniteCocycleFiniteness
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite k]
  (v : GlobalFunctionFieldPlace k F) (A D : Above v)
  (l : ℕ) [Fact l.Prime] [CharP k l]
  (p : weilSubgroup (projection k F l) →* Δ)
  (d : WeilCocycleData (φ.comp p) (τ.comp p))
  (u : weilSubgroup (projection k F l)) (hu : u.val • A.val = D.val)
  (a b : weilSubgroup (projection k F l)) (ha : Lifts v A l a) (hb : Lifts v D l b)
  (hp : ∀ i, i.val ∈ inertia A.val → p i = 1)
  (hd : ∀ i, i.val ∈ inertia A.val → d.a i = 1)

include hu ha hb hp hd in
theorem section_move : p b = p u * p a * (p u)⁻¹ ∧ d.a b = d.a (u * a * u⁻¹) := by
  let α := cocycleSectionHom (projection k F l) p φ τ d
  have hα : ∀ i, i.val ∈ inertia A.val → α i = 1 :=
    fun i hi => SemidirectProduct.ext (hd i hi) (hp i hi)
  have h := value_move v A D l u hu α hα a b ha hb
  rw [← map_inv, ← map_mul, ← map_mul] at h
  exact ⟨value_move v A D l u hu p hp a b ha hb, congrArg SemidirectProduct.left h⟩

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (B : (G ⋊[φ] Δ) →* Module.End K V)
  (hB : HasJordan B) (hi : Function.Injective (B.comp inl))
  (ρ : weilSubgroup (projection k F l) →* G ⋊[φ] Δ) (hr : ∀ w, (ρ w).right = p w)
  (hρ : ∀ i, i.val ∈ inertia A.val → ρ i = 1)

def parameterClass (w : weilSubgroup (projection k F l)) : Quot (TwistedConj φ (p w)) :=
  Quot.mk _ (ssPart B hB (ρ w)).left

include hu ha hb hi hr hρ hd in
theorem place_square :
    ∃ e : p b = p u * p a * (p u)⁻¹,
      transport φ (p u) e (parameterClass φ l p B hB ρ a) = parameterClass φ l p B hB ρ b ∧
      ∀ s, transport τ (p u) e (rFrobClass p φ τ d a s) =
        rFrobClass p φ τ d b (transport φ (p u) e s) := by
  have h : ∀ i, i.val ∈ inertia A.val → p i = 1 := by
    intro i he
    rw [← hr, hρ i he]
    rfl
  obtain ⟨e, ea⟩ := section_move φ τ v A D l p d u hu a b ha hb h hd
  exact ⟨e, jordan_class φ B hB hi _ _ _ _ _ _ (hr a) (hr u) e
    (value_move v A D l u hu ρ hρ a b ha hb), natural φ τ p d u a b e ea⟩

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)

/- Existence of lifts and transporters, and invariance of the matching condition
for every such choice. The two quotient types need not be definitionally equal. -/
include h hi hr hρ hd in
theorem all_choices :
    ∃ a, Lifts v A l a ∧ ∀ D : Above v,
      (∃ b, Lifts v D l b) ∧ (∃ u : weilSubgroup (projection k F l), u.val • A.val = D.val) ∧
      ∀ u : weilSubgroup (projection k F l), u.val • A.val = D.val →
      ∀ b, Lifts v D l b → ∃ e : p b = p u * p a * (p u)⁻¹,
        transport φ (p u) e (parameterClass φ l p B hB ρ a) = parameterClass φ l p B hB ρ b ∧
        ∀ s t, (t = rFrobClass p φ τ d a s ↔
          transport τ (p u) e t = rFrobClass p φ τ d b (transport φ (p u) e s)) := by
  obtain ⟨a, ha, _⟩ := weil_lift v A h l
  refine ⟨a, ha, fun D => ?_⟩
  obtain ⟨b, hb, _⟩ := weil_lift v D h l
  refine ⟨⟨b, hb⟩, weil_move v A D h l, fun w hw y hy => ?_⟩
  obtain ⟨e, he, hn⟩ := place_square φ τ v A D l p d w hw a y ha hy hd B hB hi ρ hr hρ
  refine ⟨e, he, fun s t => ?_⟩
  rw [← hn s, Equiv.apply_eq_iff_eq]

end Places

end Liuxiv.FrobeniusClassTransport
end
