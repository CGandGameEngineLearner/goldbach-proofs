
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Tactic.Group

/-!
# Twisted conjugacy and multiplicative Jordan factors in a semidirect product
-/



noncomputable section
namespace LFInfra.LocalGlobalWild
open SemidirectProduct
section
variable {W G : Type*} [Group W] [Group G]
/-- Twisted conjugation in the fibre over a fixed Weil element. -/
def TwistedConj (φ : W →* MulAut G) (w : W) (x y : G) : Prop :=
  ∃ g, y = g * x * (φ w g)⁻¹

theorem twistedConj_equivalence (φ : W →* MulAut G) (w : W) :
    Equivalence (TwistedConj φ w) where
  refl x := ⟨1, by simp⟩
  symm := by
    rintro x _ ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    rw [map_inv]
    group
  trans := by
    rintro x _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    refine ⟨h * g, ?_⟩
    rw [map_mul, mul_inv_rev]
    group

end

section
variable {K H Δ V : Type*} [Field K] [Group H] [Group Δ]
  [AddCommGroup V] [Module K V]
  {τ : Δ →* MulAut H} (R : (H ⋊[τ] Δ) →* Module.End K V)
/-- The unipotent factor belongs to H, even when the semisimple factor lies
in a different component. -/
def IsJordan (x s : H ⋊[τ] Δ) (u : H) : Prop :=
  x = s * inl u ∧ Commute s (inl u) ∧ (R s).IsSemisimple ∧ IsNilpotent (R (inl u) - 1)

def HasJordan : Prop := ∀ x, ∃ s u, IsJordan R x s u

noncomputable def ssPart (h : HasJordan R) (x : H ⋊[τ] Δ) : H ⋊[τ] Δ :=
  Classical.choose (h x)

theorem ssPart_spec (h : HasJordan R) (x : H ⋊[τ] Δ) :
    ∃ u, IsJordan R x (ssPart R h x) u :=
  Classical.choose_spec (h x)

/-- For X = SU the additive nilpotent term is S(U − 1). -/
private theorem additive_factors {x s : H ⋊[τ] Δ} {u : H} (j : IsJordan R x s u) :
    ∃ n : Module.End K V, IsNilpotent n ∧ Commute n (R s) ∧ R x = n + R s := by
  have hc : Commute (R s) (R (inl u) - 1) :=
    (j.2.1.map R).sub_right (Commute.one_right _)
  refine ⟨R s * (R (inl u) - 1), ?_, ((Commute.refl _).mul_right hc).symm, ?_⟩
  · obtain ⟨k, hk⟩ := j.2.2.2
    exact ⟨k, by rw [hc.mul_pow, hk, mul_zero]⟩
  · rw [j.1, map_mul, mul_sub, mul_one, sub_add_cancel]

variable [CharZero K] [FiniteDimensional K V]

/-- First compare the represented semisimple factors. Cancellation in the
representation then identifies the two unipotent images. Only at this point
do we use injectivity, and only on H. -/
theorem jordan_unique (hinj : Function.Injective (fun u : H => R (inl u)))
    {x s t : H ⋊[τ] Δ} {u v : H} (a : IsJordan R x s u) (b : IsJordan R x t v) :
    s = t ∧ u = v := by
  obtain ⟨n, hn, cn, en⟩ := additive_factors R a
  obtain ⟨m, hm, cm, em⟩ := additive_factors R b
  have hst := (Module.End.isNilpotent_isSemisimple_unique
    hn a.2.2.1 hm b.2.2.1 cn cm (en.symm.trans em)).2
  have hmul : s * inl u = t * inl v := a.1.symm.trans b.1
  have him : R s * R (inl u) = R s * R (inl v) := by
    rw [← map_mul, hmul, map_mul, hst]
  have huv : u = v := hinj (by
    have he := congrArg (fun y => R s⁻¹ * y) him
    simpa only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] using he)
  rw [huv] at hmul
  exact ⟨mul_right_cancel hmul, huv⟩

/-- Characterize the semisimple factor by its commuting unipotent complement. -/
theorem ssPart_unique (h : HasJordan R) (hinj : Function.Injective (fun u : H => R (inl u)))
    (x s u : H ⋊[τ] Δ) (hx : x = s * u) (hc : Commute s u) (hs : (R s).IsSemisimple)
    (hu : ∃ a : H, u = inl a ∧ IsNilpotent (R u - 1)) : ssPart R h x = s := by
  obtain ⟨a, rfl, ha⟩ := hu
  obtain ⟨b, hb⟩ := ssPart_spec R h x
  exact (jordan_unique R hinj hb (u := b) (v := a) ⟨hx, hc, hs, ha⟩).1

end

section
variable {H Δ K U : Type*} [Group Δ] [Group H] [Field K] [AddCommGroup U] [Module K U]
  (τ : Δ →* MulAut H) (C : (H ⋊[τ] Δ) →* Module.End K U)
theorem ssPart_right (h : HasJordan C) (x : H ⋊[τ] Δ) :
    (ssPart C h x).right = x.right := by
  obtain ⟨u, j⟩ := ssPart_spec C h x
  exact (show (ssPart C h x * inl u).right = (ssPart C h x).right from mul_one _).symm.trans
    (congrArg SemidirectProduct.right j.1.symm)

end

namespace FrobeniusClassTransport
variable {Δ G : Type*} [Group Δ] [Group G] (φ : Δ →* MulAut G)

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

end FrobeniusClassTransport
end LFInfra.LocalGlobalWild
end
