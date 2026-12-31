
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.Jordan

/-!
# Twisted powers and semilinear changes of scalars
-/



noncomputable section
namespace LFInfra.LocalGlobalWild
open SemidirectProduct FrobeniusClassTransport
section
variable {Δ G : Type*} [Group Δ] [Group G] (φ : Δ →* MulAut G) {δ : Δ}

theorem class_test (x y : G) :
    Quot.mk (TwistedConj φ δ) x = Quot.mk _ y ↔
      ∀ f : G → Prop, (∀ g z, f (g * z * (φ δ g)⁻¹) ↔ f z) → (f x ↔ f y) := by
  constructor
  · intro h f hf
    let s : Setoid G := ⟨TwistedConj φ δ,twistedConj_equivalence φ δ⟩
    obtain ⟨g,rfl⟩ := (show TwistedConj φ δ x y from @Quotient.exact _ s x y h)
    exact (hf g x).symm
  intro h
  have e := twistedConj_equivalence φ δ
  apply Quot.sound
  exact (h (TwistedConj φ δ x) (fun g z =>
    ⟨fun hz => e.trans hz (e.symm ⟨g,rfl⟩),fun hz => e.trans hz ⟨g,rfl⟩⟩)).mp (e.refl x)

theorem power_twist (n : ℕ) {x y : G} (h : TwistedConj φ δ x y) :
    TwistedConj φ (δ ^ n) ((⟨x,δ⟩ : G ⋊[φ] Δ) ^ n).left
      ((⟨y,δ⟩ : G ⋊[φ] Δ) ^ n).left := by
  obtain ⟨g,rfl⟩ := h
  let a : G ⋊[φ] Δ := ⟨x,δ⟩
  have eq : (⟨g * x * (φ δ g)⁻¹,δ⟩ : G ⋊[φ] Δ) = MulAut.conj (inl g) a := by
    apply SemidirectProduct.ext <;> simp [MulAut.conj_apply,a,← map_inv]
  have er : (a ^ n).right = δ ^ n := map_pow (rightHom : G ⋊[φ] Δ →* Δ) a n
  refine ⟨g,?_⟩
  rw [eq,← map_pow,MulAut.conj_apply,left_conj]
  simp only [right_inl,left_inl,map_one,MulAut.one_apply,inv_one,one_mul,mul_one,er]
  rfl

/-- Power in the semidirect product, including the action of Frobenius. -/
def classPower (n : ℕ) : Quot (TwistedConj φ δ) → Quot (TwistedConj φ (δ ^ n)) :=
  Quot.map (fun x => ((⟨x,δ⟩ : G ⋊[φ] Δ) ^ n).left) fun _ _ h => power_twist φ n h

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (B : (G ⋊[φ] Δ) →* Module.End K V) (j : HasJordan B)
  (i : Function.Injective (B.comp inl))

include i in
theorem jordan_pow (x : G ⋊[φ] Δ) (n : ℕ) :
    ssPart B j (x ^ n) = ssPart B j x ^ n := by
  obtain ⟨u,h⟩ := ssPart_spec B j x
  refine ssPart_unique B j i _ _ (inl u ^ n) ?_ (h.2.1.pow_pow n n) ?_
    ⟨u ^ n,(map_pow inl u n).symm,?_⟩
  · exact (congrArg (fun y => y ^ n) h.1).trans (h.2.1.mul_pow n)
  · rw [map_pow]
    exact h.2.2.1.pow n
  · rw [map_pow,← geom_sum_mul]
    exact (Commute.sum_left _ _ _ fun a _ =>
      ((Commute.refl _).pow_left a).sub_right (Commute.one_right _)).isNilpotent_mul_left h.2.2.2

include i in
theorem transport_power (x y z : G ⋊[φ] Δ) {ε γ : Δ} (n : ℕ)
    (hx : x.right = δ) (hz : z.right = γ) (he : ε = γ * δ ^ n * γ⁻¹)
    (hy : y = z * x ^ n * z⁻¹) :
    transport φ γ he (classPower φ n (Quot.mk (TwistedConj φ δ) (ssPart B j x).left)) =
      Quot.mk _ (ssPart B j y).left := by
  have h : (x ^ n).right = δ ^ n := (map_pow (rightHom : G ⋊[φ] Δ →* Δ) x n).trans
    (congrArg (fun a => a ^ n) hx)
  rw [← jordan_class φ B j i z (x ^ n) y _ _ _ h hz he hy, jordan_pow φ B j i]
  have e : (⟨(ssPart B j x).left,δ⟩ : G ⋊[φ] Δ) = ssPart B j x :=
    SemidirectProduct.ext rfl ((ssPart_right φ B j x).trans hx).symm
  exact congrArg (transport φ γ he) (congrArg (fun a : G ⋊[φ] Δ =>
    Quot.mk (TwistedConj φ (δ ^ n)) (a ^ n).left) e)

end

namespace Coefficients
scoped instance coeffPair {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e

section
variable {K L V W : Type*} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
variable {σ : K →+* L} {τ : L →+* K} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
/-- Invariance is transported as a predicate on the submodule lattice. -/
theorem semisimple_conj_iff (f : V ≃ₛₗ[σ] W) (A : Module.End K V) :
    A.IsSemisimple ↔ (f.conjRingEquiv A).IsSemisimple := by
  let E := Submodule.orderIsoMapComap f
  have inv (X : Submodule L W) :
      X ∈ (f.conjRingEquiv A).invtSubmodule ↔ E.symm X ∈ A.invtSubmodule := by
    constructor
    · intro h v hv
      change f (A v) ∈ X
      have hx : f (A (f.symm (f v))) ∈ X := h hv
      rwa [f.symm_apply_apply] at hx
    · intro h w hw
      obtain ⟨v, rfl⟩ := f.surjective w
      change f (A (f.symm (f v))) ∈ X
      rw [f.symm_apply_apply]
      exact h (show v ∈ E.symm X from hw)
  rw [Module.End.isSemisimple_iff, Module.End.isSemisimple_iff]
  constructor
  · intro hp X hx
    obtain ⟨Y, hy, hc⟩ := hp _ ((inv X).mp hx)
    exact ⟨E Y, (inv _).mpr (by rwa [E.symm_apply_apply]), by simpa using E.isCompl hc⟩
  · intro hp X hx
    obtain ⟨Y, hy, hc⟩ := hp (E X) ((inv _).mpr (by rwa [E.symm_apply_apply]))
    exact ⟨E.symm Y, (inv _).mp hy, by simpa using E.symm.isCompl hc⟩

end

section
variable {K L D V W : Type*} [Field K] [Field L] [Group D]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  (e : K ≃+* L) (P : V ≃ₛₗ[e.toRingHom] W) (R : D →* Module.End K V)
def transport : D →* Module.End L W :=
  P.conjRingEquiv.toMonoidHom.comp R

end

variable {K L G Δ V W : Type*} [Field K] [Field L] [Group G] [Group Δ]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  (e : K ≃+* L) (P : V ≃ₛₗ[e.toRingHom] W)
  {φ : Δ →* MulAut G} (B : (G ⋊[φ] Δ) →* Module.End K V)

theorem jordan_transport_iff (x s : G ⋊[φ] Δ) (u : G) :
    IsJordan (transport e P B) x s u ↔ IsJordan B x s u := by
  have hu : IsNilpotent (transport e P B (inl u) - 1) ↔ IsNilpotent (B (inl u) - 1) := by
    rw [← IsNilpotent.map_iff P.conjRingEquiv.injective, map_sub, map_one]
    rfl
  unfold IsJordan
  rw [hu, semisimple_conj_iff P (B s)]
  rfl

theorem hasJordan_transport_iff :
    HasJordan (transport e P B) ↔ HasJordan B := by
  unfold HasJordan
  exact forall_congr' fun x => exists_congr fun s => exists_congr fun u =>
    jordan_transport_iff e P B x s u

variable [CharZero K] [FiniteDimensional K V]

theorem ssPart_transport (hB : HasJordan B) (hT : HasJordan (transport e P B))
    (hi : Function.Injective (B.comp inl)) (x : G ⋊[φ] Δ) :
    ssPart (transport e P B) hT x = ssPart B hB x := by
  obtain ⟨u, hu⟩ := ssPart_spec B hB x
  obtain ⟨v, hv⟩ := ssPart_spec (transport e P B) hT x
  exact (jordan_unique B hi ((jordan_transport_iff e P B _ _ _).mp hv) hu).1

/-- Transport before taking powers computes the same twisted class. -/
theorem class_transport_pow (hB : HasJordan B)
    (hi : Function.Injective (B.comp inl)) (x : G ⋊[φ] Δ) (n : ℕ) :
    Quot.mk (TwistedConj φ (x.right ^ n))
      (ssPart (transport e P B) ((hasJordan_transport_iff e P B).mpr hB) (x ^ n)).left =
      classPower φ n (Quot.mk (TwistedConj φ x.right) (ssPart B hB x).left) := by
  rw [ssPart_transport e P B hB _ hi, jordan_pow φ B hB hi]
  have hx : (⟨(ssPart B hB x).left,x.right⟩ : G ⋊[φ] Δ) = ssPart B hB x :=
    SemidirectProduct.ext rfl (ssPart_right φ B hB x).symm
  exact congrArg (fun z : G ⋊[φ] Δ =>
    Quot.mk (TwistedConj φ (x.right ^ n)) (z ^ n).left) hx.symm

end Coefficients
end LFInfra.LocalGlobalWild
end
