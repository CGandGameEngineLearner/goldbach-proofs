import Conjectures.Liuxiv.FunctorialityFromReciprocity
import Conjectures.Liuxiv.EffectiveSplittingAction
import Mathlib.LinearAlgebra.JordanChevalley

/-!
# Multiplicative Jordan factors and the effective splitting quotient

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(2),(5)–(6), pp. 7–9,
Proposition 2.5, Step 3, p. 16, and the projection after (25.11), p. 391.

Representations are linear tests on the two semidirect products. Uniqueness
only needs injectivity on the dual group, and descent does not require either
test to factor through the other. Existence on the source is a separate input.
-/

namespace Liuxiv.SplittingQuotientJordan

open SemidirectProduct EffectiveSplittingAction FunctorialityFromReciprocity

variable {K H Δ V V' : Type*} [Field K] [Group H] [Group Δ]
  [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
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

/-- In the form needed by the ssH_unique field of the reduction. -/
theorem ssPart_unique (h : HasJordan R) (hinj : Function.Injective (fun u : H => R (inl u)))
    (x s u : H ⋊[τ] Δ) (hx : x = s * u) (hc : Commute s u) (hs : (R s).IsSemisimple)
    (hu : ∃ a : H, u = inl a ∧ IsNilpotent (R u - 1)) : ssPart R h x = s := by
  obtain ⟨a, rfl, ha⟩ := hu
  obtain ⟨b, hb⟩ := ssPart_spec R h x
  exact (jordan_unique R hinj hb (u := b) (v := a) ⟨hx, hc, hs, ha⟩).1

variable [Finite Δ] (S : (H ⋊[effective τ] (Δ ⧸ τ.ker)) →* Module.End K V')
  (hs : ∀ a : H, (R (inl a)).IsSemisimple ↔ (S (inl a)).IsSemisimple)
  (hu : ∀ a : H, IsNilpotent (R (inl a) - 1) → IsNilpotent (S (inl a) - 1))

include hs hu

/-- The projection fixes the dual factor. For the other factor use the
positive-power comparison on its entire Frobenius coset. -/
theorem project_jordan {x s : H ⋊[τ] Δ} {u : H} (j : IsJordan R x s u) :
    IsJordan S (projection τ x) (projection τ s) u := by
  have hi : projection τ (inl u) = inl u :=
    SemidirectProduct.ext rfl (map_one (QuotientGroup.mk' τ.ker))
  refine ⟨by rw [j.1, map_mul, hi], ?_, (semisimple_iff τ R S hs s).mp j.2.2.1, hu u j.2.2.2⟩
  rw [← hi]
  exact j.2.1.map (projection τ)

theorem hasJordan_project (h : HasJordan R) : HasJordan S := by
  intro y
  obtain ⟨x, rfl⟩ := onto τ y
  obtain ⟨s, u, j⟩ := h x
  exact ⟨projection τ s, u, project_jordan R S hs hu j⟩

/-- The effective projection is the splitting quotient for Δ₀ = ker τ.
Uniqueness on the target suffices to compare the two choices. -/
theorem ssPart_quotient (h : HasJordan R)
    (hinj : Function.Injective (fun u : H => S (inl u))) (x : H ⋊[τ] Δ) :
    ssPart S (hasJordan_project R S hs hu h) (splittingQuotientHom τ (le_refl τ.ker) x) =
      splittingQuotientHom τ (le_refl τ.ker) (ssPart R h x) := by
  obtain ⟨u, j⟩ := ssPart_spec R h x
  obtain ⟨v, j'⟩ := ssPart_spec S (hasJordan_project R S hs hu h) (projection τ x)
  exact (jordan_unique S hinj j' (project_jordan R S hs hu j)).1

end Liuxiv.SplittingQuotientJordan
