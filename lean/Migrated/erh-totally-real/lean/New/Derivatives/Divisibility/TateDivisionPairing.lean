import New.Derivatives.Divisibility.MarkedResidueLabels
import New.Reduction.Data.TateReflexPolarization

/-! # Recovering the polarized idelic multiplier from the marked division pairings

The normalized level-N pairing on two integral numerators is the finite
self-dual character of their skew trace product divided by N. Testing the
first generator against the rational integral labels at every level recovers
the entire finite-adelic trace form. The two Weil frames then give the global
Rosati factor, including for complex automorphisms moving the reflex field. -/

noncomputable section
set_option maxHeartbeats 250000
open New NumberField stdLattice
open scoped Classical
namespace New

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The marked level pairing on representatives in the integral finite adeles. -/
def markedDivisionPair (E : Type) [Field E] [CMType E] [WeilData E]
    (N : ℕ) (hN : N ≠ 0) (x y : Ô E) : ℂ :=
  selfDualAddChar E ((isUnit_natCast_finAdele hN).unit.inv * star x.val * y.val)

/-- Changing the second numerator by a multiple of the level preserves the pairing. -/
theorem markedDivisionPair_add_level (N : ℕ) (hN : N ≠ 0) (x y k : Ô E) :
    markedDivisionPair E N hN x (y + N * k) = markedDivisionPair E N hN x y := by
  let n := (isUnit_natCast_finAdele (E := E) hN).unit
  have hn : n.val = (N : 𝔸f E) := rfl
  have H : n.inv * star x.val * (y.val + N * k.val) =
      n.inv * star x.val * y.val + star x.val * k.val := by
    rw [← hn]
    linear_combination (norm := ring) (star x.val * k.val) * n.inv_val
  unfold markedDivisionPair
  change selfDualAddChar E (n.inv * star x.val * (y.val + N * k.val)) = _
  rw [H, AddChar.map_add_eq_mul, selfDualAddChar_eq_one_of_mem ((Ô E).mul_mem (star_mem_Ô x.prop) k.prop),mul_one]

/-- The finite frame idele read in the two original ideal coordinates. -/
def markedPairFrame (pe : PlaceEmbedding E) [W : WeilData (WithPlaceEmbedding E pe)] (a : (Ô E)ˣ) :
    (𝔸f E)ˣ := (show (𝔸f E)ˣ from W.α) * a.map (Ô E).subtype.toMonoidHom / (WeilData.α (E := E))

private theorem frame_ratio_from_trace {G : Type*} [CommGroup G] (κ j k α αs β βs u us : G)
    (h : κ * j * α * αs = k * β * βs * us * u) :
    β * u / α * (βs * us / αs) = κ * (j / k) := by
  apply mul_left_cancel (a := k * α * αs)
  calc
    _ = k * β * βs * us * u := by simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
    _ = κ * j * α * αs := h.symm
    _ = (k * k⁻¹) * (κ * j * α * αs) := by rw [mul_inv_cancel,one_mul]
    _ = _ := by rw [div_eq_mul_inv]; ac_rfl

/-- Equivariance on rational division numerators at every level gives the exact
Rosati ratio in the two physical frames. No positivity or CM reciprocity
hypothesis enters this comparison of pairings. -/
theorem markedPairFrame_mul_star (σ : ℂ ≃+* ℂ) (pe : PlaceEmbedding E)
    [W : WeilData (WithPlaceEmbedding E pe)] (a : (Ô E)ˣ)
    (pairing : ∀ (N : ℕ) (hN : N ≠ 0) (r : 𝓞 E),
      σ (markedDivisionPair E N hN 1 (algebraMap (𝓞 E) (Ô E) r)) =
        markedDivisionPair (WithPlaceEmbedding E pe) N hN a.val (a.val * algebraMap (𝓞 E) (Ô E) r)) :
    let b := markedPairFrame pe a
    let j := Units.mk0 (WeilData.j (E := E)) WeilData.j_ne_zero
    let j' : Eˣ := Units.mk0 W.j W.j_ne_zero
    b * star b = CMType.tateCyclotomicIdele E σ * principalIdele (j / j') := by
  intro b j j'
  let E' := WithPlaceEmbedding E pe
  have allInt (N : ℕ) (hN : N ≠ 0) (y : Ô E) :
      σ (markedDivisionPair E N hN 1 y) = markedDivisionPair E' N hN a.val (a.val*y) := by
    have hO : (N : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hN
    let r := residueLift (N : 𝓞 E) (denominatorReduction (N : 𝓞 E) hO y)
    obtain ⟨k,hk⟩ := residueLift_gap (N : 𝓞 E) hO y
    have hr : algebraMap (𝓞 E) (Ô E) r = y + N * k := by
      apply Subtype.ext
      simpa [r] using sub_eq_iff_eq_add'.mp hk
    have h := pairing N hN r
    rw [hr, markedDivisionPair_add_level, mul_add,
      show a.val * (N * k) = N * (a.val*k) by ring] at h
    exact h.trans (markedDivisionPair_add_level (E := WithPlaceEmbedding E pe) N hN a.val (a.val*y) (a.val*k))
  let α := WeilData.α (E := E)
  let β : (𝔸f E)ˣ := W.α
  let κ := CMType.tateCyclotomicIdele E σ
  let u := a.map (Ô E).subtype.toMonoidHom
  have heq : κ * principalIdele j * α * star α =
      principalIdele j' * β * star β * star u * u := by
    apply Units.ext
    apply eq_of_forall_ψf_mul_eq
    intro t
    obtain ⟨N,hN,hNt⟩ := exists_forall_mul_mem_Ô (fun _ : Unit ↦ t)
    let n := (isUnit_natCast_finAdele (E := E) hN).unit
    have hnt : n.inv * ((N : 𝔸f E) * t) = t := n.inv_mul_cancel_left t
    have h := allInt N hN ⟨(N : 𝔸f E) * t,hNt ()⟩
    let J := algebraMap E (𝔸f E) j.val * α.val * star α.val
    let T := algebraMap E (𝔸f E) j'.val * β.val * star β.val
    have read : σ (ψf E (J * (n.inv * star (1 : 𝔸f E) * (N * t)))) =
        ψf E (T * (n.inv * star u.val * (u.val * (N*t)))) := h
    rw [star_one,mul_one,hnt,show n.inv * star u.val * (u.val * (N*t)) =
      star u.val * u.val * t by linear_combination (norm := ring) star u.val * u.val * hnt,
      ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit] at read
    apply Subtype.ext
    change (ψf E (t * (κ.val * algebraMap E (𝔸f E) j.val * α.val * star α.val)) : ℂ) =
      ψf E (t * (algebraMap E (𝔸f E) j'.val * β.val * star β.val * star u.val * u.val))
    change (ψf E (κ.val * (J * t)) : ℂ) = ψf E (T * (star u.val * u.val * t)) at read
    rw [show t * (κ.val * algebraMap E (𝔸f E) j.val * α.val * star α.val) = κ.val * (J*t)
      by dsimp only [J]; ring,
      show t * (T * star u.val * u.val) = T * (star u.val * u.val * t) by ring]
    exact read
  change (β * u / α) * star (β * u / α) = κ * principalIdele (j / j')
  rw [map_div,star_div,star_mul']
  exact frame_ratio_from_trace κ (principalIdele j) (principalIdele j') α (star α) β (star β) u (star u) heq

namespace CMType
variable [Algebra E Ω]
local instance : Algebra (reflexField E) Ω := tateReflexAlgebra E

/-- On the marked pair of frames, the good-prime ray comparison and the
rational finite division readings determine one field scalar at all levels. -/
theorem existsUnique_markedPairFrame_reflex (j : E →ₐ[ℚ] galoisClosureC E) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ x : reflexField E, σ (x.val : ℂ) = (x.val : ℂ))
    (s : (𝔸f (reflexField E))ˣ) (hs : artinMap Gal(Ω/(reflexField E)) s = tateRestrictReflex E σ hσ)
    (pe : PlaceEmbedding E) [W : WeilData (WithPlaceEmbedding E pe)] (a : (Ô E)ˣ)
    (ray : ∀ (N : ℕ) [NeZero N], QuotientGroup.mk (markedPairFrame pe a)⁻¹ =
      reflexArithmeticClass E j N (tateRestrictReflex E σ hσ))
    (pairing : ∀ (N : ℕ) (hN : N ≠ 0) (r : 𝓞 E),
      σ (markedDivisionPair E N hN 1 (algebraMap (𝓞 E) (Ô E) r)) =
        markedDivisionPair (WithPlaceEmbedding E pe) N hN a.val (a.val * algebraMap (𝓞 E) (Ô E) r)) :
    ∃! x : Eˣ, markedPairFrame pe a = principalIdele x * s.map (reflexFiniteNorm E j) := by
  let b := markedPairFrame pe a
  have hb : artinMap Gal(Ω/E) b = tateHalfTransfer E (tateRestrict σ) := by
    apply eq_of_tateRayProjections
    intro N _
    exact (tateRayProjection_artin E N b).trans ((ray N).trans
      (tateHalfTransfer_reflex_ray E j (tateRestrictReflex E σ hσ) N).symm)
  have H := markedPairFrame_mul_star σ pe a pairing
  have hn : (b * star b) / tateCyclotomicIdele E σ ∈ principalIdele.range := by
    obtain ⟨x,hx⟩ : ∃ x : Eˣ, b * star b = tateCyclotomicIdele E σ * principalIdele x := ⟨_,H⟩
    exact ⟨x, by rw [hx,mul_div_cancel_left]⟩
  obtain ⟨x,hx⟩ := (reflexFiniteNorm_represents_tate E j σ (tateRestrictReflex E σ hσ) rfl s hs).2.2 b hb hn
  refine ⟨x,hx,fun y hy ↦ ?_⟩
  have he : principalIdele y = principalIdele x := mul_right_cancel (hy.symm.trans hx)
  exact Units.ext ((algebraMap E (𝔸f E)).injective (congrArg Units.val he))

end CMType
end New
