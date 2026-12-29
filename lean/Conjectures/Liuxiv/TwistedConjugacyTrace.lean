import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

/-!
# Twisted conjugacy and trace coefficients

Source: Jihao Liu, *Global Langlands functoriality over function fields*,
liuxiv:2612.0205v1, §8, Theorem 8.4, pp. 196, 198–199 (the coefficient
pairing and cuspidality from closed legs). https://jihaoliu.org/abs/2612.0205v1/
The interface and the example follow whyself's proposal, goldbach-proofs PR #15838.

We treat the algebraic identities independently of the geometric construction
of the representations, using the convention α(s) = g s g⁻¹ and ρ(w) = g⁻¹.
-/

namespace Liuxiv.TwistedConjugacyTrace

universe u v w w' w'' uL uW
variable {k : Type u} [Field k] {Z : Type v} [Group Z]

section Coefficients

variable {V : Type w} [AddCommGroup V] [Module k V]

/-- The coefficient space for twisted conjugation. -/
def twistedCoeffSpace (α : Z ≃* Z) (rV : Z →* Module.End k V) :
    Submodule k (Z → Module.Dual k V) := by
  refine Submodule.ofLinearComb
    {a | ∀ (h z : Z) (v : V), a (α h * z * h⁻¹) v = a z (rV ((α h)⁻¹) v)}
    ⟨0, by intro h z v; rfl⟩ ?_
  intro a ha b hb c d h z v
  simp only [Pi.add_apply, LinearMap.add_apply, Pi.smul_apply, LinearMap.smul_apply,
    ha h z v, hb h z v]

private lemma act_inv {E : Type*} [AddCommGroup E] [Module k E]
    (r : Z →* Module.End k E) (z : Z) (x : E) : r z (r z⁻¹ x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

private lemma inv_act {E : Type*} [AddCommGroup E] [Module k E]
    (r : Z →* Module.End k E) (z : Z) (x : E) : r z⁻¹ (r z x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

variable {W : Type w'}

/-- The trace of the composition with evaluation in the second variable. -/
noncomputable def traceCoeff [AddCommGroup W] [Module k W] (rW : Z →* Module.End k W)
    (lam : W →ₗ[k] V →ₗ[k] W) (z : Z) : Module.Dual k V :=
  (LinearMap.trace k W).comp ((LinearMap.mulLeft k (rW z)).comp lam.flip)

theorem traceCoeff_mem_twistedCoeffSpace [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (α : Z ≃* Z) (rV : Z →* Module.End k V) (rW : Z →* Module.End k W)
    (lam : W →ₗ[k] V →ₗ[k] W)
    (hlam : ∀ (h : Z) (w : W) (v : V), lam (rW (α h) w) (rV (α h) v) = rW h (lam w v)) :
    traceCoeff rW lam ∈ twistedCoeffSpace α rV := by
  intro h z v
  have he : rW h⁻¹ * lam.flip v * rW (α h) = lam.flip (rV ((α h)⁻¹) v) := by
    ext w
    change rW h⁻¹ (lam (rW (α h) w) v) = lam w (rV ((α h)⁻¹) v)
    have hh := hlam h w (rV ((α h)⁻¹) v)
    rw [act_inv] at hh
    rw [hh, inv_act]
  change LinearMap.trace k W (rW (α h * z * h⁻¹) * lam.flip v) =
    LinearMap.trace k W (rW z * lam.flip (rV ((α h)⁻¹) v))
  rw [map_mul rW, map_mul rW, mul_assoc, mul_assoc, LinearMap.trace_mul_comm k (rW (α h)),
    mul_assoc, he]

variable {V' : Type w''} [AddCommGroup V'] [Module k V']

/-- Apply Frobenius only on the specified legs. -/
def partialFrobApply (zJ : Z →* Module.End k V) (θJ : V' ≃ₗ[k] V)
    (a : Z → Module.Dual k V) (z : Z) : Module.Dual k V' :=
  (a z).comp ((zJ z).comp θJ.toLinearMap)

/-- The inverse uses the inverse action before applying the inverse intertwiner. -/
def partialFrobInvApply (zJ : Z →* Module.End k V) (θJ : V' ≃ₗ[k] V)
    (b : Z → Module.Dual k V') (z : Z) : Module.Dual k V :=
  (b z).comp (θJ.symm.toLinearMap.comp (zJ z⁻¹))

section Partial
variable (α : Z ≃* Z) (rV : Z →* Module.End k V) (rV' : Z →* Module.End k V')
    (zJ zJ' : Z →* Module.End k V) (zJ_p zJ'_p : Z →* Module.End k V')
    (hrV : ∀ h : Z, rV h = zJ h * zJ' h) (hrV' : ∀ h : Z, rV' h = zJ_p h * zJ'_p h)
    (hcommV : ∀ h₁ h₂ : Z, Commute (zJ h₁) (zJ' h₂))
    (θJ : V' ≃ₗ[k] V)
    (hθJ : ∀ (h : Z) (v' : V'), θJ (zJ_p h v') = zJ (α.symm h) (θJ v'))
    (hθJ' : ∀ (h : Z) (v' : V'), θJ (zJ'_p h v') = zJ' h (θJ v'))

include hrV hrV' hcommV hθJ hθJ'

/-- The pointwise intertwining identity controls both directions of the equivalence. -/
private lemma partial_transport (h z : Z) (v' : V') :
    rV ((α h)⁻¹) (zJ (α h * z * h⁻¹) (θJ v')) =
      zJ z (θJ (rV' ((α h)⁻¹) v')) := by
  rw [hrV, hrV', mul_apply_eq_comp, mul_apply_eq_comp, hθJ, hθJ', map_inv α.symm,
    α.symm_apply_apply, ← mul_apply_eq_comp (zJ' _) (zJ _), (hcommV _ _).symm.eq,
    mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul zJ, ← mul_assoc,
    inv_mul_cancel_left, map_mul zJ, mul_apply_eq_comp]

theorem partialFrobApply_mem {a : Z → Module.Dual k V} (ha : a ∈ twistedCoeffSpace α rV) :
    partialFrobApply zJ θJ a ∈ twistedCoeffSpace α rV' := by
  intro h z v'
  change a (α h * z * h⁻¹) (zJ (α h * z * h⁻¹) (θJ v')) =
    a z (zJ z (θJ (rV' ((α h)⁻¹) v')))
  rw [ha h z, partial_transport α rV rV' zJ zJ' zJ_p zJ'_p hrV hrV' hcommV θJ hθJ hθJ']

theorem partialFrobInvApply_mem {b : Z → Module.Dual k V'} (hb : b ∈ twistedCoeffSpace α rV') :
    partialFrobInvApply zJ θJ b ∈ twistedCoeffSpace α rV := by
  intro h z v
  let t := α h * z * h⁻¹
  let v' := θJ.symm (zJ t⁻¹ v)
  have h1 : zJ t (θJ v') = v := by rw [show θJ v' = _ from θJ.apply_symm_apply _, act_inv]
  have h2 := partial_transport α rV rV' zJ zJ' zJ_p zJ'_p hrV hrV' hcommV θJ hθJ hθJ' h z v'
  rw [h1] at h2
  change b t v' = b z (θJ.symm (zJ z⁻¹ (rV ((α h)⁻¹) v)))
  rw [hb h z v', h2, inv_act, θJ.symm_apply_apply]

/-- Frobenius on the selected legs induces a linear equivalence of coefficient spaces. -/
def partialFrobEquiv : twistedCoeffSpace α rV ≃ₗ[k] twistedCoeffSpace α rV' where
  toFun a := ⟨partialFrobApply zJ θJ a,
    partialFrobApply_mem α rV rV' zJ zJ' zJ_p zJ'_p hrV hrV' hcommV θJ hθJ hθJ' a.property⟩
  invFun b := ⟨partialFrobInvApply zJ θJ b,
    partialFrobInvApply_mem α rV rV' zJ zJ' zJ_p zJ'_p hrV hrV' hcommV θJ hθJ hθJ' b.property⟩
  left_inv a := by
    apply Subtype.ext
    funext z
    apply LinearMap.ext
    intro v
    change a.val z (zJ z (θJ (θJ.symm (zJ z⁻¹ v)))) = a.val z v
    rw [θJ.apply_symm_apply, act_inv]
  right_inv b := by
    apply Subtype.ext
    funext z
    apply LinearMap.ext
    intro v'
    change b.val z (θJ.symm (zJ z⁻¹ (zJ z (θJ v')))) = b.val z v'
    rw [inv_act, θJ.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Partial
end Coefficients

section Regular
variable {Q : Type w} [Group Q]

/-- Left regular representation pulled back along the quotient map. -/
def regRep (q : Z →* Q) : Z →* Module.End k (Q → k) where
  toFun z := {
    toFun f t := f ((q z)⁻¹ * t)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by ext f t; change f ((q 1)⁻¹ * t) = f t; simp
  map_mul' z h := by
    ext f t
    change f ((q (z * h))⁻¹ * t) = f ((q h)⁻¹ * ((q z)⁻¹ * t))
    rw [map_mul q, mul_inv_rev, mul_assoc]

/-- Pullback by the automorphism on the quotient. -/
def regLambda (αQ : Q ≃* Q) : Module.End k (Q → k) where
  toFun f t := f (αQ t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem regLambda_equivariant (α : Z ≃* Z) (q : Z →* Q) (αQ : Q ≃* Q)
    (hqα : ∀ z : Z, q (α z) = αQ (q z)) (z : Z) (f : Q → k) :
    regLambda αQ (regRep (k := k) q (α z) f) = regRep (k := k) q z (regLambda αQ f) := by
  funext t
  change f ((q (α z))⁻¹ * αQ t) = f (αQ ((q z)⁻¹ * t))
  rw [hqα, map_mul αQ, map_inv]

/-- In the delta-function basis, the diagonal entries count fixed points. -/
theorem trace_regRep_comp_regLambda_eq_card [Fintype Q] [DecidableEq Q]
    (q : Z →* Q) (αQ : Q ≃* Q) (z : Z) :
    LinearMap.trace k (Q → k) ((regRep (k := k) q z).comp (regLambda αQ)) =
      ((Finset.univ.filter fun t : Q => t = q z * αQ.symm t).card : k) := by
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k Q), Matrix.trace, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  change (Pi.single t 1 : Q → k) (αQ ((q z)⁻¹ * t)) = _
  simp only [Pi.single_apply, ← αQ.eq_symm_apply, inv_mul_eq_iff_eq_mul]

/-- Lift a solution in the finite quotient by correcting its defect in the kernel. -/
private lemma lift_lang (α : Z ≃* Z) (q : Z →* Q) (hq_surj : Function.Surjective q)
    (αQ : Q ≃* Q) (hqα : ∀ z : Z, q (α z) = αQ (q z))
    (hLang : ∀ u ∈ q.ker, ∃ s ∈ q.ker, α s * s⁻¹ = u)
    {z : Z} {t : Q} (ht : t = q z * αQ.symm t) : ∃ s : Z, z = α s * s⁻¹ := by
  obtain ⟨a, ha⟩ := hq_surj (αQ.symm t)
  have hu : (α a)⁻¹ * (z * a) ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul q, map_inv, map_mul q, hqα, ha,
      αQ.apply_symm_apply, ← ht, inv_mul_cancel]
  obtain ⟨s, _, hs⟩ := hLang _ hu
  refine ⟨a * s, ?_⟩
  rw [map_mul α, mul_inv_rev, ← mul_assoc, mul_assoc (α a) (α s), hs,
    mul_inv_cancel_left, mul_inv_cancel_right]

open scoped Classical in
/-- On the support, translation identifies all solutions with the fixed subgroup.
Off the support there are no solutions, by Lang surjectivity on the kernel. -/
theorem trace_regRep_comp_regLambda_lang [Fintype Q] [DecidableEq Q]
    (α : Z ≃* Z) (q : Z →* Q) (hq_surj : Function.Surjective q)
    (αQ : Q ≃* Q) (hqα : ∀ z : Z, q (α z) = αQ (q z))
    (hLang : ∀ u ∈ q.ker, ∃ s ∈ q.ker, α s * s⁻¹ = u) (z : Z) :
    LinearMap.trace k (Q → k) ((regRep (k := k) q z).comp (regLambda αQ)) =
      if ∃ s : Z, z = α s * s⁻¹ then
        ((Finset.univ.filter fun t : Q => αQ t = t).card : k) else 0 := by
  rw [trace_regRep_comp_regLambda_eq_card]
  split
  · next h =>
    obtain ⟨s, rfl⟩ := h
    congr 1
    symm
    apply Finset.card_equiv (Equiv.mulLeft (q (α s)))
    intro t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change αQ t = t ↔ q (α s) * t = q (α s * s⁻¹) * αQ.symm (q (α s) * t)
    rw [map_mul q, map_inv q, map_mul αQ.symm, hqα, αQ.symm_apply_apply,
      mul_assoc, inv_mul_cancel_left, mul_right_inj, αQ.eq_symm_apply]
  · next h =>
    have empty : (Finset.univ.filter fun t : Q => t = q z * αQ.symm t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact h (lift_lang α q hq_surj αQ hqα hLang (Finset.mem_filter.mp ht).2)
    rw [empty, Finset.card_empty, Nat.cast_zero]

end Regular

section Weil

variable {L : Type uL} {W : Type uW} [Group L] [Group W]

/-- Removing the chosen degree-one lift leaves an element of the kernel. -/
private lemma degree_kernel (deg : W →* Multiplicative ℤ) (w : W)
    (hdeg_w : deg w = Multiplicative.ofAdd (1 : ℤ)) (x : W) :
    x * (w ^ (deg x).toAdd)⁻¹ ∈ deg.ker := by
  rw [MonoidHom.mem_ker, map_mul deg, map_inv, map_zpow, hdeg_w, ← ofAdd_zsmul,
    zsmul_eq_mul, Int.cast_id, mul_one, ofAdd_toAdd, mul_inv_cancel]

/-- The degree correction belongs to the normalized subgroup, also for negative degrees. -/
private lemma correction_mem (g : L) (Zsub : Subgroup L)
    (hZnorm : ∀ z ∈ Zsub, g * z * g⁻¹ ∈ Zsub ∧ g⁻¹ * z * g ∈ Zsub)
    {z : L} (hz : z ∈ Zsub) (n : ℤ) :
    g ^ n * (z * g⁻¹) ^ n ∈ Zsub := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add g, add_comm, zpow_add (z * g⁻¹), zpow_one, zpow_one]
    convert (hZnorm _ (Zsub.mul_mem ih hz)).1 using 1
    group
  | pred i ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add g, add_comm, zpow_add (z * g⁻¹),
      zpow_neg_one, zpow_neg_one]
    convert Zsub.mul_mem (hZnorm _ ih).2 (Zsub.inv_mem hz) using 1
    group

variable (deg : W →* Multiplicative ℤ) (w : W)
    (hdeg_w : deg w = Multiplicative.ofAdd (1 : ℤ)) (ρ : W →* L) (g : L)
    (hρw : ρ w = g⁻¹) (Zsub : Subgroup L)
    (hZnorm : ∀ z ∈ Zsub, g * z * g⁻¹ ∈ Zsub ∧ g⁻¹ * z * g ∈ Zsub)
    (hZcent : ∀ z ∈ Zsub, ∀ x ∈ deg.ker, Commute z (ρ x))

/-- Replace the lift image by z g⁻¹ without changing the restriction to the kernel.
The correction is multiplied on the right of the original parameter. -/
def twistedWeilParam {z : L} (hz : z ∈ Zsub) : W →* L where
  toFun x := ρ x * (g ^ (deg x).toAdd * (z * g⁻¹) ^ (deg x).toAdd)
  map_one' := by simp
  map_mul' x y := by
    let c : ℤ → L := fun n => g ^ n * (z * g⁻¹) ^ n
    have shift (n : ℤ) : c n * ρ y =
        ρ y * (g ^ (deg y).toAdd * c n * (g ^ (deg y).toAdd)⁻¹) := by
      have hh := (hZcent (c n) (correction_mem g Zsub hZnorm hz n)
        _ (degree_kernel deg w hdeg_w y)).eq
      rw [map_mul ρ, map_inv, map_zpow, hρw, inv_zpow, inv_inv] at hh
      calc
        _ = (c n * (ρ y * g ^ (deg y).toAdd)) * (g ^ (deg y).toAdd)⁻¹ := by group
        _ = _ := by rw [hh]; group
    have law (n m : ℤ) : c (n + m) = (g ^ m * c n * (g ^ m)⁻¹) * c m := by
      dsimp only [c]
      rw [add_comm n m, zpow_add g, add_comm m n, zpow_add (z * g⁻¹)]
      group
    change ρ (x * y) * c (deg (x * y)).toAdd = ρ x * c (deg x).toAdd * (ρ y * c (deg y).toAdd)
    rw [map_mul ρ, map_mul deg, toAdd_mul, law, ← mul_assoc (ρ x * _) (ρ y) _,
      mul_assoc (ρ x) (c _) (ρ y), shift]
    simp only [mul_assoc]

theorem twistedWeilParam_apply_ker {z : L} (hz : z ∈ Zsub) {x : W} (hx : x ∈ deg.ker) :
    twistedWeilParam deg w hdeg_w ρ g hρw Zsub hZnorm hZcent hz x = ρ x := by
  change ρ x * (g ^ (deg x).toAdd * (z * g⁻¹) ^ (deg x).toAdd) = ρ x
  simp [MonoidHom.mem_ker.mp hx]

theorem twistedWeilParam_apply_lift {z : L} (hz : z ∈ Zsub) :
    twistedWeilParam deg w hdeg_w ρ g hρw Zsub hZnorm hZcent hz w = z * g⁻¹ := by
  change ρ w * (g ^ (deg w).toAdd * (z * g⁻¹) ^ (deg w).toAdd) = z * g⁻¹
  rw [hdeg_w, hρw, toAdd_ofAdd, zpow_one, zpow_one, inv_mul_cancel_left]

/-- On Lang's image, the conjugating element is α(s), with α = Ad(g). -/
theorem twistedWeilParam_conj_on_support {s : L} (hs : s ∈ Zsub) :
    let αs : L := g * s * g⁻¹
    let hz : αs * s⁻¹ ∈ Zsub := Zsub.mul_mem (hZnorm s hs).1 (Zsub.inv_mem hs)
    ∀ x : W, αs * ρ x * αs⁻¹ =
      twistedWeilParam deg w hdeg_w ρ g hρw Zsub hZnorm hZcent hz x := by
  intro αs hz x
  let f := (MulAut.conj αs).toMonoidHom.comp ρ
  let p := twistedWeilParam deg w hdeg_w ρ g hρw Zsub hZnorm hZcent hz
  have hk {y : W} (hy : y ∈ deg.ker) : f y = p y := by
    change αs * ρ y * αs⁻¹ = twistedWeilParam _ _ _ _ _ _ _ _ _ hz y
    rw [twistedWeilParam_apply_ker _ _ _ _ _ _ _ _ _ _ hy]
    exact (hZcent _ (hZnorm s hs).1 y hy).mul_inv_cancel
  have hw : f w = p w := by
    change αs * ρ w * αs⁻¹ = twistedWeilParam _ _ _ _ _ _ _ _ _ hz w
    rw [twistedWeilParam_apply_lift, hρw]
    dsimp only [αs]
    group
  change f x = p x
  have he : x = x * (w ^ (deg x).toAdd)⁻¹ * w ^ (deg x).toAdd := by
    rw [inv_mul_cancel_right]
  rw [he, map_mul f, map_mul p, hk (degree_kernel deg w hdeg_w x), map_zpow, map_zpow, hw]

end Weil

/-- Inversion as an automorphism of the cyclic group of order three. -/
def exAutoZMod3 : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3) :=
  MulEquiv.inv _

/-- Every twisted permutation in this example has exactly one fixed point. -/
theorem ex_regular_trace_zmod3 (z : Multiplicative (ZMod 3)) :
    LinearMap.trace ℚ (Multiplicative (ZMod 3) → ℚ)
      ((regRep (k := ℚ) (MonoidHom.id _) z).comp (regLambda exAutoZMod3)) = 1 := by
  rw [trace_regRep_comp_regLambda_eq_card]
  have hc : ∀ a : Multiplicative (ZMod 3),
      (Finset.univ.filter fun t => t = a * exAutoZMod3.symm t).card = 1 := by decide
  rw [hc, Nat.cast_one]

end Liuxiv.TwistedConjugacyTrace
