import Conjectures.Liuxiv.WeilGroupDegree
import Conjectures.Liuxiv.LGroupHomomorphism
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.NoncommProd

/-!
# Central twists of a Weil homomorphism

Liu, liuxiv:2612.0205v2, Set-up 2.1(7), p. 9 and Proposition 2.4, pp. 13–15.
For the norm convention of T000040, the central element raised to the positive
degree in v2 is the value at the inverse of the field size. The cocycle argument
requires centrality only in the source group.
-/

noncomputable section

namespace Liuxiv.DualCenterNormTwist

open Liuxiv.WeilGroupDegree Liuxiv.LGroupHomomorphism

/-- On positive inputs use the real logarithm, including for complex exponents. -/
def posRealCPow (u : ℝ) (c : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp (c * (Real.log u : ℂ))) (Complex.exp_ne_zero _)

theorem posRealCPow_one (c : ℂ) : posRealCPow 1 c = 1 := by
  apply Units.ext
  simp [posRealCPow]

theorem posRealCPow_zero (u : ℝ) : posRealCPow u 0 = 1 := by
  apply Units.ext
  simp [posRealCPow]

theorem posRealCPow_add (u : ℝ) (c₁ c₂ : ℂ) :
    posRealCPow u (c₁ + c₂) = posRealCPow u c₁ * posRealCPow u c₂ := by
  apply Units.ext
  simp [posRealCPow, add_mul, Complex.exp_add]

theorem posRealCPow_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (c : ℂ) :
    posRealCPow (u * v) c = posRealCPow u c * posRealCPow v c := by
  apply Units.ext
  simp [posRealCPow, Real.log_mul hu.ne' hv.ne', mul_add, Complex.exp_add]

theorem posRealCPow_inv (u : ℝ) (c : ℂ) :
    posRealCPow u⁻¹ c = (posRealCPow u c)⁻¹ := by
  apply Units.ext
  rw [Units.val_inv_eq_inv_val]
  simp [posRealCPow, Real.log_inv, Complex.exp_neg]

theorem posRealCPow_zpow (u : ℝ) (c : ℂ) (d : ℤ) :
    posRealCPow (u ^ d) c = posRealCPow u c ^ d := by
  apply Units.ext
  rw [Units.val_zpow_eq_zpow_val]
  change Complex.exp (c * (Real.log (u ^ d) : ℂ)) = Complex.exp (c * (Real.log u : ℂ)) ^ d
  rw [Real.log_zpow, Complex.ofReal_mul, Complex.ofReal_intCast, mul_left_comm,
    Complex.exp_int_mul]

section Center

variable {M ι : Type*} [Group M] [Fintype ι]
  (χ : ι → (ℂˣ →* M)) (hχ_center : ∀ i z m, Commute (χ i z) m) (c : ι → ℂ)

/-- Multiply the central coordinates without choosing an order on the indices. -/
private def centralProduct : (ι → ℂˣ) →* M where
  toFun x := Finset.univ.noncommProd (fun i => χ i (x i))
    (fun i _ _ _ _ => hχ_center i _ _)
  map_one' := by
    apply Finset.noncommProd_induction _ _ _ (fun m => m = 1)
    · intro a b ha hb
      rw [ha, hb, one_mul]
    · rfl
    · intro i _
      exact map_one (χ i)
  map_mul' := by
    intro x y
    refine Eq.trans ?_ (Finset.noncommProd_mul_distrib (s := Finset.univ)
      (fun i => χ i (x i)) (fun i => χ i (y i))
      (fun i _ _ _ _ => hχ_center i _ _) (fun i _ _ _ _ => hχ_center i _ _)
      (fun i _ _ _ _ => hχ_center i _ _))
    exact Finset.noncommProd_congr (g := (fun i => χ i (x i)) * (fun i => χ i (y i)))
      rfl (fun i _ => map_mul (χ i) (x i) (y i)) (fun i _ _ _ _ => hχ_center i _ _)

def normTwistElem (u : ℝ) : M :=
  centralProduct χ hχ_center (fun i => posRealCPow u (c i))

theorem normTwistElem_comm (u : ℝ) (m : M) :
    Commute (normTwistElem χ hχ_center c u) m := by
  apply Commute.symm
  exact Finset.noncommProd_commute _ (fun i => χ i (posRealCPow u (c i)))
    (fun i _ _ _ _ => hχ_center i _ _) m (fun i _ => (hχ_center i _ m).symm)

theorem normTwistElem_one : normTwistElem χ hχ_center c 1 = 1 := by
  unfold normTwistElem
  simp only [posRealCPow_one]
  exact map_one (centralProduct χ hχ_center)

theorem normTwistElem_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    normTwistElem χ hχ_center c (u * v) =
      normTwistElem χ hχ_center c u * normTwistElem χ hχ_center c v := by
  unfold normTwistElem
  rw [← map_mul]
  exact congrArg (centralProduct χ hχ_center) (funext fun i => posRealCPow_mul hu hv (c i))

theorem normTwistElem_inv (u : ℝ) :
    normTwistElem χ hχ_center c u⁻¹ = (normTwistElem χ hχ_center c u)⁻¹ := by
  unfold normTwistElem
  rw [← map_inv]
  exact congrArg (centralProduct χ hχ_center) (funext fun i => posRealCPow_inv u (c i))

theorem normTwistElem_zpow (u : ℝ) (d : ℤ) :
    normTwistElem χ hχ_center c (u ^ d) = normTwistElem χ hχ_center c u ^ d := by
  unfold normTwistElem
  rw [← map_zpow]
  exact congrArg (centralProduct χ hχ_center) (funext fun i => posRealCPow_zpow u (c i) d)

theorem normTwistElem_fixed {W : Type*} [Group W] (φM : W →* MulAut M)
    (hfixed : ∀ i w z, φM w (χ i z) = χ i z) (w : W) (u : ℝ) :
    φM w (normTwistElem χ hχ_center c u) = normTwistElem χ hχ_center c u := by
  refine (Finset.map_noncommProd Finset.univ (fun i => χ i (posRealCPow u (c i)))
    (fun i _ _ _ _ => hχ_center i _ _) (φM w)).trans ?_
  exact Finset.noncommProd_congr (f := fun i => φM w (χ i (posRealCPow u (c i))))
    (g := fun i => χ i (posRealCPow u (c i))) rfl (fun i _ => hfixed i w _)
    (fun i _ _ _ _ => (hχ_center i _ _).map (φM w))

theorem pushforward_normTwistElem {L : Type*} [Group L] (β : M →* L)
    (hβ_center : ∀ i z l, Commute (β (χ i z)) l) (u : ℝ) :
    β (normTwistElem χ hχ_center c u) =
      normTwistElem (fun i => β.comp (χ i)) hβ_center c u := by
  exact Finset.map_noncommProd Finset.univ (fun i => χ i (posRealCPow u (c i)))
    (fun i _ _ _ _ => hχ_center i _ _) β

end Center

section Cocycle

variable {M H W : Type*} [Group M] [Group H] [Group W]
  {φM : W →* MulAut M} {φH : W →* MulAut H}
  (d : WeilCocycleData φM φH) (z : W →* M)
  (hz : ∀ w m, Commute (z w) m) (hfixed : ∀ w u, φM w (z u) = z u)

/-- Precompose with the source twist. The image of the center need only commute
with the image of the source. -/
def centerTwistedData : WeilCocycleData φM φH where
  f := d.f
  a w := d.f (z w) * d.a w
  cocycle w u := by
    have h := d.intertwine w (z u)
    rw [hfixed] at h
    rw [map_mul, map_mul, d.cocycle, map_mul (φH w)]
    conv_lhs => rw [h]
    group
  intertwine w m := by
    have h := (hz w (φM w m)).map d.f
    rw [d.intertwine] at h
    rw [d.intertwine, ← h.mul_inv_cancel]
    group

theorem cosetMap_centerTwistedData (w : W) (t : M) :
    cosetMap (centerTwistedData d z hz hfixed) w t = cosetMap d w (z w * t) := by
  change d.f t * (d.f (z w) * d.a w) = d.f (z w * t) * d.a w
  rw [(hz w t).eq, map_mul, mul_assoc]

theorem lHomEquiv_centerTwistedData (m : M) (w : W) :
    (lHomEquiv (centerTwistedData d z hz hfixed)).1 ⟨m, w⟩ =
      (lHomEquiv d).1 ⟨z w * m, w⟩ :=
  SemidirectProduct.ext (cosetMap_centerTwistedData d z hz hfixed w m) rfl

end Cocycle

section Weil

variable {Γ M H ι : Type*} [Group Γ] [Group M] [Group H] [Fintype ι]
  (proj : Γ →* Multiplicative ProfiniteInt) {q : ℝ} (hq : 0 < q)
  (χ : ι → (ℂˣ →* M)) (hχ_center : ∀ i z m, Commute (χ i z) m) (c : ι → ℂ)

def weilNormTwistHom : weilSubgroup proj →* M where
  toFun w := normTwistElem χ hχ_center c (weilNorm q proj w)
  map_one' := by rw [weilNorm_one, normTwistElem_one]
  map_mul' x y := by
    rw [weilNorm_mul proj hq]
    exact normTwistElem_mul χ hχ_center c (weilNorm_pos proj hq x) (weilNorm_pos proj hq y)

theorem weilNormTwistHom_apply (w : weilSubgroup proj) :
    weilNormTwistHom proj hq χ hχ_center c w =
      normTwistElem χ hχ_center c (weilNorm q proj w) := rfl

theorem weilNormTwistHom_eq_one_of_mem_ker (w : weilSubgroup proj) (hw : proj w.val = 1) :
    weilNormTwistHom proj hq χ hχ_center c w = 1 := by
  rw [weilNormTwistHom_apply, weilNorm_eq_one_of_mem_ker proj q w (MonoidHom.mem_ker.mpr hw),
    normTwistElem_one]

theorem weilNormTwistHom_frob (Φ : weilSubgroup proj) (dv : ℕ)
    (hd : degInt proj Φ = (dv : ℤ)) :
    weilNormTwistHom proj hq χ hχ_center c Φ = normTwistElem χ hχ_center c ((q ^ dv)⁻¹) := by
  rw [weilNormTwistHom_apply, weilNorm_frob proj q Φ dv hd]

/-- The positive-degree form of the twist in v2, Proposition 2.4(2). -/
theorem weilNormTwistHom_degree (w : weilSubgroup proj) :
    weilNormTwistHom proj hq χ hχ_center c w =
      normTwistElem χ hχ_center c q⁻¹ ^ degInt proj w := by
  rw [weilNormTwistHom_apply, weilNorm, zpow_neg, ← inv_zpow, normTwistElem_zpow]

theorem normTwistElem_weilNorm_restrict (S : Subgroup Γ) (a : ℕ+)
    (cH : S →* Multiplicative ProfiniteInt)
    (hscale : ∀ g : S, ((a : ℕ) : ProfiniteInt) * (cH g).toAdd = (proj g.val).toAdd)
    (q : ℝ) (h : weilSubgroup cH) (h' : weilSubgroup proj) (he : h'.val = h.val.val) :
    normTwistElem χ hχ_center c (weilNorm (q ^ (a : ℕ)) cH h) =
      normTwistElem χ hχ_center c (weilNorm q proj h') := by
  rw [weilNorm_restrict proj S a cH hscale q h h' he]

variable {φM : weilSubgroup proj →* MulAut M} {φH : weilSubgroup proj →* MulAut H}
  (d : WeilCocycleData φM φH) (hfixed : ∀ i w z, φM w (χ i z) = χ i z)

def weilNormTwistedData : WeilCocycleData φM φH :=
  centerTwistedData d (weilNormTwistHom proj hq χ hχ_center c)
    (fun w m => normTwistElem_comm χ hχ_center c (weilNorm q proj w) m)
    (fun w u => normTwistElem_fixed χ hχ_center c φM hfixed w (weilNorm q proj u))

theorem weilNormTwistedData_f :
    (weilNormTwistedData proj hq χ hχ_center c d hfixed).f = d.f := rfl

theorem weilNormTwistedData_a (w : weilSubgroup proj) :
    (weilNormTwistedData proj hq χ hχ_center c d hfixed).a w =
      d.f (weilNormTwistHom proj hq χ hχ_center c w) * d.a w := rfl

theorem lHomEquiv_weilNormTwistedData (m : M) (w : weilSubgroup proj) :
    (lHomEquiv (weilNormTwistedData proj hq χ hχ_center c d hfixed)).1 ⟨m, w⟩ =
      (lHomEquiv d).1 ⟨normTwistElem χ hχ_center c (weilNorm q proj w) * m, w⟩ := by
  unfold weilNormTwistedData
  erw [lHomEquiv_centerTwistedData]
  rfl

theorem weilNormTwistedData_unramified (w : weilSubgroup proj)
    (hw : proj w.val = 1) (ha : d.a w = 1) :
    (weilNormTwistedData proj hq χ hχ_center c d hfixed).a w = 1 := by
  rw [weilNormTwistedData_a, weilNormTwistHom_eq_one_of_mem_ker proj hq χ hχ_center c w hw,
    map_one, ha, one_mul]

theorem cosetMap_weilNormTwistedData_frob (Φ : weilSubgroup proj) (dv : ℕ)
    (hd : degInt proj Φ = (dv : ℤ)) (t : M) :
    cosetMap (weilNormTwistedData proj hq χ hχ_center c d hfixed) Φ t =
      cosetMap d Φ (normTwistElem χ hχ_center c ((q ^ dv)⁻¹) * t) := by
  unfold weilNormTwistedData
  erw [cosetMap_centerTwistedData]
  rw [weilNormTwistHom_frob proj hq χ hχ_center c Φ dv hd]

end Weil

end Liuxiv.DualCenterNormTwist
