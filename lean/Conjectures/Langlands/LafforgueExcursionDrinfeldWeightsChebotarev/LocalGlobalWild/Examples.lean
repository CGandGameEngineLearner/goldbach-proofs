
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.Covers




noncomputable section
namespace LFInfra.LocalGlobalWild

open scoped LFInfra.LocalGlobalWild.GlobalFunctionFieldPlace

namespace Covers
open FunctionFieldWeilProjection AbsoluteInertia ValuationOrbit
open WeilGroupDegree FunctionFieldOpenWeil Polynomial
open scoped Pointwise
variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (f : k[X])

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- A rational pole upstairs, a rational place downstairs, the exact
ramification index, and matching for every prolongation and every
unramified observation. This includes observations on each open quotient. -/
def Regression (n : ℕ) : Prop :=
  FiniteDimensional (base f) (RatFunc k) ∧ Algebra.IsSeparable (base f) (RatFunc k) ∧
  Module.finrank (base f) (RatFunc k) = n ∧
  ∃ e : RatFunc k ≃ₐ[k] base f, (e RatFunc.X).val = z f ∧
    (∀ x, (e x).val.intDegree = x.intDegree * n) ∧
    ∃ v : GlobalFunctionFieldPlace k (base f), ∃ h : Lies v (ratFuncInftyPlace k),
      v.degree = 1 ∧ residueIndex v (ratFuncInftyPlace k) h = 1 ∧
      ∃ c : Closures (base f) (RatFunc k),
        ∀ A : Above v, ∃ a, Lifts v A p a ∧
          ∀ B : Above (ratFuncInftyPlace k), ∃ b, Lifts (ratFuncInftyPlace k) B p b ∧
            ∃ t u : weilSubgroup (projection k (base f) p), t.val = c.res b.val ∧
              ∀ {Z : Type} [Group Z] (ρ : weilSubgroup (projection k (base f) p) →* Z),
              (∀ i, i.val ∈ inertia A.val → ρ i = 1) → ρ t = ρ u * ρ a * (ρ u)⁻¹

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem rational_residue {F E : Type} [Field F] [Field E] [Algebra F E]
    [Algebra k F] [Algebra k E] [Algebra (RatFunc k) F] [Algebra (RatFunc k) E]
    (hf : IsGlobalFunctionField k F) (he : IsGlobalFunctionField k E)
    {v : GlobalFunctionFieldPlace k F} {w : GlobalFunctionFieldPlace k E}
    (h : Lies v w) (hw : w.degree = 1) :
    v.degree = 1 ∧ residueIndex v w h = 1 ∧
      Nat.card w.residueField = Nat.card v.residueField ^ 1 := by
  have := finiteDimensional_residueField w he
  have : Finite w.residueField := Module.finite_of_finite k
  obtain ⟨_,e⟩ := residueIndex_spec v w h
  rw [w.residueField_card he,v.residueField_card hf,← pow_mul] at e
  have kbig : 1 < Nat.card k := by
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have eq := (pow_right_strictMono₀ kbig).injective e
  have dv : v.degree = 1 := Nat.eq_one_of_dvd_one ⟨_,hw.symm.trans eq⟩
  rw [hw,dv,one_mul] at eq
  exact ⟨dv,eq.symm,by rw [w.residueField_card he,v.residueField_card hf,hw,dv,pow_one,pow_one]⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem regression {n : ℕ} (pos : 0 < n) (d : f.natDegree = n) (der : derivative f ≠ 0) :
    Regression p f n := by
  subst n
  have sep := separable f pos der
  have tr := (z f).transcendental_of_ne_C (nonconstant f pos)
  have fin := FunctionField.finiteDimensional_of_adjoin_transcendental tr
  obtain ⟨v,h⟩ := place f pos
  let : Algebra (RatFunc k) (base f) := (equiv f pos).toRingEquiv.toRingHom.toAlgebra
  have hf := globalField f pos
  have he := ratFunc_isGlobalFunctionField k inferInstance
  obtain ⟨dv,idx,eq⟩ := rational_residue hf he h (ratFuncInftyPlace_degree k)
  let c := chooseClosures (base f) (RatFunc k)
  refine ⟨fin,sep,size f,equiv f pos,RatFunc.algEquivOfTranscendental_X _ _,
    pole f pos,v,h,dv,idx,c,fun A => ?_⟩
  obtain ⟨a,ha,_⟩ := weil_lift v A hf p
  refine ⟨a,ha,fun B => ?_⟩
  obtain ⟨b,hb,_⟩ := weil_lift _ B he p
  obtain ⟨u,_,matchLift⟩ := uniform p A a ha c h B hf eq
  obtain ⟨t,ht,read,_⟩ := matchLift b hb
  refine ⟨b,hb,t,u,ht,fun {_} _ ρ hu => ?_⟩
  simpa only [pow_one] using read ρ hu

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem artinSchreier : Regression p ((X : k[X]) ^ p - X) p := by
  have hp : Nat.Prime p := Fact.out
  refine regression p _ hp.pos ?_ ?_
  · rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X,natDegree_X_pow]
    exact hp.one_lt
  simp [derivative_X_pow]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem kummer (n : ℕ) (hn : 1 < n) (cop : Nat.Coprime p n) :
    Regression p ((X : k[X]) ^ n) n ∧ Nat.Coprime p n := by
  have hp : Nat.Prime p := Fact.out
  have ne : (n : k) ≠ 0 := fun h => (hp.coprime_iff_not_dvd.mp cop) ((CharP.cast_eq_zero_iff k p n).mp h)
  refine ⟨regression p _ (by omega) (natDegree_X_pow n) ?_,cop⟩
  rw [derivative_X_pow]
  exact mul_ne_zero (C_ne_zero.mpr ne) (pow_ne_zero _ X_ne_zero)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def Pair (p n : ℕ) [Fact p.Prime] :=
  Regression p ((X : (ZMod p)[X]) ^ n) n ∧ Nat.Coprime p n ∧
    Regression p ((X : (ZMod p)[X]) ^ p - X) p

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem pair (n : ℕ) (hn : 1 < n) (cop : Nat.Coprime p n) : Pair p n :=
  ⟨(kummer (k := ZMod p) p n hn cop).1,cop,artinSchreier (k := ZMod p) p⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem F₂ : Pair 2 3 := pair 2 3 (by decide) (by decide)
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem F₃ : Pair 3 2 := pair 3 2 (by decide) (by decide)
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem F₅ : Pair 5 2 := pair 5 2 (by decide) (by decide)

end Covers

end LFInfra.LocalGlobalWild
end
