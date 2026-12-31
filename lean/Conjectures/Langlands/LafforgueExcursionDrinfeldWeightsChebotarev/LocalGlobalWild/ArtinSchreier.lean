
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.Examples
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.Countermodels
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.WildInertia
import Mathlib.Tactic.LinearCombination




noncomputable section
namespace LFInfra.LocalGlobalWild

namespace ArtinSchreier
open FunctionFieldWeilProjection AbsoluteInertia ValuationOrbit IsLocalRing
open WeilGroupDegree FunctionFieldOpenWeil WeilPlaceConjugacy Polynomial Covers
open scoped Pointwise Classical


set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem fixed {F : Type} [Field F] [Algebra (ZMod 2) F] (v : GlobalFunctionFieldPlace (ZMod 2) F)
    (f : (ZMod 2)[X]) (pos : 0 < f.natDegree) (der : derivative f ≠ 0)
    (e : F ≃+* base f) (h : ∀ x, (e x).val ∈ ((ratFuncInftyPlace (ZMod 2))).valSubring ↔ x ∈ v.valSubring)
    (card : Nat.card ((ratFuncInftyPlace (ZMod 2))).residueField = Nat.card v.residueField)
    (t : F) (eq : (e t).val = RatFunc.X ^ 2 - RatFunc.X) :
    ∃ (A : Above v) (s : A.val.decompositionSubgroup F) (x : SeparableClosure F),
      IsGeometricFrob v A s ∧ x ^ 2 - x = algebraMap F _ t ∧ s.val x = x := by
  let : Algebra F (base f) := e.toRingHom.toAlgebra
  let : Algebra F (RatFunc (ZMod 2)) := ((algebraMap (base f) (RatFunc (ZMod 2))).comp e.toRingHom).toAlgebra
  let : IsScalarTower F (base f) (RatFunc (ZMod 2)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsSeparable F (base f) := by
    constructor
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact isSeparable_algebraMap (K := base f) y
  have := separable f pos der
  have := Algebra.IsSeparable.trans F (base f) (RatFunc (ZMod 2))
  let c := chooseClosures F (RatFunc (ZMod 2))
  have h' : Lies v ((ratFuncInftyPlace (ZMod 2))) := h
  obtain ⟨B⟩ := exists_above ((ratFuncInftyPlace (ZMod 2)))
  obtain ⟨s,hs⟩ := exists_frob ((ratFuncInftyPlace (ZMod 2))) B (ratFunc_isGlobalFunctionField _ inferInstance)
  let u := algebraMap (RatFunc (ZMod 2)) (SeparableClosure (RatFunc (ZMod 2))) RatFunc.X
  refine ⟨c.below h' B,c.decomp h' B s,c.e u,fun z => ?_,?_,?_⟩
  · rw [← card]
    exact c.restrict_frob h' B s hs z
  · rw [← c.fixes t,show algebraMap F (RatFunc (ZMod 2)) t = _ from eq,map_sub,map_pow,map_sub,map_pow]
  change c.e (s.val (c.e.symm (c.e u))) = _
  rw [c.e.symm_apply_apply,s.val.commutes]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem at_infinity (f : (ZMod 2)[X]) (pos : 0 < f.natDegree) (x : (RatFunc (ZMod 2))) :
    (equiv f pos x).val ∈ ((ratFuncInftyPlace (ZMod 2))).valSubring ↔ x ∈ ((ratFuncInftyPlace (ZMod 2))).valSubring := by
  change RatFunc.inftyValuation (ZMod 2) _ ≤ 1 ↔ RatFunc.inftyValuation (ZMod 2) x ≤ 1
  by_cases hx : x = 0
  · simp [hx]
  have nz : (equiv f pos x).val ≠ 0 := fun e => hx ((equiv f pos).injective
    (Subtype.ext (e.trans (congrArg Subtype.val (map_zero (equiv f pos))).symm)))
  simp only [RatFunc.inftyValuation_apply,RatFunc.inftyValuationDef,ite_eq_right hx,ite_eq_right nz,pole]
  simp
  have hp : (0 : ℤ) < f.natDegree := by exact_mod_cast pos
  exact ⟨fun h => le_of_not_gt (fun h' => (not_lt_of_ge h) (mul_pos h' hp)),
    fun h => mul_nonpos_of_nonpos_of_nonneg h hp.le⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def t : (SeparableClosure (RatFunc (ZMod 2))) := algebraMap (RatFunc (ZMod 2)) (SeparableClosure (RatFunc (ZMod 2))) RatFunc.X

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem first :
    ∃ (A : Above ((ratFuncInftyPlace (ZMod 2)))) (s : A.val.decompositionSubgroup (RatFunc (ZMod 2))) (x : (SeparableClosure (RatFunc (ZMod 2)))),
      IsGeometricFrob ((ratFuncInftyPlace (ZMod 2))) A s ∧ x ^ 2 - x = t ∧ s.val x = x := by
  let f : (ZMod 2)[X] := X ^ 2 - X
  have pos : 0 < f.natDegree := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
    · decide
    simp
  refine fixed ((ratFuncInftyPlace (ZMod 2))) f pos (by simp [f,show (1 : (ZMod 2)[X]) + 1 = 0 by
    simpa using congrArg (C : (ZMod 2) →+* (ZMod 2)[X]) (show (1 : (ZMod 2)) + 1 = 0 by decide)]) (equiv f pos).toRingEquiv
    (at_infinity f pos) rfl RatFunc.X ?_
  change (equiv f pos RatFunc.X).val = _
  rw [equiv,RatFunc.algEquivOfTranscendental_X]
  simp [z,f]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem second :
    ∃ (A : Above ((ratFuncInftyPlace (ZMod 2)))) (s : A.val.decompositionSubgroup (RatFunc (ZMod 2))) (x : (SeparableClosure (RatFunc (ZMod 2)))),
      IsGeometricFrob ((ratFuncInftyPlace (ZMod 2))) A s ∧ x ^ 2 - x = t + 1 ∧ s.val x = x := by
  let f : (ZMod 2)[X] := X ^ 2 - X - 1
  have pos : 0 < f.natDegree := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_sub_eq_left_of_natDegree_lt,
      natDegree_X_pow]
    · decide
    · simp
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  have h := fixed ((ratFuncInftyPlace (ZMod 2))) f pos (by simp [f,show (1 : (ZMod 2)[X]) + 1 = 0 by
    simpa using congrArg (C : (ZMod 2) →+* (ZMod 2)[X]) (show (1 : (ZMod 2)) + 1 = 0 by decide)]) (equiv f pos).toRingEquiv
    (at_infinity f pos) rfl (RatFunc.X + 1) (by
      change (equiv f pos (RatFunc.X + 1)).val = _
      rw [map_add,map_one]
      change (equiv f pos RatFunc.X).val + 1 = _
      rw [equiv,RatFunc.algEquivOfTranscendental_X]
      simp [z,f])
  simpa only [map_add,map_one,t] using h

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem moves_constant (A : Above ((ratFuncInftyPlace (ZMod 2)))) (s : A.val.decompositionSubgroup (RatFunc (ZMod 2)))
    (hs : IsGeometricFrob ((ratFuncInftyPlace (ZMod 2))) A s) (z : (SeparableClosure (RatFunc (ZMod 2)))) (hz : z ^ 2 - z = 1) (fix : s.val z = z) :
    False := by
  have mem : z ∈ A.val := by
    rcases A.val.mem_or_inv_mem z with h|h
    · exact h
    have ne : z ≠ 0 := by rintro rfl; simp at hz
    have eq : z - 1 = z⁻¹ := eq_inv_of_mul_eq_one_left (by rw [sub_mul,one_mul,← sq,hz])
    have h' : z - 1 ∈ A.val := eq.symm ▸ h
    simpa using add_mem h' A.val.one_mem
  let u : A.val := ⟨z,mem⟩
  have fix' : s • u = u := Subtype.ext fix
  have e := hs (residue A.val u)
  have hi : s⁻¹ • u = u := by rw [inv_smul_eq_iff]; exact fix'.symm
  rw [← ResidueField.residue_smul,hi] at e
  have card : Nat.card ((ratFuncInftyPlace (ZMod 2))).residueField = 2 := by
    rw [GlobalFunctionFieldPlace.residueField_card _ (ratFunc_isGlobalFunctionField _ inferInstance),
      ratFuncInftyPlace_degree,pow_one,Nat.card_eq_fintype_card,ZMod.card]
  have eq := congrArg (residue A.val) (show u ^ 2 - u = 1 from Subtype.ext hz)
  rw [card] at e
  rw [map_sub,map_pow,map_one,← e,sub_self] at eq
  exact zero_ne_one eq

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem roots (x : (SeparableClosure (RatFunc (ZMod 2)))) (hx : x ^ 2 - x = t) (g : Absolute (RatFunc (ZMod 2))) :
    g x = x ∨ g x = 1 - x := by
  have e : g x ^ 2 - g x = t := by rw [← map_pow,← map_sub,hx,t,g.commutes]
  have d : (g x - x) * (g x + x - 1) = 0 := by linear_combination e - hx
  exact (mul_eq_zero.mp d).imp sub_eq_zero.mp fun h => eq_sub_of_add_eq (sub_eq_zero.mp h)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def asChar (x : (SeparableClosure (RatFunc (ZMod 2)))) (hx : x ^ 2 - x = t) : (weilSubgroup (projection (ZMod 2) (RatFunc (ZMod 2)) 2)) →* ℂˣ where
  toFun g := if g.val x = x then 1 else -1
  map_one' := ite_eq_left rfl
  map_mul' g h := by
    change (if g.val (h.val x) = x then (1 : ℂˣ) else -1) = _
    by_cases a : h.val x = x
    · simp [a]
    have b := (roots x hx h.val).resolve_left a
    rw [ite_eq_right a,b,map_sub,map_one]
    by_cases c : g.val x = x
    · have ne : 1 - x ≠ x := fun e => a (b.trans e)
      simp [c,ne]
    have d := (roots x hx g.val).resolve_left c
    rw [ite_eq_right c,d,sub_sub_cancel,ite_eq_left rfl]
    simp

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem pair (A : Above ((ratFuncInftyPlace (ZMod 2)))) :
    ∃ (x y : (SeparableClosure (RatFunc (ZMod 2)))) (a b : (weilSubgroup (projection (ZMod 2) (RatFunc (ZMod 2)) 2))), x ^ 2 - x = t ∧ y ^ 2 - y = t + 1 ∧
      Lifts ((ratFuncInftyPlace (ZMod 2))) A 2 a ∧ Lifts ((ratFuncInftyPlace (ZMod 2))) A 2 b ∧
      (b * a⁻¹).val ∈ inertia A.val ∧ a.val x = x ∧ b.val y = y ∧ b.val x ≠ x := by
  obtain ⟨B,s,x,hs,hx,fx⟩ := first
  obtain ⟨D,r,y,hr,hy,fy⟩ := second
  obtain ⟨g,hg⟩ := field_move ((ratFuncInftyPlace (ZMod 2))) B A
  obtain ⟨l,hl⟩ := field_move ((ratFuncInftyPlace (ZMod 2))) D A
  have hf := ratFunc_isGlobalFunctionField (ZMod 2) inferInstance
  have ho := frob_move ((ratFuncInftyPlace (ZMod 2))) B A g hg s hs
  have hp := frob_move ((ratFuncInftyPlace (ZMod 2))) D A l hl r hr
  obtain ⟨a,ea,_⟩ := frob_degree ((ratFuncInftyPlace (ZMod 2))) hf 2 A _ ho
  obtain ⟨b,eb,_⟩ := frob_degree ((ratFuncInftyPlace (ZMod 2))) hf 2 A _ hp
  have h1 : g x ^ 2 - g x = t := by rw [← map_pow,← map_sub,hx,t,g.commutes]
  have h2 : l y ^ 2 - l y = t + 1 := by rw [← map_pow,← map_sub,hy,map_add,map_one,t,l.commutes]
  refine ⟨g x,l y,a,b,h1,h2,⟨_,ho,ea⟩,⟨_,hp,eb⟩,?_,?_,?_,?_⟩
  · change b.val * a.val⁻¹ ∈ _
    rw [ea,eb]
    exact frob_coset ((ratFuncInftyPlace (ZMod 2))) A _ _ hp ho
  · rw [ea]
    change g (s.val (g.symm (g x))) = _
    rw [g.symm_apply_apply,fx]
  · rw [eb]
    change l (r.val (l.symm (l y))) = _
    rw [l.symm_apply_apply,fy]
  intro he
  rw [eb] at he
  apply moves_constant A _ hp (l y - g x)
  · have hchar : (2 : (SeparableClosure (RatFunc (ZMod 2)))) = 0 := by exact_mod_cast CharP.cast_eq_zero (SeparableClosure (RatFunc (ZMod 2))) 2
    linear_combination h2 - h1 + (g x * (g x - l y)) * hchar
  rw [map_sub,he]
  change l (r.val (l.symm (l y))) - _ = _
  rw [l.symm_apply_apply,fy]

open Countermodels

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- On either quadratic fibre all odd powers induce the same permutation. -/
theorem odd_action (s : Absolute (RatFunc (ZMod 2))) (u : (SeparableClosure (RatFunc (ZMod 2)))) (h : s (u ^ 2 - u) = u ^ 2 - u)
    (n : ℕ) (hn : Odd n) : (s ^ n) u = s u := by
  rw [map_sub,map_pow] at h
  have fac : (s u - u) * (s u + u - 1) = 0 := by linear_combination h
  have fix : (s ^ 2) u = u := by
    rw [sq]
    change s (s u) = u
    rcases mul_eq_zero.mp fac with e | e
    · rw [sub_eq_zero.mp e,sub_eq_zero.mp e]
    have he := eq_sub_of_add_eq (sub_eq_zero.mp e)
    rw [he,map_sub,map_one,he,sub_sub_cancel]
  obtain ⟨m,rfl⟩ := hn
  have ih : ((s ^ 2) ^ m) u = u := by
    induction m with
    | zero => rw [pow_zero]; rfl
    | succ m hm =>
      rw [pow_succ]
      change ((s ^ 2) ^ m) ((s ^ 2) u) = u
      rw [fix,hm]
  rw [pow_succ',pow_mul]
  change s (((s ^ 2) ^ m) u) = _
  rw [ih]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem inert_lift (A : Above ((ratFuncInftyPlace (ZMod 2)))) (a i : (weilSubgroup (projection (ZMod 2) (RatFunc (ZMod 2)) 2))) (ha : Lifts ((ratFuncInftyPlace (ZMod 2))) A 2 a)
    (hi : i.val ∈ inertia A.val) : Lifts ((ratFuncInftyPlace (ZMod 2))) A 2 (i * a) := by
  obtain ⟨s,hs,es⟩ := ha
  obtain ⟨r,hr,er⟩ := hi
  refine ⟨r * s, fun z => ?_, ?_⟩
  · have eq : r • z = z := DFunLike.congr_fun (MonoidHom.mem_ker.mp hr) z
    rw [mul_inv_rev,mul_smul,inv_smul_eq_iff.mpr eq.symm,hs]
  · change i.val * a.val = r.val * s.val
    rw [es,← er]
    rfl

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- Simultaneously keep the second lift's action on both roots and make
the difference infinitely divisible by all odd integers in inertia. -/
theorem refine_pair (A : Above ((ratFuncInftyPlace (ZMod 2)))) :
    ∃ (x y : (SeparableClosure (RatFunc (ZMod 2)))) (a b : (weilSubgroup (projection (ZMod 2) (RatFunc (ZMod 2)) 2))), x ^ 2 - x = t ∧ y ^ 2 - y = t + 1 ∧
      Lifts ((ratFuncInftyPlace (ZMod 2))) A 2 a ∧ Lifts ((ratFuncInftyPlace (ZMod 2))) A 2 b ∧ a.val x = x ∧ b.val y = y ∧ b.val x ≠ x ∧
      IsWild A.val (b * a⁻¹).val ∧
      ∀ (D : Type*) [Group D] [Fintype D], Odd (Fintype.card D) →
        ∀ q : (weilSubgroup (projection (ZMod 2) (RatFunc (ZMod 2)) 2)) →* D, q b = q a := by
  obtain ⟨x,y,a,b,hx,hy,ha,_,hi,fa,fy,fb⟩ := pair A
  let j := (b * a⁻¹).val
  let S : Set (Absolute (RatFunc (ZMod 2))) := {g | g (a.val x) = b.val x ∧ g (a.val y) = b.val y}
  have closed : IsClosed S := by
    let : TopologicalSpace (SeparableClosure (RatFunc (ZMod 2))) := ⊥
    have : DiscreteTopology (SeparableClosure (RatFunc (ZMod 2))) := ⟨rfl⟩
    have : ContinuousSMul (Absolute (RatFunc (ZMod 2))) (SeparableClosure (RatFunc (ZMod 2))) :=
      continuousSMul_iff_stabilizer_isOpen.mpr (fun z => stabilizer_isOpen_of_isIntegral z)
    have cl (z w : (SeparableClosure (RatFunc (ZMod 2)))) : IsClosed {g : Absolute (RatFunc (ZMod 2)) | g z = w} :=
      (isClosed_singleton (x := w)).preimage
        (show Continuous (fun g : Absolute (RatFunc (ZMod 2)) => g • z) from continuous_id.smul continuous_const)
    exact (cl _ _).inter (cl _ _)
  have act (z : (SeparableClosure (RatFunc (ZMod 2)))) : j (a.val z) = b.val z := by
    change b.val (a.val.symm (a.val z)) = _
    rw [a.val.symm_apply_apply]
  have odd (n : ℕ) (hn : Odd n) : j ^ n ∈ S := by
    constructor
    · refine (odd_action j _ ?_ n hn).trans (act x)
      rw [← map_pow,← map_sub,hx,t,a.val.commutes,j.commutes]
    · refine (odd_action j _ ?_ n hn).trans (act y)
      rw [← map_pow,← map_sub,hy,map_add,map_one,t,a.val.commutes,map_add,map_one,j.commutes]
  obtain ⟨g,hg,⟨h1,h2⟩,hr⟩ := odd_roots A.val S closed j hi odd
  have mem (w : Absolute (RatFunc (ZMod 2))) (hw : w ∈ inertia A.val) :
      w ∈ weilSubgroup (projection (ZMod 2) (RatFunc (ZMod 2)) 2) :=
    ⟨0, by rw [MonoidHom.mem_ker.mp (inertia_geometric ((ratFuncInftyPlace (ZMod 2))) 2 A hw)]; simp⟩
  let i : (weilSubgroup (projection (ZMod 2) (RatFunc (ZMod 2)) 2)) := ⟨g,mem g hg⟩
  refine ⟨x,y,a,i*a,hx,hy,ha,inert_lift A a i ha hg,fa,h2.trans fy,fun e => fb (h1.symm.trans e),?_,?_⟩
  · rw [mul_inv_cancel_right]
    exact wild_of_odd_roots A.val g hg hr
  intro D _ _ hD q
  obtain ⟨r,hr',er⟩ := hr _ hD
  have eq : (⟨r,mem r hr'⟩ : (weilSubgroup (projection (ZMod 2) (RatFunc (ZMod 2)) 2))) ^ Fintype.card D = i := Subtype.ext er
  rw [map_mul,← eq,map_pow,pow_card_eq_one,one_mul]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- The very same two geometric lifts are indistinguishable in every
odd-order finite quotient, yet separated by a quadratic character. -/
theorem wild_inertia (A : Above ((ratFuncInftyPlace (ZMod 2)))) :
    ∃ (x : (SeparableClosure (RatFunc (ZMod 2)))) (hx : x ^ 2 - x = t) (y : (SeparableClosure (RatFunc (ZMod 2)))) (a b : (weilSubgroup (projection (ZMod 2) (RatFunc (ZMod 2)) 2))),
      y ^ 2 - y = t + 1 ∧ a.val x = x ∧ b.val y = y ∧
      Lifts ((ratFuncInftyPlace (ZMod 2))) A 2 a ∧ Lifts ((ratFuncInftyPlace (ZMod 2))) A 2 b ∧ IsWild A.val (b * a⁻¹).val ∧
      (∀ g, asChar x hx g ^ 2 = 1) ∧ asChar x hx (b * a⁻¹) ≠ 1 ∧
      scalar (asChar x hx a) ≠ scalar (asChar x hx b) ∧
      ∀ (D : Type*) [Group D] [Fintype D], Odd (Fintype.card D) →
        ∀ q : (weilSubgroup (projection (ZMod 2) (RatFunc (ZMod 2)) 2)) →* D, q b = q a := by
  obtain ⟨x,y,a,b,hx,hy,ha,hb,fa,fy,fb,hi,odd⟩ := refine_pair A
  have ne : asChar x hx a ≠ asChar x hx b := by
    intro h
    have d := congrArg Units.val h
    change (if a.val x = x then (1 : ℂˣ) else -1).val =
      (if b.val x = x then (1 : ℂˣ) else -1).val at d
    norm_num [fa,fb] at d

  refine ⟨x,hx,y,a,b,hy,fa,fy,ha,hb,hi,fun g => ?_,?_,fun h => ne (separates h),odd⟩
  · change (if g.val x = x then (1 : ℂˣ) else -1) ^ 2 = 1
    split <;> simp
  intro he
  rw [map_mul,map_inv,mul_inv_eq_one] at he
  exact ne he.symm

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem no_odd (A : Above ((ratFuncInftyPlace (ZMod 2)))) :
    ∃ (x : (SeparableClosure (RatFunc (ZMod 2)))) (hx : x ^ 2 - x = t) (i : (weilSubgroup (projection (ZMod 2) (RatFunc (ZMod 2)) 2))), IsWild A.val i.val ∧ asChar x hx i ≠ 1 ∧
      ∀ (D : Type*) [Group D] [Fintype D], Odd (Fintype.card D) → ∀ q : (weilSubgroup (projection (ZMod 2) (RatFunc (ZMod 2)) 2)) →* D, q i = 1 := by
  obtain ⟨x,hx,_,a,b,_,_,_,_,_,hi,_,ne,_,odd⟩ := wild_inertia A
  refine ⟨x,hx,b * a⁻¹,hi,ne,fun D _ _ h q => ?_⟩
  rw [map_mul,map_inv,odd D h q,mul_inv_cancel]

end ArtinSchreier
end LFInfra.LocalGlobalWild
end
