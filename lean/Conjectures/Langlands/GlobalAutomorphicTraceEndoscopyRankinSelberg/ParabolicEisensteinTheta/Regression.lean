
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.Global
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.Normalized
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.Cosets
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.ThetaPairing
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Data.ZMod.Basic



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open scoped NNReal
namespace Regression
variable {n k : ℕ}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def Test (d : Fin k → ℕ) (s : ∑ i, d i = n) : Prop :=
  let b := composition d s
  (∀ i, size b i = d i) ∧ Function.Surjective b ∧
    ∀ R : Type, ∀ [CommRing R] [Nontrivial R],
      std b R ≠ ⊤ ∧ special b R ≠ ⊤ ∧ Function.Surjective (read b (F := R))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem compositions (d : Fin k → ℕ) (s : ∑ i, d i = n)
    (p : ∀ i, 0 < d i) (h : 2 ≤ k) : Test d s :=
  ⟨sizes d s,onto d s p,fun R _ _ =>
    ⟨(proper_GL_SL d s R p h).1,(proper_GL_SL d s R p h).2,gl_onto _⟩⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem two_one : Test (n := 3) ![2,1] (by decide) :=
  compositions _ _ (by decide) (by decide)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem two_two : Test (n := 4) ![2,2] (by decide) :=
  compositions _ _ (by decide) (by decide)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem three_one : Test (n := 4) ![3,1] (by decide) :=
  compositions _ _ (by decide) (by decide)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem two_one_one : Test (n := 4) ![2,1,1] (by decide) :=
  compositions _ _ (by decide) (by decide)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem projection (b : Shape n k) {R : Type*} [CommRing R] (x : std b R) :
    std b R = parabolic b R ∧ cut b x = leviProjection b x := ⟨rfl,rfl⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem weights (d : Fin 3 → ℕ) (s : ∑ i, d i = n) {F : Type} [Field F]
    (v : F →*₀ ℝ≥0) (p : std (composition d s) F) :
    let a := fun i => v (detBlock (composition d s) i p).val
    productLaw (composition d s) v p =
      (a 0 ^ d 1 * a 1 ^ (-(d 0 : ℤ)) * (a 0 ^ d 2 * a 2 ^ (-(d 0 : ℤ)))) *
      (a 1 ^ d 2 * a 2 ^ (-(d 1 : ℤ))) := by
  simp [productLaw,Finset.prod_filter,Fin.prod_univ_succ,sizes]

open Lines
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Rank two over q = 2 with a single degree class, in genus zero. -/
def B₀ (m : ℤ) : ℂ := if 0 ≤ m then 4 * 4^m - 1 else 0

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem genus_zero : Mirror B₀ B₀ 4 4 1 (-2) 0 where
  nz := by norm_num
  low _ h := by simp [B₀,h.not_ge]
  other _ h := by simp [B₀,h.not_ge]
  reflect m := by
    have z : (4 : ℂ) ≠ 0 := by norm_num
    rcases le_or_gt 0 m with e|e
    · simp [B₀,e,show ¬ m ≤ -2 by omega]
    by_cases h : m = -1
    · subst m; norm_num [B₀]
    simp only [B₀,ite_eq_right e.not_ge,ite_eq_left (show 0 ≤ -2-m by omega),
      sub_add_cancel,zpow_sub₀ z]
    have := zpow_ne_zero m z
    norm_num
    field_simp
    ring

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- In genus one the middle shell is fixed by reflection. -/
def B₁ (m : ℤ) : ℂ := if 0 < m then 4^m - 1 else if m = 0 then 3 else 0

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem genus_one : Mirror B₁ B₁ 4 1 1 0 0 where
  nz := by norm_num
  low _ h := by simp [B₁,h.not_gt,h.ne]
  other _ h := by simp [B₁,h.not_gt,h.ne]
  reflect m := by
    rcases lt_trichotomy m 0 with e|rfl|e
    · simp only [B₁,ite_eq_right e.not_gt,ite_eq_right e.ne,zero_sub,
        ite_eq_left (neg_pos.mpr e),sub_add_cancel,zpow_neg,one_mul]
      rw [mul_inv_cancel₀ (zpow_ne_zero m (by norm_num : (4 : ℂ) ≠ 0)),sub_self]
    · norm_num [B₁]
    simp [B₁,e,e.ne',e.not_gt]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem equations {u : ℂ} (hu : u ≠ 0) :
    num 4 B₀ u = num 4 B₀ (u⁻¹/4) ∧
    num 4 B₁ u = 4 * u^2 * num 4 B₁ (u⁻¹/4) := by
  constructor
  · simpa using genus_zero.reciprocity genus_zero hu
  simpa using genus_one.reciprocity genus_one hu

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def exampleSeries (u : ℂ) := num 4 B₀ u * (1-2*u)/(1-4*u)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem genus_zero_barrier :
    meromorphicOrderAt exampleSeries (4 : ℂ)⁻¹ = ((-1 : ℤ) : WithTop ℤ) ∧
    AnalyticAt ℂ exampleSeries (2 : ℂ)⁻¹ ∧ exampleSeries (2 : ℂ)⁻¹ = 0 := by
  have e : exampleSeries = fun u => 3 * (1-2*u)/(1-4*u) := by
    funext u
    rw [exampleSeries,genus_zero.finite]
    norm_num [diff,B₀]
  rw [e]
  refine ⟨?_,?_,by norm_num⟩
  · have hn4 : AnalyticAt ℂ (fun u : ℂ => 3 * (1 - 2 * u)) (4 : ℂ)⁻¹ :=
      analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    have hd4 : AnalyticAt ℂ (fun u : ℂ => 1 - 4 * u) (4 : ℂ)⁻¹ :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    apply (meromorphicOrderAt_eq_int_iff (hn4.meromorphicAt.div hd4.meromorphicAt)).mpr
    refine ⟨fun u => 3 * (1-2*u) / (-4), hn4.div analyticAt_const (by norm_num), by norm_num, ?_⟩
    filter_upwards with u
    dsimp only [Pi.div_apply]
    rw [zpow_neg_one,smul_eq_mul,mul_comm ((u - (4 : ℂ)⁻¹)⁻¹),← div_eq_mul_inv,← div_mul_eq_div_div]
    congr 1
    ring
  have hn2 : AnalyticAt ℂ (fun u : ℂ => 3 * (1 - 2 * u)) (2 : ℂ)⁻¹ :=
    analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
  have hd2 : AnalyticAt ℂ (fun u : ℂ => 1 - 4 * u) (2 : ℂ)⁻¹ :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  exact hn2.div hd2 (by norm_num)

namespace FiniteTheta
open Theta MeasureTheory
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev C := Multiplicative (ZMod 2)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
local instance : MeasurableSpace C := ⊤
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
local instance : MeasurableSingletonClass C := ⟨fun _ => trivial⟩
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
local instance : MeasurableMul C := ⟨fun _ => measurable_of_countable _,fun _ => measurable_of_countable _⟩
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev W := C → ℂ
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def t : C := Multiplicative.ofAdd 1
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def sign (x : C) : ℂ := if x = 1 then 1 else -1
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def w (x : C) : ℂ := if x = 1 then 1 else 0
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def j : C × C →* C := (MonoidHom.fst C C) * (MonoidHom.snd C C)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def ρ : Representation ℂ C W where
  toFun a := { toFun := fun v x => v (x*a)
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun v => funext fun x => congrArg v (mul_one x)
  map_mul' a b := LinearMap.ext fun v => funext fun x => congrArg v (mul_assoc x a b).symm

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def d : Kernel j ρ (Measure.count : Measure C) where
  ev := LinearMap.proj
  shift := MeasurableEquiv.mulRight
  comp a b x := (mul_assoc x a b).symm
  inverse a := MeasurableEquiv.ext (funext fun x => congrArg (x * ·) (inv_inv a))
  pres a := measurePreserving_mul_right _ a
  cov a x v := congrArg (fun y => v (x*y)) (mul_one a)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def T : CosetSum (⊥ : Subgroup C) := ⟨Finsupp.single (t : C ⧸ (⊥ : Subgroup C)) 1⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem at_t {V : Type} [AddCommMonoid V] [Module ℂ V] (f : C → V) : T.sum f = f t := by
  let a := (t : C ⧸ (⊥ : Subgroup C))
  have e : t⁻¹ * a.out = 1 := QuotientGroup.eq.mp (Quotient.out_eq a).symm
  rw [T,CosetSum.sum,Finsupp.sum_single_index (by simp),one_smul,show a.out = t from
    (inv_mul_eq_one.mp e).symm]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem matching : Match d sign (MonoidHom.id C) ⊥ w id T (-1) := by
  have inv : t⁻¹ = t := by decide
  refine ⟨?_,?_,T,?_,?_⟩
  · intro k hk
    rw [show k = 1 from hk,map_one,show j (1,1) = 1 from map_one j,map_one]
    rfl
  · intro k hk x
    change sign (x*k) = sign x
    rw [show k = 1 from hk,mul_one]
  · intro l _
    rw [at_t,at_t,MonoidHom.id_apply,id,inv,show j (1,t) = j (t,1) from
      (one_mul t).trans (mul_one t).symm]
  intro x
  rw [at_t]
  change sign (x*t) = -1 * sign x
  have cases : ∀ a : C, a = 1 ∨ a = t := by decide
  rcases cases x with rfl|rfl <;> norm_num [sign,show t*t = 1 by decide,show t ≠ 1 by decide]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem transfer_check : lift d sign w 1 = 1 ∧ lift d sign w t = -1 := by
  have c : Converges d sign := ⟨fun _ _ => Integrable.of_finite,fun _ _ _ => Integrable.of_finite⟩
  have e := transfer d sign c matching 1
  have base : lift d sign w 1 = 1 := by
    rw [lift,integral_count,Fintype.sum_eq_single 1]
    · change sign 1 * w (1 * (1*1)) = 1
      simp [sign,w]
    intro x hx
    change sign x * w (x * (1*1)) = 0
    simp [w,hx]
  rw [at_t,id,one_mul,base,mul_one] at e
  exact ⟨base,e⟩
end FiniteTheta
end Regression

end LFInfra.ParabolicEisensteinTheta
end
