import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trace sections, excursions and removal of an auxiliary level

Jihao Liu, liuxiv:2612.0205v2, §25, Propositions 25.2–25.3 and Example 25.4.
The reflection generation theorem and the local representation-theoretic
inputs are separate hypotheses, not consequences of the trace identities.
-/

namespace Liuxiv.ShtukaExcursionKatoLevelRemoval

universe u v u₁ u₂ u₃

theorem prop25_2_step1_twisted_conj_eq25_3 {W : Type u₁} {L : Type u₂}
    [Group W] [Group L]
    (S_geo : Set W) (frobW : W) (hgen : Subgroup.closure
    (S_geo ∪ {frobW}) = ⊤)
    (δ δz : W →* L) (FrZ_z' z' : L)
    (heq25_1 : δ frobW * FrZ_z' = z' * δ frobW)
    (hgeo_eq : ∀ g ∈ S_geo, δz g = δ g)
    (hgeo_comm : ∀ g ∈ S_geo, Commute FrZ_z' (δ g))
    (hfrob_eq : δz frobW = (FrZ_z' * z'⁻¹) * δ frobW) :
    (FrZ_z' * δ frobW * FrZ_z'⁻¹ = (FrZ_z' * z'⁻¹) * δ frobW) ∧ (∀ w : W, δz w = FrZ_z' * δ w * FrZ_z'⁻¹) := by
  have hf : FrZ_z' * δ frobW * FrZ_z'⁻¹ = (FrZ_z' * z'⁻¹) * δ frobW := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc _ (δ frobW), heq25_1, ← mul_assoc,
      inv_mul_cancel_right]
  refine ⟨hf, ?_⟩
  let conj : L →* L := MonoidHom.mk' (fun x => FrZ_z' * x * FrZ_z'⁻¹) fun x y => by
    simp only [mul_assoc, inv_mul_cancel_left]
  have h : Set.EqOn δz (conj.comp δ) (S_geo ∪ {frobW}) := by
    rintro g (hg | hg)
    · exact (hgeo_eq g hg).trans (hgeo_comm g hg).mul_inv_cancel.symm
    · obtain rfl : g = frobW := hg
      exact hfrob_eq.trans hf.symm
  intro w
  exact MonoidHom.eqOn_closure h (show w ∈ Subgroup.closure (S_geo ∪ {frobW}) by
    rw [hgen]; exact Subgroup.mem_top _)

theorem prop25_2_step1_trace_section_eq25_2 {k : Type u} {W : Type v} {Z : Type u₁} {V : Type u₂}
    [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Group Z]
    (ρ : Z →* (W ≃ₗ[k] W))
    (FrZ : Z →* Z) (actV : Z →* Equiv.Perm V)
    (b : V → Module.End k W)
    (hequiv : ∀ (z' : Z) (v : V), (b (actV (FrZ z') v)).comp
    (ρ (FrZ z')).toLinearMap =
    (ρ z').toLinearMap.comp (b v))
    (z z' : Z) (v : V) :
    LinearMap.trace k W ((ρ (FrZ z' * z * z'⁻¹)).toLinearMap.comp (b v)) = LinearMap.trace k W ((ρ z).toLinearMap.comp (b (actV (FrZ z')⁻¹ v))) := by
  have h := hequiv z'⁻¹ v
  rw [map_inv] at h
  rw [map_mul, map_mul]
  let F := (ρ (FrZ z')).toLinearMap
  let T := (ρ z).toLinearMap
  let D := b (actV (FrZ z')⁻¹ v)
  have hD : (ρ z'⁻¹).toLinearMap * b v = D * (ρ (FrZ z')⁻¹).toLinearMap := h.symm
  have hc : (ρ (FrZ z')⁻¹).toLinearMap * F = 1 := by
    rw [map_inv]
    exact LinearMap.ext fun x => (ρ (FrZ z')).symm_apply_apply x
  change LinearMap.trace k W (F * T * (ρ z'⁻¹).toLinearMap * b v) = LinearMap.trace k W (T * D)
  rw [mul_assoc, hD, mul_assoc F, LinearMap.trace_mul_comm k F,
    mul_assoc T, mul_assoc D, hc, mul_one]

theorem prop25_2_step1_theta_J_preserves_eq25_2 {k : Type u} {Z : Type u₁} {V : Type u₂} [Group Z]
    (FrZ : Z →* Z) (actV : Z →* Equiv.Perm V) (φJ : V → V)
    (heq25_1 : ∀ (z' : Z) (v : V), φJ (actV (FrZ z') v) = actV z' (φJ v))
    (a : Z → V → k)
    (ha : ∀
    (z z' : Z) (v : V), a (FrZ z' * z * z'⁻¹) v = a z (actV (FrZ z')⁻¹ v)) :
    let thetaA : Z → V → k := fun z v => a z (actV z (φJ v)); ∀
    (z z' : Z) (v : V), thetaA (FrZ z' * z * z'⁻¹) v = thetaA z (actV (FrZ z')⁻¹ v) := by
  intro thetaA z z' v
  unfold thetaA
  rw [ha, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, map_inv,
    ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  have h := heq25_1 z'⁻¹ v
  rw [map_inv FrZ, map_inv actV] at h
  rw [h]

theorem prop25_2_step5_excursion_const_on_Z1 {k : Type u} {W : Type u₁} {L : Type u₂} {V : Type v}
    [Semiring k] [AddCommMonoid V] [Module k V]
    [Group W] [Group L]
    (rep : L →* Module.End k V)
    (δ δz : W →* L) (FrZ_z' : L)
    (hconj : ∀ w : W, δz w = FrZ_z' * δ w * FrZ_z'⁻¹)
    (x : V) (ξ : V →ₗ[k] k)
    (hx_inv : rep FrZ_z' x = x) (hξ_inv : ∀ v : V, ξ (rep FrZ_z' v) = ξ v) :
    ∀ w : W, ξ (rep (δz w) x) = ξ (rep (δ w) x) := by
  have hinv : rep FrZ_z'⁻¹ x = x := by
    calc
      _ = rep FrZ_z'⁻¹ (rep FrZ_z' x) := congrArg (rep FrZ_z'⁻¹) hx_inv.symm
      _ = x := by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  intro w
  rw [hconj, map_mul, map_mul, mul_apply_eq_comp, hinv, mul_apply_eq_comp, hξ_inv]

theorem prop25_2_step5_excursion_eigenvalue_eq25_8 {k : Type u} {Z : Type u₁} {C : Type u₂} [Ring k]
    (P : (Z → k) → C → k)
    (hP_smul : ∀ (c : k) (a : Z → k) (h : C), P (fun z => c * a z) h = c * P a h)
    (S : C → C) (ν : Z → k) (ν_δ : k) (Z₁ : Set Z) (a₀ : Z → k)
    (heq25_7 : ∀ (a : Z → k) (h : C), P a (S h) = P (fun z => ν z * a z) h)
    (hsupp : ∀ z : Z, z ∉ Z₁ → a₀ z = 0)
    (hconst : ∀ z : Z, z ∈ Z₁ → ν z = ν_δ) :
    ∀ h : C, P a₀ (S h) = ν_δ * P a₀ h := by
  intro h
  rw [heq25_7, ← hP_smul]
  congr 1
  funext z
  by_cases hz : z ∈ Z₁
  · rw [hconst z hz]
  · rw [hsupp z hz, mul_zero, mul_zero]

def IsTorsionFreeSubgroup {A : Type u} [Group A]
    (Λ : Subgroup A) : Prop :=
  ∀ x ∈ Λ, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1

def rootReflection {X : Type u}
    [AddCommGroup X]
    (β : X) (β_check : X →+ ℤ) : X →+ X where
  toFun x := x - β_check x • β
  map_zero' := by simp
  map_add' x y := by rw [map_add, add_smul, sub_add_sub_comm]

theorem rootReflection_involutive {X : Type u}
    [AddCommGroup X]
    (β : X) (β_check : X →+ ℤ) (hpair : β_check β = 2) :
    (rootReflection β β_check β = -β) ∧ (∀ lam : X, rootReflection β β_check (rootReflection β β_check lam) = lam) := by
  have h (x : X) : rootReflection β β_check x = x - β_check x • β := rfl
  constructor
  · rw [h, hpair, two_zsmul, ← sub_sub, sub_self, zero_sub]
  · intro x
    have hp : β_check (rootReflection β β_check x) = -β_check x := by
      rw [h, map_sub, map_zsmul, hpair, zsmul_eq_mul, Int.cast_id]
      ring
    rw [h (rootReflection _ _ _), hp, h, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem prop25_3_step3_reflection_in_stabilizer_iff {X : Type u₁} {A : Type u₂}
    [AddCommGroup X] [CommGroup A]
    (Λ : Subgroup A) (htf : IsTorsionFreeSubgroup Λ)
    (ev : Multiplicative X →* A)
    (himg : ∀ lam : X, ev (Multiplicative.ofAdd lam) ∈ Λ)
    (β : X) (β_check : X →+ ℤ) (hpair : β_check β = 2) :
    (∀ lam : X, ev (Multiplicative.ofAdd (rootReflection β β_check lam)) = ev (Multiplicative.ofAdd lam)) ↔ ev (Multiplicative.ofAdd β) = 1 := by
  constructor
  · intro h
    have hs := h β
    rw [(rootReflection_involutive β β_check hpair).1] at hs
    change ev (Multiplicative.ofAdd β)⁻¹ = ev (Multiplicative.ofAdd β) at hs
    rw [map_inv] at hs
    exact htf _ (himg β) 2 (by decide) (by rw [pow_two]; exact (congrArg (fun x => x * ev (Multiplicative.ofAdd β)) hs.symm).trans (inv_mul_cancel _))
  · intro h lam
    change ev (Multiplicative.ofAdd lam / (Multiplicative.ofAdd β) ^ (β_check lam)) = _
    rw [map_div, map_zpow, h, one_zpow, div_one]

theorem prop25_3_step3_free_abelian_coords {X : Type u₁} {A : Type u₂}
    [AddCommGroup X] [CommGroup A]
    (Λ : Subgroup A) (b : ℕ) (e : Λ ≃* Multiplicative (Fin b → ℤ))
    (ev : Multiplicative X →* A)
    (himg : ∀ lam : X, ev (Multiplicative.ofAdd lam) ∈ Λ) :
    ∃ y : Fin b → (X →+ ℤ), ∀ (w : X →+ X), (∀ lam : X, ev (Multiplicative.ofAdd (w lam)) = ev (Multiplicative.ofAdd lam)) ↔ (∀ i : Fin b, ∀ lam : X, y i (w lam) = y i lam) := by
  let F : Multiplicative X →* Λ := ev.codRestrict Λ (fun x => himg x.toAdd)
  let y : Fin b → (X →+ ℤ) := fun i =>
    { toFun := fun x => (e (F (Multiplicative.ofAdd x))).toAdd i
      map_zero' := by simp
      map_add' := fun x z => by simp }
  refine ⟨y, fun w => ⟨?_, ?_⟩⟩
  · intro h i x
    have he : F (Multiplicative.ofAdd (w x)) = F (Multiplicative.ofAdd x) := Subtype.ext (h x)
    exact congrArg (fun t => (e t).toAdd i) he
  · intro h x
    have he : F (Multiplicative.ofAdd (w x)) = F (Multiplicative.ofAdd x) :=
      e.injective (Multiplicative.toAdd.injective (funext fun i => h i x))
    exact congrArg Subtype.val he

theorem prop25_3_step3_weight_zero_ne_qv {A : Type u₁} {R : Type u₂} [Preorder R] [One R]
    (absVal : A → R) (β_t qv_el : A) (hwt0 : absVal β_t = 1) (hqv : (1 : R) < absVal qv_el) : β_t ≠ qv_el := by
  intro h
  exact hqv.ne (hwt0.symm.trans (congrArg absVal h))

def weylStabilizer {W : Type u₁} {X : Type u₁} {A : Type u₂}
    [Group W]
    [AddCommGroup X] [CommGroup A]
    (wAct : W →* AddMonoid.End X)
    (ev : Multiplicative X →* A) : Subgroup W where
  carrier := {w | ∀ lam : X, ev (Multiplicative.ofAdd (wAct w lam)) = ev (Multiplicative.ofAdd lam)}
  one_mem' := by intro x; rw [map_one]; rfl
  mul_mem' := by
    intro a b ha hb x
    rw [map_mul]
    exact (ha (wAct b x)).trans (hb x)
  inv_mem' := by
    intro w hw x
    have h := hw (wAct w⁻¹ x)
    change ev (Multiplicative.ofAdd ((wAct w * wAct w⁻¹) x)) = _ at h
    rw [← map_mul, mul_inv_cancel, map_one] at h
    exact h.symm

structure Prop253Data (W : Type u₁) (X : Type u₁) (A : Type u₂) (R : Type u₃) (Root : Type u₁) (Irrep : Type u₁)
    [Group W]
    [AddCommGroup X] [CommGroup A] [Preorder R] [One R] where
  Λ : Subgroup A
  Λ_torsionFree : IsTorsionFreeSubgroup Λ
  rank : ℕ
  Λ_free : ↥Λ ≃* Multiplicative (Fin rank → ℤ)
  ev : Multiplicative X →* A
  ev_mem_Λ : ∀ lam : X, ev (Multiplicative.ofAdd lam) ∈ Λ
  wAct : W →* AddMonoid.End X
  rootVec : Root → X
  coroot : Root → (X →+ ℤ)
  root_pair_two : ∀ r : Root, coroot r (rootVec r) = 2
  reflW : Root → W
  reflW_spec : ∀ (r : Root) (lam : X), wAct (reflW r) lam = rootReflection (rootVec r) (coroot r) lam
  humphreys_1_12_d : ∀ (y : Fin rank → (X →+ ℤ)), {w : W | ∀ (i : Fin rank) (lam : X), y i (wAct w lam) = y i lam} = (Subgroup.closure {w : W | (∃ r : Root, w = reflW r) ∧ ∀ (i : Fin rank) (lam : X), y i (wAct w lam) = y i lam} : Set W)
  absVal : A → R
  qv_el : A
  qv_gt_one : (1 : R) < absVal qv_el
  root_weight_zero : ∀ r : Root, absVal (ev (Multiplicative.ofAdd (rootVec r))) = 1
  Ichi_irreducible : Prop
  kato_criterion : (∀ r : Root, ev (Multiplicative.ofAdd (rootVec r)) ≠ qv_el) → weylStabilizer wAct ev = Subgroup.closure {w : W | ∃ r : Root, w = reflW r ∧ ev (Multiplicative.ofAdd (rootVec r)) = 1} → Ichi_irreducible
  HasKnFixed : Irrep → Prop
  HasKnvFixed : Irrep → Prop
  subquotient_of_Ichi : ∀ π : Irrep, HasKnvFixed π → Ichi_irreducible → HasKnFixed π
  VD_has_Knv : Prop
  VD_has_Kn : Prop
  VD_semisimple_decompose : VD_has_Knv → ∃ π : Irrep, HasKnvFixed π
  VD_lift_Kn : (∃ π : Irrep, HasKnFixed π) → VD_has_Kn

theorem prop25_3_level_removal_from_kato {W : Type u₁} {X : Type u₁} {A : Type u₂} {R : Type u₃} {Root : Type u₁} {Irrep : Type u₁}
    [Group W]
    [AddCommGroup X] [CommGroup A] [Preorder R] [One R]
    (ctx : Prop253Data W X A R Root Irrep) :
    (weylStabilizer ctx.wAct ctx.ev = Subgroup.closure {w : W | ∃ r : Root, w = ctx.reflW r ∧ ctx.ev (Multiplicative.ofAdd (ctx.rootVec r)) = 1}) ∧ ctx.Ichi_irreducible ∧ (∀ π : Irrep, ctx.HasKnvFixed π → ctx.HasKnFixed π) ∧ (ctx.VD_has_Knv → ctx.VD_has_Kn) := by
  obtain ⟨y, hy⟩ := prop25_3_step3_free_abelian_coords ctx.Λ ctx.rank ctx.Λ_free ctx.ev ctx.ev_mem_Λ
  have href (r : Root) :
      (∀ i lam, y i (ctx.wAct (ctx.reflW r) lam) = y i lam) ↔
      ctx.ev (Multiplicative.ofAdd (ctx.rootVec r)) = 1 := by
    refine (hy (ctx.wAct (ctx.reflW r))).symm.trans ?_
    have hr : (ctx.wAct (ctx.reflW r) : X →+ X) = rootReflection (ctx.rootVec r) (ctx.coroot r) :=
      AddMonoidHom.ext (ctx.reflW_spec r)
    rw [hr]
    exact prop25_3_step3_reflection_in_stabilizer_iff ctx.Λ ctx.Λ_torsionFree ctx.ev
      ctx.ev_mem_Λ _ _ (ctx.root_pair_two r)
  have hgen : {w : W | (∃ r : Root, w = ctx.reflW r) ∧
        ∀ i lam, y i (ctx.wAct w lam) = y i lam} =
      {w : W | ∃ r : Root, w = ctx.reflW r ∧ ctx.ev (Multiplicative.ofAdd (ctx.rootVec r)) = 1} := by
    ext w
    constructor
    · rintro ⟨⟨r, rfl⟩, h⟩
      exact ⟨r, rfl, (href r).mp h⟩
    · rintro ⟨r, rfl, h⟩
      exact ⟨⟨r, rfl⟩, (href r).mpr h⟩
  have hstab : weylStabilizer ctx.wAct ctx.ev = Subgroup.closure
      {w : W | ∃ r : Root, w = ctx.reflW r ∧ ctx.ev (Multiplicative.ofAdd (ctx.rootVec r)) = 1} := by
    apply SetLike.coe_injective
    rw [← hgen, ← ctx.humphreys_1_12_d y]
    exact Set.ext fun w => hy (ctx.wAct w)
  have hirr := ctx.kato_criterion (fun r => prop25_3_step3_weight_zero_ne_qv ctx.absVal _ _
    (ctx.root_weight_zero r) ctx.qv_gt_one) hstab
  have hfix := fun π h => ctx.subquotient_of_Ichi π h hirr
  refine ⟨hstab, hirr, hfix, ?_⟩
  intro hv
  obtain ⟨π, hπ⟩ := ctx.VD_semisimple_decompose hv
  exact ctx.VD_lift_Kn ⟨π, hfix π hπ⟩

theorem example25_4_SL2_counterexample :
    let β : ℤ := 1;
    let β_check : ℤ →+ ℤ := { toFun := fun n => 2 * n, map_zero' := by simp, map_add' := fun a b => by ring };
    let ev : Multiplicative ℤ →* ℚˣ := { toFun := fun x => (-1 : ℚˣ) ^ (Multiplicative.toAdd x), map_one' := by simp, map_mul' := fun x y => by change (-1 : ℚˣ) ^ (Multiplicative.toAdd x + Multiplicative.toAdd y) = _; exact zpow_add (-1 : ℚˣ) _ _ };
    (ev (Multiplicative.ofAdd β) ≠ 1 ∧ (ev (Multiplicative.ofAdd β)) ^ 2 = 1) ∧
    (∀ lam : ℤ, ev (Multiplicative.ofAdd (rootReflection β β_check lam)) = ev (Multiplicative.ofAdd lam)) ∧
    (let t : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1];
    let w : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0];
    let wInv : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0];
    w * wInv = 1 ∧ w * t * wInv = -t) ∧
    (∀ d1_I d2_I d1_K d2_K : ℕ, d1_I + d2_I = 2 → 1 ≤ d1_I → 1 ≤ d2_I → d1_K + d2_K = 1 → d1_K ≤ d1_I → d2_K ≤ d2_I → (d1_K = 1 ∧ d2_K = 0) ∨ (d1_K = 0 ∧ d2_K = 1)) := by
  intro β β_check ev
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((-1 : ℚˣ) ^ (1 : ℤ) ≠ 1 ∧ ((-1 : ℚˣ) ^ (1 : ℤ)) ^ 2 = 1)
    rw [zpow_one]
    refine ⟨?_, neg_one_sq⟩
    intro h
    have h' : (-1 : ℚ) = 1 := congrArg Units.val h
    norm_num at h'
  · intro lam
    change (-1 : ℚˣ) ^ (lam - (2 * lam) • (1 : ℤ)) = (-1 : ℚˣ) ^ lam
    rw [zsmul_eq_mul, Int.cast_id, mul_one, show lam - 2 * lam = -lam by ring,
      zpow_neg, ← inv_zpow, inv_neg_one]
  · intro t w wInv
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [t, w, wInv, Matrix.mul_fin_two, Matrix.one_apply]
  · omega

theorem sample_part5_sec25_concrete_checks :
    (let frob : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0];
    let frZ : Matrix (Fin 2) (Fin 2) ℚ := !![2, 0; 0, 3];
    let frZInv : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, 0; 0, 1 / 3];
    let z' : Matrix (Fin 2) (Fin 2) ℚ := !![3, 0; 0, 2];
    let z'Inv : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 3, 0; 0, 1 / 2];
    frZ * frZInv = 1 ∧ z' * z'Inv = 1 ∧ frob * frZ = z' * frob ∧ frZ * frob * frZInv = (frZ * z'Inv) * frob) ∧
    (let Λ : Subgroup ℚˣ := { carrier := {x : ℚˣ | ∃ k : ℤ, x = (Units.mk0 (2 : ℚ) (by norm_num)) ^ k}, one_mem' := ⟨0, by simp⟩, mul_mem' := by rintro a b ⟨k, rfl⟩ ⟨m, rfl⟩; exact ⟨k + m, (zpow_add _ k m).symm⟩, inv_mem' := by rintro a ⟨k, rfl⟩; exact ⟨-k, (zpow_neg _ k).symm⟩ }; IsTorsionFreeSubgroup Λ) ∧ ((1 : ℚ) ≠ (7 : ℚ)) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro frob frZ frZInv z' z'Inv
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [frob, frZ, frZInv, z', z'Inv, Matrix.mul_fin_two, Matrix.one_apply]
  · intro Λ x hx n hn he
    obtain ⟨k, rfl⟩ := hx
    let u := Units.mk0 (2 : ℚ) (by norm_num)
    have hv : ((u ^ k : ℚˣ) : ℚ) ^ n = 1 := by
      exact (map_pow (Units.coeHom ℚ) (u ^ k) n).symm.trans (congrArg Units.val he)
    apply Units.ext
    change ((u ^ k : ℚˣ) : ℚ) = 1
    apply (pow_left_inj₀ _ (by norm_num : (0 : ℚ) ≤ 1) hn.ne').mp
    · rw [hv, one_pow]
    · rw [Units.val_zpow_eq_zpow_val]
      exact zpow_nonneg (by norm_num [u]) _

end Liuxiv.ShtukaExcursionKatoLevelRemoval
