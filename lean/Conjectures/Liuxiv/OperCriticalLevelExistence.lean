import Conjectures.Liuxiv.VaryingEigensheafUniqueness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Liuxiv.OperCriticalLevelExistence

universe u v u₁ u₂

theorem prop15_6_step2_affine_span_dichotomy {k : Type u} {E : Type v} [Field k] [AddCommGroup E] [Module k E] (S : Set E) : (∃ (t : Finset E) (a : E → k), (∀ x ∈ t, x ∈ S) ∧ (∑ x ∈ t, a x = 1) ∧ (∑ x ∈ t, a x • x = 0)) ∨ (∃ φ : E →ₗ[k] k, ∀ x ∈ S, φ x = 1) := by
  classical
  let v : E → E × k := fun x => (x, 1)
  let W := Submodule.span k (v '' S)
  by_cases h : (0, (1 : k)) ∈ W
  · left
    obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun k).mp h
    let a : E → k := fun x => if hx : x ∈ t then c ⟨x, hx⟩ else 0
    refine ⟨t, a, fun x hx => ht hx, ?_, ?_⟩
    · have he := congrArg (LinearMap.snd k E k) hc
      rw [← Finset.sum_attach]
      rw [Finset.attach_eq_univ]
      simpa [map_sum, v, a] using he
    · have he := congrArg (LinearMap.fst k E k) hc
      rw [← Finset.sum_attach]
      rw [Finset.attach_eq_univ]
      simpa [map_sum, v, a] using he
  · right
    let b := Module.Basis.ofVectorSpace k ((E × k) ⧸ W)
    have hex : ∃ j, b.coord j (W.mkQ (0, 1)) ≠ 0 := by
      by_contra! hn
      apply h
      apply (Submodule.Quotient.mk_eq_zero W).mp
      apply b.repr.injective
      rw [map_zero]
      exact Finsupp.ext hn
    obtain ⟨j, hj⟩ := hex
    let L := (b.coord j).comp W.mkQ
    have hn : L (0, 1) ≠ 0 := hj
    refine ⟨(- (L (0, 1))⁻¹) • (L.comp (LinearMap.inl k E k)), ?_⟩
    intro x hx
    have hz : W.mkQ (v x) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨x, hx, rfl⟩)
    have he : L (x, 0) + L (0, 1) = 0 := by
      rw [← map_add, show ((x, 0) : E × k) + (0, 1) = v x by simp [v]]
      exact (congrArg (b.coord j) hz).trans (map_zero _)
    change -(L (0, 1))⁻¹ * L (x, 0) = 1
    rw [eq_neg_of_add_eq_zero_left he, neg_mul_neg, inv_mul_cancel₀ hn]

theorem prop15_6_step2_no_constant_functional_gives_eq15_16 {k : Type u} {G : Type u₁} {V : Type v} [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : G →* Module.End k V) (hno_const : ¬ ∃ φ : (Module.End k V) →ₗ[k] k, ∀ g : G, φ (ρ g) = 1) : ∃ (m : ℕ) (τ : Fin m → G) (a : Fin m → k), (∑ j : Fin m, a j = 1) ∧ (∑ j : Fin m, a j • ρ (τ j) = 0) := by
  classical
  rcases prop15_6_step2_affine_span_dichotomy (k := k) (Set.range ρ) with
    ⟨t, a, ht, ha, hz⟩ | ⟨φ, hφ⟩
  · let e := t.equivFin.symm
    have h : ∀ x : t, ∃ g, ρ g = x.val := fun x => ht _ x.property
    choose τ hτ using h
    refine ⟨t.card, fun j => τ (e j), fun j => a (e j), ?_, ?_⟩
    · exact (e.sum_comp (fun x : t => a x)).trans ((t.sum_attach a).trans ha)
    · simp_rw [hτ]
      exact (e.sum_comp (fun x : t => a x • x.val)).trans
        ((t.sum_attach (fun x => a x • x)).trans hz)
  · exact (hno_const ⟨φ, fun g => hφ _ ⟨g, rfl⟩⟩).elim

def orderedProd {A : Type u} [Monoid A] : ∀ {n : ℕ}, (Fin n → A) → A
  | 0, _ => 1
  | _ + 1, b => b 0 * orderedProd (fun j => b j.succ)

private theorem orderedProd_commute {A : Type u} [Monoid A] {n : ℕ}
    (a : A) (b : Fin n → A) (h : ∀ j, Commute a (b j)) : Commute a (orderedProd b) := by
  induction n with
  | zero => exact Commute.one_right a
  | succ n ih => exact (h 0).mul_right (ih (fun j => b j.succ) (fun j => h j.succ))

private theorem commuting_sum_bound {A : Type u} [Ring A] (x y : A)
    (hc : Commute x y) (r s : ℕ) (hx : x ^ (r + 1) = 0) (hy : y ^ (s + 1) = 0) :
    (x + y) ^ (r + s + 1) = 0 := by
  have H (m i j : ℕ) (h : r + s < m + i + j) :
      (x + y) ^ m * x ^ i * y ^ j = 0 := by
    induction m generalizing i j with
    | zero =>
      rcases le_or_gt (r+1) i with hi | hi
      · rw [pow_eq_zero_of_le hi hx, mul_zero, zero_mul]
      · rw [pow_eq_zero_of_le (show s + 1 ≤ j by omega) hy, mul_zero]
    | succ m ih =>
      rw [pow_succ, mul_add, add_mul, add_mul, mul_assoc _ x, ← pow_succ',
        ih (i+1) j (by omega), zero_add, mul_assoc _ y,
        (hc.symm.pow_right i).eq, ← mul_assoc, mul_assoc _ y, ← pow_succ']
      exact ih i (j+1) (by omega)
  simpa using H (r+s+1) 0 0 (by omega)

theorem prop15_6_step3_commuting_prod_unipotent {A : Type u} [Ring A] {n k : ℕ}
    (hk : 1 ≤ k) (b : Fin n → A) (hcomm : ∀ i j : Fin n, Commute (b i) (b j))
    (hunip : ∀ i : Fin n, (b i - 1) ^ k = 0) :
    (orderedProd b - 1) ^ (n * (k - 1) + 1) = 0 := by
  induction n with
  | zero => simp [orderedProd]
  | succ n ih =>
    let t : Fin n → A := fun j => b j.succ
    let c := orderedProd t
    have hc : Commute (b 0) c := orderedProd_commute _ t (fun j => hcomm 0 j.succ)
    have ht : (c - 1) ^ (n * (k - 1) + 1) = 0 :=
      ih t (fun i j => hcomm i.succ j.succ) (fun i => hunip i.succ)
    have h₁ : Commute (b 0 - 1) c := hc.sub_left (Commute.one_left _)
    have h₂ : Commute (c - 1) ((b 0 - 1) * c) :=
      (h₁.symm.mul_right (Commute.refl c)).sub_left (Commute.one_left _)
    have h₃ : ((b 0 - 1) * c) ^ (k - 1 + 1) = 0 := by
      rw [Nat.sub_add_cancel hk, h₁.mul_pow, hunip, zero_mul]
    change (b 0 * c - 1) ^ ((n+1) * (k-1) + 1) = 0
    rw [Nat.succ_mul, show b 0 * c - 1 = (c - 1) + (b 0 - 1) * c by
      rw [sub_mul, one_mul, add_comm (c - 1), ← add_sub_assoc, sub_add_cancel]]
    exact commuting_sum_bound _ _ h₂ _ _ ht h₃


theorem prop15_6_step3_retract_unipotent {A : Type u} [Ring A] (p i B : A) (hpi : p * i = 1) (hcomm : Commute B (i * p)) : (∀ m : ℕ, (p * B * i - 1) ^ m = p * (B - 1) ^ m * i) ∧ (∀ M : ℕ, (B - 1) ^ M = 0 → (p * B * i - 1) ^ M = 0) := by
  have e : p * B * i - 1 = p * (B - 1) * i := by
    rw [mul_sub, mul_one, sub_mul, hpi]
  have c : (i * p) * (B - 1) = (B - 1) * (i * p) := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hcomm.eq]
  have h (m : ℕ) : (p * B * i - 1) ^ m = p * (B - 1) ^ m * i := by
    induction m with
    | zero => simp [hpi]
    | succ m ih =>
      rw [pow_succ, ih, e, pow_succ]
      calc
        _ = p * (B - 1) ^ m * ((i * p) * (B - 1)) * i := by simp only [mul_assoc]
        _ = _ := by rw [c]; simp only [mul_assoc, hpi, mul_one]
  exact ⟨h, fun M hM => by rw [h, hM, mul_zero, zero_mul]⟩

theorem prop15_6_step3_unipotent_isUnit {A : Type u} [Ring A] (d : A) {M : ℕ} (hM : (d - 1) ^ M = 0) : let inv := ∑ j ∈ Finset.range M, (-(d - 1)) ^ j; d * inv = 1 ∧ inv * d = 1 ∧ IsUnit d := by
  let x := -(d - 1)
  have hs (m : ℕ) : x ^ m = (d - 1) ^ m ∨ x ^ m = -((d - 1) ^ m) := by
    induction m with
    | zero => exact Or.inl (by rw [pow_zero, pow_zero])
    | succ m ih =>
      rw [pow_succ, pow_succ (d - 1)]
      rcases ih with h | h
      · right
        rw [h]
        exact mul_neg _ _
      · left
        rw [h]
        exact neg_mul_neg _ _
  have hx : x ^ M = 0 := by simpa only [hM, neg_zero, or_self] using hs M
  have hd : d = 1 - x := by simp [x]
  have h (m : ℕ) :
      d * (∑ j ∈ Finset.range m, x ^ j) = 1 - x ^ m ∧
      (∑ j ∈ Finset.range m, x ^ j) * d = 1 - x ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, add_mul, ih.1, ih.2, hd,
        sub_mul, mul_sub, one_mul, mul_one, ← pow_succ' x, ← pow_succ x]
      simp only [sub_add_sub_cancel, and_self]
  have hl := (h M).1
  have hr := (h M).2
  rw [hx, sub_zero] at hl hr
  exact ⟨hl, hr, ⟨⟨d, _, hl, hr⟩, rfl⟩⟩

theorem prop15_6_step3_unipotent_subquotient {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V] (d : Module.End R V) {M : ℕ} (hunip : (d - 1) ^ M = 0) : (∀ (W : Submodule R V) (hW : ∀ x ∈ W, d x ∈ W), (LinearMap.restrict d hW - 1) ^ M = 0) ∧ (∀ (W : Submodule R V) (hW : ∀ x ∈ W, d x ∈ W), (Submodule.mapQ W W d (fun x hx => hW x hx) - 1) ^ M = 0) ∧ (∀ (r : ℕ), let dSum : Module.End R (Fin r → V) := { toFun := fun f j => d (f j), map_add' := fun f g => funext fun j => map_add d (f j) (g j), map_smul' := fun c f => funext fun j => map_smul d c (f j) }; (dSum - 1) ^ M = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro W hW
    let D := LinearMap.restrict d hW - 1
    have e (m : ℕ) (x : W) : ((D ^ m) x : V) = ((d - 1) ^ m) (x : V) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ' (d - 1), mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
        rfl
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [show ((LinearMap.restrict d hW - 1) ^ M) x = (D ^ M) x from rfl, e, hunip]
    rfl
  · intro W hW
    let D := Submodule.mapQ W W d (fun x hx => hW x hx) - 1
    have e (m : ℕ) (x : V) : (D ^ m) (W.mkQ x) = W.mkQ (((d - 1) ^ m) x) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ' (d - 1), mul_apply_eq_comp, mul_apply_eq_comp, ih]
        simp only [D, LinearMap.sub_apply, one_apply_eq_self, map_sub]
        rfl
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on W x ?_
    intro v
    change (D ^ M) (W.mkQ v) = 0
    rw [e, hunip, LinearMap.zero_apply, map_zero]
  · intro r dSum
    have e (m : ℕ) (f : Fin r → V) (j : Fin r) :
        ((dSum - 1) ^ m) f j = ((d - 1) ^ m) (f j) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ' (d - 1), mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
        rfl
    apply LinearMap.ext
    intro f
    funext j
    rw [e, hunip]
    rfl

def orderedProdSkip {A : Type u} [Monoid A] {n : ℕ} (b : Fin n → A) (i : Fin n) : A := orderedProd (fun j => if j = i then 1 else b j)

private theorem orderedProd_skip_mul {A : Type u} [Monoid A] {n : ℕ}
    (b : Fin n → A) (i : Fin n) (hc : ∀ j l, Commute (b j) (b l)) :
    orderedProd b = orderedProdSkip b i * b i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [orderedProdSkip, orderedProd, ite_true, Fin.succ_ne_zero,
        ite_false, one_mul]
      exact (orderedProd_commute (b 0) (fun l : Fin n => b l.succ)
        (fun l => hc 0 l.succ)).eq
    · simp only [orderedProdSkip, orderedProd, (Fin.succ_ne_zero j).symm, ite_false,
        Fin.succ_inj, mul_assoc]
      exact congrArg (b 0 * ·) (ih (fun l => b l.succ) j
        (fun l m => hc l.succ m.succ))

def adjugateOp {A : Type u} [Ring A] {n : ℕ} (p iOp : A) (b s : Fin n → A) : A := ∑ j : Fin n, p * orderedProdSkip b j * s j * iOp

theorem prop15_6_step4_adjugate_factorization {A : Type u} [Ring A] {n : ℕ} (p iOp alt bLast bF : A) (b s : Fin n → A) (hpi : p * iOp = 1) (halt_eq : alt = iOp * p) (hcoset : alt * (1 - ∑ j : Fin n, s j) = 0) (hcomm_b : ∀ j l : Fin n, Commute (b j) (b l)) (hcomm_alt : Commute (orderedProd b) alt) (hswap : ∀ j : Fin n, b j * s j = s j * bLast) (hnat : bLast * iOp = iOp * bF) : p * orderedProd b * iOp = adjugateOp p iOp b s * bF := by
  have hpa : p * alt = p := by rw [halt_eq, ← mul_assoc, hpi, one_mul]
  have hba : p * orderedProd b * alt = p * orderedProd b := by
    rw [mul_assoc, hcomm_alt.eq, ← mul_assoc, hpa]
  have hsum : alt = alt * ∑ j : Fin n, s j := by
    rwa [mul_sub, mul_one, sub_eq_zero] at hcoset
  calc
    p * orderedProd b * iOp = p * orderedProd b * alt * iOp := by rw [hba]
    _ = p * orderedProd b * (alt * ∑ j : Fin n, s j) * iOp := by rw [← hsum]
    _ = p * orderedProd b * (∑ j : Fin n, s j) * iOp := by rw [← mul_assoc, hba]
    _ = adjugateOp p iOp b s * bF := by
      rw [Finset.mul_sum, Finset.sum_mul, adjugateOp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [orderedProd_skip_mul b j hcomm_b, ← mul_assoc p, mul_assoc _ (b j),
        hswap, mul_assoc, mul_assoc (s j), hnat]
      simp only [mul_assoc]

theorem prop15_6_step4_c_comp_d_eq_zero {A : Type u} [Ring A] (cF dF dHF r bF : A) (h15_18 : bF * cF = 0) (h15_19 : dHF = r * bF) (hnat : cF * dF = dHF * cF) : cF * dF = 0 ∧ (IsUnit dF → cF = 0) := by
  have hz : cF * dF = 0 := by rw [hnat, h15_19, mul_assoc, h15_18, mul_zero]
  exact ⟨hz, fun hd => hd.mul_left_inj.mp (hz.trans (zero_mul dF).symm)⟩


theorem prop15_11_regular_nilpotent_and_perverse {Obj : Type u₁} (IsZero Tempered AntiTempered HasGenericRegNilpotentSS dInv : Obj → Prop) (horth : ∀ X : Obj, Tempered X → AntiTempered X → IsZero X) (hlem15_9 : ∀ X : Obj, dInv X → Tempered X) (hlem15_10_1 : ∀ X : Obj, ¬ HasGenericRegNilpotentSS X → AntiTempered X) (F : Obj) (hdF : dInv F) (pH : ℤ → Obj) (hprop15_6_1 : ∀ i : ℤ, dInv F → dInv (pH i)) (hlem15_10_2 : ∀ i : ℤ, i ≠ 0 → AntiTempered (pH i)) : (¬ IsZero F → HasGenericRegNilpotentSS F) ∧ (∀ i : ℤ, i ≠ 0 → IsZero (pH i)) := by
  constructor
  · intro h
    by_contra hn
    exact h (horth F (hlem15_9 F hdF) (hlem15_10_1 F hn))
  · intro i hi
    exact horth _ (hlem15_9 _ (hprop15_6_1 i hdF)) (hlem15_10_2 i hi)

structure Prop1512Data (k : Type u) (Obj : Type u₁) (EndRing : Obj → Type u₂) (muObj : Obj → Type v) [Field k] [∀ X : Obj, Ring (EndRing X)] [∀ X : Obj, AddCommGroup (muObj X)] [∀ X : Obj, Module k (muObj X)] where
  IsZero : Obj → Prop
  Tempered : Obj → Prop
  AntiTempered : Obj → Prop
  HasGenericRegNilpotentSS : Obj → Prop
  IsPerverse : Obj → Prop
  IsEigensheaf : Obj → Prop
  dEnd : ∀ X : Obj, EndRing X
  horth : ∀ X : Obj, Tempered X → AntiTempered X → IsZero X
  hlem15_9 : ∀ X : Obj, IsUnit (dEnd X) → Tempered X
  hlem15_10_1 : ∀ X : Obj, ¬ HasGenericRegNilpotentSS X → AntiTempered X
  Fi : ℕ → Obj
  prop15_6_3_unipotent : ∀ i : ℕ, ∃ M : ℕ, (dEnd (Fi i) - 1) ^ M = 0
  prop14_14_3_no_reg_nilp : ∀ i : ℕ, 0 < i → ¬ HasGenericRegNilpotentSS (Fi i)
  TorZero : ℕ → Prop
  dr_conservative : ∀ i : ℕ, IsZero (Fi i) → TorZero i
  prop15_4_perverse : (∀ i : ℕ, 0 < i → TorZero i) → IsPerverse (Fi 0)
  prop15_4_eigensheaf : (∀ i : ℕ, 0 < i → TorZero i) → IsEigensheaf (Fi 0)
  prop15_4_mu_dim1 : (∀ i : ℕ, 0 < i → TorZero i) → (muObj (Fi 0) ≃ₗ[k] k)

private theorem higherZero {k : Type u} {Obj : Type u₁} {EndRing : Obj → Type u₂} {muObj : Obj → Type v} [Field k] [∀ X : Obj, Ring (EndRing X)] [∀ X : Obj, AddCommGroup (muObj X)] [∀ X : Obj, Module k (muObj X)] (ctx : Prop1512Data k Obj EndRing muObj) :
    ∀ i : ℕ, 0 < i → ctx.IsZero (ctx.Fi i) := by
  intro i hi
  obtain ⟨M, hM⟩ := ctx.prop15_6_3_unipotent i
  have inv := (prop15_6_step3_unipotent_isUnit _ hM).2.2
  have hn := ctx.prop14_14_3_no_reg_nilp i hi
  have ha := ctx.hlem15_10_1 _ hn
  have reg := prop15_11_regular_nilpotent_and_perverse ctx.IsZero ctx.Tempered
    ctx.AntiTempered ctx.HasGenericRegNilpotentSS (fun X => IsUnit (ctx.dEnd X))
    ctx.horth ctx.hlem15_9 ctx.hlem15_10_1 (ctx.Fi i) inv
    (fun _ => ctx.Fi i) (fun _ h => h) (fun _ _ => ha)
  exact Classical.byContradiction fun h => hn (reg.1 h)

noncomputable def prop15_12_mu_dim1_equiv {k : Type u} {Obj : Type u₁} {EndRing : Obj → Type u₂} {muObj : Obj → Type v} [Field k] [∀ X : Obj, Ring (EndRing X)] [∀ X : Obj, AddCommGroup (muObj X)] [∀ X : Obj, Module k (muObj X)] (ctx : Prop1512Data k Obj EndRing muObj) : muObj (ctx.Fi 0) ≃ₗ[k] k :=
  ctx.prop15_4_mu_dim1 (fun i hi => ctx.dr_conservative i (higherZero ctx i hi))

theorem prop15_12_higher_tor_vanish_and_eigensheaf_exists {k : Type u} {Obj : Type u₁} {EndRing : Obj → Type u₂} {muObj : Obj → Type v} [Field k] [∀ X : Obj, Ring (EndRing X)] [∀ X : Obj, AddCommGroup (muObj X)] [∀ X : Obj, Module k (muObj X)] (ctx : Prop1512Data k Obj EndRing muObj) : (∀ i : ℕ, 0 < i → ctx.IsZero (ctx.Fi i)) ∧ (∀ i : ℕ, 0 < i → ctx.TorZero i) ∧ ctx.IsPerverse (ctx.Fi 0) ∧ ctx.IsEigensheaf (ctx.Fi 0) ∧ Nonempty (muObj (ctx.Fi 0) ≃ₗ[k] k) := by
  have ht : ∀ i : ℕ, 0 < i → ctx.TorZero i :=
    fun i hi => ctx.dr_conservative i (higherZero ctx i hi)
  exact ⟨higherZero ctx, ht, ctx.prop15_4_perverse ht, ctx.prop15_4_eigensheaf ht,
    ⟨prop15_12_mu_dim1_equiv ctx⟩⟩

theorem prop15_12_feeds_thm20_3_cor16_6 {k : Type u} {Obj : Type u₁} {Hom : Obj → Obj → Type u₂} {EndRing : Obj → Type u₂} {muObj : Obj → Type v} [Field k] [∀ A B : Obj, AddCommGroup (Hom A B)] [∀ A B : Obj, Module k (Hom A B)] [∀ X : Obj, Ring (EndRing X)] [∀ X : Obj, AddCommGroup (muObj X)] [∀ X : Obj, Module k (muObj X)] (D : Liuxiv.VaryingEigensheafUniqueness.ExactFaithfulMuData k Obj Hom muObj) (ctx : Prop1512Data k Obj EndRing muObj) : (∀ {F' : Obj} (ι : Hom F' (ctx.Fi 0)), D.IsMono ι → D.IsZeroObj F' ∨ ∃ ιInv : Hom (ctx.Fi 0) F', D.compHom ι ιInv = D.idHom (ctx.Fi 0) ∧ D.compHom ιInv ι = D.idHom F') ∧ (∀ φ : Hom (ctx.Fi 0) (ctx.Fi 0), ∃! c : k, φ = c • D.idHom (ctx.Fi 0)) ∧ (∀ {F' : Obj} (α β : Hom F' (ctx.Fi 0)) (αInv βInv : Hom (ctx.Fi 0) F'), D.compHom α αInv = D.idHom (ctx.Fi 0) → D.compHom αInv α = D.idHom F' → D.compHom β βInv = D.idHom (ctx.Fi 0) → D.compHom βInv β = D.idHom F' → ∃! c : kˣ, β = (c : k) • α) := by
  exact Liuxiv.VaryingEigensheafUniqueness.cor16_6_simple_and_scalar_end
    D (ctx.Fi 0) (prop15_12_mu_dim1_equiv ctx)

theorem prop15_12_step1_finite_length_tor_vanish {Mod : Type u₁} (len : Mod → ℕ) (TorZero : Mod → ℕ → Prop) (hbase : ∀ E : Mod, len E ≤ 1 → ∀ i : ℕ, 0 < i → TorZero E i) (hses : ∀ E : Mod, 1 < len E → ∃ E₁ E₂ : Mod, len E₁ < len E ∧ len E₂ < len E ∧ ∀ i : ℕ, 0 < i → TorZero E₁ i → TorZero E₂ i → TorZero E i) : ∀ E : Mod, ∀ i : ℕ, 0 < i → TorZero E i := by
  intro E
  induction E using WellFounded.induction (measure len).wf with
  | h E ih =>
    by_cases h : len E ≤ 1
    · exact hbase E h
    obtain ⟨A, B, ha, hb, step⟩ := hses E (lt_of_not_ge h)
    exact fun i hi => step i hi (ih A ha i hi) (ih B hb i hi)

theorem sample_prop15_6_concrete_checks : (let U : Matrix (Fin 2) (Fin 2) ℚ := !![1, 3; 0, 1]; (U - 1) ^ 2 = 0 ∧ U * (∑ j ∈ Finset.range 2, (-(U - 1)) ^ j) = 1 ∧ IsUnit U) ∧ (let b : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := ![!![1, 2; 0, 1], !![1, 5; 0, 1]]; (orderedProd b - 1) ^ (2 * (2 - 1) + 1) = 0) ∧ (let M : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 5, 4]; let adjM : Matrix (Fin 2) (Fin 2) ℚ := !![4, -1; -5, 2]; M.det = 3 ∧ adjM * M = M.det • (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  constructor
  · let U : Matrix (Fin 2) (Fin 2) ℚ := !![1, 3; 0, 1]
    have h : (U - 1) ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [U, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    have inv := prop15_6_step3_unipotent_isUnit U h
    exact ⟨h, inv.1, inv.2.2⟩
  constructor
  · dsimp only
    change (_ - 1 : Matrix (Fin 2) (Fin 2) ℚ) ^ 3 = 0
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [orderedProd, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · constructor
    · norm_num [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]


end Liuxiv.OperCriticalLevelExistence
