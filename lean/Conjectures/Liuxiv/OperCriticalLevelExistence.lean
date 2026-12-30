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

/-!
# Critical level operators and existence of an eigensheaf

Liu, 2612.0205v2, §15, pp. 222–232. We isolate the algebra of the
ordered operators and record the geometric inputs to the higher Tor
vanishing argument separately from its conclusions.
-/

namespace Liuxiv.OperCriticalLevelExistence

universe u v u₁ u₂

theorem prop15_6_step2_affine_span_dichotomy {k : Type u} {E : Type v} [Field k]
    [AddCommGroup E] [Module k E] (S : Set E) : (∃ (t : Finset E) (a : E → k),
    (∀ x ∈ t, x ∈ S) ∧ (∑ x ∈ t, a x = 1) ∧ (∑ x ∈ t, a x • x = 0)) ∨
    (∃ φ : E →ₗ[k] k, ∀ x ∈ S, φ x = 1) := by
  classical
  let W := Submodule.span k ((fun x : E => (x, (1 : k))) '' S)
  let z : E × k := (0, 1)
  by_cases h : z ∈ W
  · left
    obtain ⟨t, ht, c, he⟩ := (Submodule.mem_span_image_iff_exists_fun k).mp h
    let a : E → k := fun x => if hx : x ∈ t then c ⟨x, hx⟩ else 0
    have hsum : ∑ x ∈ t, a x • (x, (1 : k)) = z := by
      rw [← t.sum_attach, ← Finset.univ_eq_attach]
      simpa [a] using he
    refine ⟨t, a, fun _ hx => ht hx, ?_, ?_⟩
    · simpa [Prod.snd_sum, z] using congrArg Prod.snd hsum
    · simpa [Prod.fst_sum, z] using congrArg Prod.fst hsum
  · right
    let b := Module.Basis.ofVectorSpace k ((E × k) ⧸ W)
    have hn : ∃ j, b.coord j (W.mkQ z) ≠ 0 := by
      by_contra! he
      apply h
      apply (Submodule.Quotient.mk_eq_zero W).mp
      change W.mkQ z = 0
      apply b.repr.injective
      rw [map_zero]
      exact Finsupp.ext fun j => he j
    obtain ⟨j, hj⟩ := hn
    let L := (b.coord j).comp W.mkQ
    refine ⟨-(L z)⁻¹ • (L.comp (LinearMap.inl k E k)) , ?_⟩
    intro x hx
    have hm : (x, (1 : k)) ∈ W := Submodule.subset_span ⟨x, hx, rfl⟩
    have he : L (x, (1 : k)) = 0 := by
      change b.coord j (Submodule.Quotient.mk (x, (1 : k))) = _
      rw [(Submodule.Quotient.mk_eq_zero W).mpr hm, map_zero]
    change -(L z)⁻¹ * L (x, 0) = 1
    have hz : L (x, 0) = -L z := by
      rw [eq_neg_iff_add_eq_zero, ← map_add]
      simpa [z] using he
    rw [hz, neg_mul_neg, inv_mul_cancel₀ (show L z ≠ 0 from hj)]

theorem prop15_6_step2_no_constant_functional_gives_eq15_16 {k : Type u} {G : Type u₁}
    {V : Type v} [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : G →* Module.End k V)
    (hno_const : ¬ ∃ φ : (Module.End k V) →ₗ[k] k, ∀ g : G, φ (ρ g) = 1) : ∃ (m : ℕ)
    (τ : Fin m → G) (a : Fin m → k), (∑ j : Fin m, a j = 1) ∧
    (∑ j : Fin m, a j • ρ (τ j) = 0) := by
  classical
  obtain ⟨t, a, ht, hs, hz⟩ :=
    (prop15_6_step2_affine_span_dichotomy (k := k) (Set.range ρ)).resolve_right
      (fun ⟨φ, h⟩ => hno_const ⟨φ, fun g => h _ ⟨g, rfl⟩⟩)
  have hr (x : t) : ∃ g, ρ g = x.val := ht x.val x.property
  choose g hg using hr
  let e := t.equivFin.symm
  refine ⟨t.card, g ∘ e, fun j => a (e j), ?_, ?_⟩
  · rw [Equiv.sum_comp e (fun x : t => a x.val), Finset.univ_eq_attach, Finset.sum_attach]
    exact hs
  · simp only [Function.comp_apply, hg]
    rw [Equiv.sum_comp e (fun x : t => a x.val • x.val), Finset.univ_eq_attach,
      Finset.sum_attach t (fun x => a x • x)]
    exact hz


/-- Multiply in increasing index order, without a commutativity assumption. -/
def orderedProd {A : Type u} [Monoid A] : ∀ {n : ℕ}, (Fin n → A) → A
  | 0, _ => 1
  | n + 1, b => b 0 * orderedProd (n := n) (fun j => b j.succ)

private theorem commute_product {A : Type u} [Monoid A] {n : ℕ} (x : A)
    (b : Fin n → A) (h : ∀ j, Commute x (b j)) : Commute x (orderedProd b) := by
  induction n with
  | zero => exact Commute.one_right x
  | succ n ih =>
    exact (h 0).mul_right (ih (fun j => b j.succ) (fun j => h j.succ))

private theorem nil_sum {A : Type u} [Ring A] {x y : A} {m n N : ℕ}
    (hc : Commute x y) (hx : x ^ m = 0) (hy : y ^ n = 0)
    (h : m + n ≤ N + 1) : (x + y) ^ N = 0 := by
  rw [hc.add_pow]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : m ≤ j
  · rw [pow_eq_zero_of_le hj hx, zero_mul, zero_mul]
  · rw [pow_eq_zero_of_le (show n ≤ N - j by omega) hy, mul_zero, zero_mul]

theorem prop15_6_step3_commuting_prod_unipotent {A : Type u} [Ring A] {n k : ℕ} (hk : 1 ≤ k)
    (b : Fin n → A) (hcomm : ∀ i j : Fin n, Commute (b i) (b j))
    (hunip : ∀ i : Fin n, (b i - 1) ^ k = 0) : (orderedProd b - 1) ^ (n * (k - 1) + 1) = 0 := by
  induction n with
  | zero => simp [orderedProd]
  | succ n ih =>
    let t : Fin n → A := fun j => b j.succ
    have ht := ih t (fun i j => hcomm i.succ j.succ) (fun j => hunip j.succ)
    have hc := (commute_product (b 0) t (fun j => hcomm 0 j.succ)).sub_left
      (Commute.one_left _)
    have hx : ((b 0 - 1) * orderedProd t) ^ k = 0 := by
      rw [hc.mul_pow, hunip, zero_mul]
    have he : orderedProd b - 1 = (b 0 - 1) * orderedProd t + (orderedProd t - 1) := by
      change b 0 * orderedProd t - 1 = _
      rw [sub_mul, one_mul, ← add_sub_assoc, sub_add_cancel]
    rw [he]
    apply nil_sum ((hc.mul_left (Commute.refl _)).sub_right (Commute.one_right _)) hx ht
    rw [Nat.succ_mul]
    omega

theorem prop15_6_step3_retract_unipotent {A : Type u} [Ring A] (p i B : A) (hpi : p * i = 1)
    (hcomm : Commute B (i * p)) : (∀ m : ℕ, (p * B * i - 1) ^ m = p * (B - 1) ^ m * i) ∧
    (∀ M : ℕ, (B - 1) ^ M = 0 → (p * B * i - 1) ^ M = 0) := by
  have hc := hcomm.sub_left (Commute.one_left _)
  have he : p * B * i - 1 = p * (B - 1) * i := by
    rw [mul_sub, mul_one, sub_mul, hpi]
  have hp (m : ℕ) : (p * B * i - 1) ^ m = p * (B - 1) ^ m * i := by
    induction m with
    | zero => simp [hpi]
    | succ m ih =>
      rw [pow_succ, ih, he, pow_succ]
      have hfix : (i * p) * (B - 1) * i = (B - 1) * i := by
        rw [← hc.eq, mul_assoc, mul_assoc, hpi, mul_one]
      simp only [mul_assoc] at hfix ⊢
      rw [hfix]
  refine ⟨hp, fun M hM => ?_⟩
  rw [hp, hM, mul_zero, zero_mul]

private theorem geom_both {A : Type u} [Ring A] (x : A) (M : ℕ) :
    let s := ∑ j ∈ Finset.range M, x ^ j
    (1 - x) * s = 1 - x ^ M ∧ s * (1 - x) = 1 - x ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ, mul_add, add_mul, ih.1, ih.2, sub_mul, mul_sub,
      one_mul, mul_one, ← pow_succ', ← pow_succ, ← add_sub_assoc, sub_add_cancel]
    exact ⟨rfl, rfl⟩

theorem prop15_6_step3_unipotent_isUnit {A : Type u} [Ring A] (d : A) {M : ℕ}
    (hM : (d - 1) ^ M = 0) : let inv := ∑ j ∈ Finset.range M, (-(d - 1)) ^ j;
      d * inv = 1 ∧ inv * d = 1 ∧ IsUnit d := by
  intro inv
  have hz : (-(d - 1)) ^ M = 0 := by rw [neg_pow, hM, mul_zero]
  have he : 1 - (-(d - 1)) = d := by rw [sub_neg_eq_add, add_sub_cancel]
  have h : d * inv = 1 ∧ inv * d = 1 := by
    simpa only [he, hz, sub_zero] using geom_both (-(d - 1)) M
  exact ⟨h.1, h.2, ⟨⟨d, inv, h.1, h.2⟩, rfl⟩⟩

private theorem map_difference_pow {R : Type u} {X Y : Type v} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (f : X →ₗ[R] Y) (B : Module.End R X) (C : Module.End R Y)
    (h : ∀ x, f (B x) = C (f x)) (m : ℕ) (x : X) :
    f (((B - 1) ^ m) x) = ((C - 1) ^ m) (f x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ']
    change f (B (((B - 1) ^ m) x) - ((B - 1) ^ m) x) =
      C (((C - 1) ^ m) (f x)) - ((C - 1) ^ m) (f x)
    rw [map_sub, h, ih]

theorem prop15_6_step3_unipotent_subquotient {R : Type u} {V : Type v} [CommRing R]
    [AddCommGroup V] [Module R V] (d : Module.End R V) {M : ℕ} (hunip : (d - 1) ^ M = 0) : (∀
    (W : Submodule R V) (hW : ∀ x ∈ W, d x ∈ W), (LinearMap.restrict d hW - 1) ^ M = 0) ∧ (∀
    (W : Submodule R V) (hW : ∀ x ∈ W, d x ∈ W),
    (Submodule.mapQ W W d (fun x hx => hW x hx) - 1) ^ M = 0) ∧ (∀ (r : ℕ),
    let dSum : Module.End R (Fin r → V) := {
        toFun := fun f j => d (f j),
        map_add' := fun f g => funext fun j => map_add d (f j) (g j),
        map_smul' := fun c f => funext fun j => map_smul d c (f j) };
      (dSum - 1) ^ M = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro W hW
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have he := map_difference_pow W.subtype (d.restrict hW) d (fun _ => rfl) M x
    rw [hunip] at he
    exact he
  · intro W hW
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W y
    have he := map_difference_pow W.mkQ d (W.mapQ W d (fun x hx => hW x hx))
      (fun _ => rfl) M x
    rw [hunip, LinearMap.zero_apply, map_zero] at he
    exact he.symm
  · intro r dSum
    apply LinearMap.ext
    intro x
    funext j
    have he := map_difference_pow (LinearMap.proj j) dSum d (fun _ => rfl) M x
    rw [hunip] at he
    exact he

/-- Replace a single factor by the identity, leaving every other factor in place. -/
def orderedProdSkip {A : Type u} [Monoid A] {n : ℕ} (b : Fin n → A) (i : Fin n) : A :=
  orderedProd (fun j => if j = i then 1 else b j)

private theorem split_product {A : Type u} [Monoid A] {n : ℕ}
    (b : Fin n → A) (hc : ∀ j l, Commute (b j) (b l)) (i : Fin n) :
    orderedProd b = orderedProdSkip b i * b i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let t : Fin n → A := fun j => b j.succ
    cases i using Fin.cases with
    | zero =>
      have he : orderedProdSkip b 0 = orderedProd t := by
        simp [orderedProdSkip, orderedProd, t]
      rw [he]
      exact (commute_product (b 0) t (fun j => hc 0 j.succ)).eq
    | succ j =>
      have he : orderedProdSkip b j.succ = b 0 * orderedProdSkip t j := by
        simp [orderedProdSkip, orderedProd, t, Ne.symm (Fin.succ_ne_zero j)]
      rw [he, mul_assoc]
      exact congrArg (b 0 * ·) (ih t (fun l r => hc l.succ r.succ) j)

def adjugateOp {A : Type u} [Ring A] {n : ℕ} (p iOp : A) (b s : Fin n → A) : A :=
  ∑ j, p * orderedProdSkip b j * s j * iOp

theorem prop15_6_step4_adjugate_factorization {A : Type u} [Ring A] {n : ℕ}
    (p iOp alt bLast bF : A) (b s : Fin n → A) (hpi : p * iOp = 1) (halt_eq : alt = iOp * p)
    (hcoset : alt * (1 - ∑ j : Fin n, s j) = 0) (hcomm_b : ∀ j l : Fin n, Commute (b j) (b l))
    (hcomm_alt : Commute (orderedProd b) alt) (hswap : ∀ j : Fin n, b j * s j = s j * bLast)
    (hnat : bLast * iOp = iOp * bF) : p * orderedProd b * iOp = adjugateOp p iOp b s * bF := by
  have hpa : p * alt = p := by rw [halt_eq, ← mul_assoc, hpi, one_mul]
  have ha : p * orderedProd b * alt = p * orderedProd b := by
    rw [mul_assoc, hcomm_alt.eq, ← mul_assoc, hpa]
  have hs : p * orderedProd b * (∑ j, s j) = p * orderedProd b := by
    have he := congrArg (p * orderedProd b * ·) hcoset
    rw [← mul_assoc, ha, mul_sub, mul_one, mul_zero, sub_eq_zero] at he
    exact he.symm
  calc
    _ = p * orderedProd b * (∑ j, s j) * iOp := by rw [hs]
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_mul, adjugateOp, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [split_product b hcomm_b j]
      simp only [mul_assoc, ← hnat]
      rw [← mul_assoc (b j), hswap, mul_assoc (s j)]

theorem prop15_6_step4_c_comp_d_eq_zero {A : Type u} [Ring A] (cF dF dHF r bF : A)
    (h15_18 : bF * cF = 0) (h15_19 : dHF = r * bF)
    (hnat : cF * dF = dHF * cF) : cF * dF = 0 ∧ (IsUnit dF → cF = 0) := by
  have hz : cF * dF = 0 := by
    rw [hnat, h15_19, mul_assoc, h15_18, mul_zero]
  exact ⟨hz, fun h => h.mul_left_inj.mp (by rw [hz, zero_mul])⟩

theorem prop15_11_regular_nilpotent_and_perverse {Obj : Type u₁} (IsZero Tempered
    AntiTempered HasGenericRegNilpotentSS dInv : Obj → Prop) (horth : ∀ X : Obj, Tempered X →
    AntiTempered X → IsZero X) (hlem15_9 : ∀ X : Obj, dInv X → Tempered X)
    (hlem15_10_1 : ∀ X : Obj, ¬ HasGenericRegNilpotentSS X → AntiTempered X) (F : Obj)
    (hdF : dInv F) (pH : ℤ → Obj) (hprop15_6_1 : ∀ i : ℤ, dInv F → dInv (pH i))
    (hlem15_10_2 : ∀ i : ℤ, i ≠ 0 →
    AntiTempered (pH i)) : (¬ IsZero F → HasGenericRegNilpotentSS F) ∧ (∀ i : ℤ, i ≠ 0 →
    IsZero (pH i)) := by
  constructor
  · intro hn
    by_contra h
    exact hn (horth F (hlem15_9 F hdF) (hlem15_10_1 F h))
  · intro i hi
    exact horth _ (hlem15_9 _ (hprop15_6_1 i hdF)) (hlem15_10_2 i hi)

/-- Geometric inputs at a fixed character. The three outputs of Proposition 15.4
all concern the degree-zero member of the same family. -/
structure Prop1512Data (k : Type u) (Obj : Type u₁) (EndRing : Obj → Type u₂)
    (muObj : Obj → Type v) [Field k] [∀ X : Obj, Ring (EndRing X)]
    [∀ X : Obj, AddCommGroup (muObj X)] [∀ X : Obj, Module k (muObj X)] where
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

private theorem zero_of_unit {k : Type u} {Obj : Type u₁} {EndRing : Obj → Type u₂}
    {muObj : Obj → Type v} [Field k] [∀ X : Obj, Ring (EndRing X)]
    [∀ X : Obj, AddCommGroup (muObj X)] [∀ X : Obj, Module k (muObj X)]
    (ctx : Prop1512Data k Obj EndRing muObj)
    (i : ℕ) (hi : 0 < i) (hu : IsUnit (ctx.dEnd (ctx.Fi i))) : ctx.IsZero (ctx.Fi i) := by
  -- Only the first conclusion of 15.11 is needed. Use the constant family
  -- here, since its anti-temperedness is already supplied by 14.14(3).
  have hn := ctx.prop14_14_3_no_reg_nilp i hi
  have hr := (prop15_11_regular_nilpotent_and_perverse ctx.IsZero ctx.Tempered
    ctx.AntiTempered ctx.HasGenericRegNilpotentSS (fun X => IsUnit (ctx.dEnd X))
    ctx.horth ctx.hlem15_9 ctx.hlem15_10_1 (ctx.Fi i) hu (fun _ => ctx.Fi i)
    (fun _ h => h) (fun _ _ => ctx.hlem15_10_1 _ hn)).1
  exact Classical.byContradiction fun h => hn (hr h)

def prop15_12_mu_dim1_equiv {k : Type u} {Obj : Type u₁} {EndRing : Obj → Type u₂}
    {muObj : Obj → Type v} [Field k] [∀ X : Obj, Ring (EndRing X)]
    [∀ X : Obj, AddCommGroup (muObj X)] [∀ X : Obj, Module k (muObj X)]
    (ctx : Prop1512Data k Obj EndRing muObj) : muObj (ctx.Fi 0) ≃ₗ[k] k :=
  ctx.prop15_4_mu_dim1 fun i hi => by
    obtain ⟨_, hM⟩ := ctx.prop15_6_3_unipotent i
    exact ctx.dr_conservative i (zero_of_unit ctx i hi
      (prop15_6_step3_unipotent_isUnit _ hM).2.2)

theorem prop15_12_higher_tor_vanish_and_eigensheaf_exists {k : Type u} {Obj : Type u₁}
    {EndRing : Obj → Type u₂} {muObj : Obj → Type v} [Field k] [∀ X : Obj, Ring (EndRing X)]
    [∀ X : Obj, AddCommGroup (muObj X)] [∀ X : Obj, Module k (muObj X)]
    (ctx : Prop1512Data k Obj EndRing muObj) : (∀ i : ℕ, 0 < i → ctx.IsZero (ctx.Fi i)) ∧
    (∀ i : ℕ, 0 < i → ctx.TorZero i) ∧
    ctx.IsPerverse (ctx.Fi 0) ∧ ctx.IsEigensheaf (ctx.Fi 0) ∧
    Nonempty (muObj (ctx.Fi 0) ≃ₗ[k] k) := by
  have hz (i : ℕ) (hi : 0 < i) : ctx.IsZero (ctx.Fi i) := by
    obtain ⟨_, hM⟩ := ctx.prop15_6_3_unipotent i
    exact zero_of_unit ctx i hi (prop15_6_step3_unipotent_isUnit _ hM).2.2
  have ht (i : ℕ) (hi : 0 < i) := ctx.dr_conservative i (hz i hi)
  exact ⟨hz, ht, ctx.prop15_4_perverse ht, ctx.prop15_4_eigensheaf ht,
    ⟨prop15_12_mu_dim1_equiv ctx⟩⟩

theorem prop15_12_feeds_thm20_3_cor16_6 {k : Type u} {Obj : Type u₁}
    {Hom : Obj → Obj → Type u₂} {EndRing : Obj → Type u₂} {muObj : Obj → Type v} [Field k]
    [∀ A B : Obj, AddCommGroup (Hom A B)] [∀ A B : Obj, Module k (Hom A B)]
    [∀ X : Obj, Ring (EndRing X)] [∀ X : Obj, AddCommGroup (muObj X)]
    [∀ X : Obj, Module k (muObj X)] (D :
    Liuxiv.VaryingEigensheafUniqueness.ExactFaithfulMuData k Obj Hom muObj)
    (ctx : Prop1512Data k Obj EndRing muObj) : (∀ {F' : Obj}
    (ι : Hom F' (ctx.Fi 0)), D.IsMono ι → D.IsZeroObj F' ∨ ∃ ιInv : Hom (ctx.Fi 0) F',
    D.compHom ι ιInv = D.idHom (ctx.Fi 0) ∧ D.compHom ιInv ι = D.idHom F') ∧
    (∀ φ : Hom (ctx.Fi 0) (ctx.Fi 0), ∃! c : k, φ = c • D.idHom (ctx.Fi 0)) ∧ (∀ {F' : Obj}
    (α β : Hom F' (ctx.Fi 0)) (αInv βInv : Hom (ctx.Fi 0) F'),
    D.compHom α αInv = D.idHom (ctx.Fi 0) → D.compHom αInv α = D.idHom F' →
    D.compHom β βInv = D.idHom (ctx.Fi 0) → D.compHom βInv β = D.idHom F' → ∃! c : kˣ, β =
    (c : k) • α) :=
  Liuxiv.VaryingEigensheafUniqueness.cor16_6_simple_and_scalar_end D (ctx.Fi 0)
    (prop15_12_mu_dim1_equiv ctx)

theorem prop15_12_step1_finite_length_tor_vanish {Mod : Type u₁} (len : Mod → ℕ)
    (TorZero : Mod → ℕ → Prop) (hbase : ∀ E : Mod, len E ≤ 1 → ∀ i : ℕ, 0 < i → TorZero E i)
    (hses : ∀ E : Mod, 1 < len E →
    ∃ E₁ E₂ : Mod, len E₁ < len E ∧ len E₂ < len E ∧ ∀ i : ℕ, 0 < i →
    TorZero E₁ i → TorZero E₂ i → TorZero E i) : ∀ E : Mod, ∀ i : ℕ, 0 < i → TorZero E i := by
  intro E
  induction h : len E using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases he : len E ≤ 1
    · exact hbase E he
    obtain ⟨E₁, E₂, h₁, h₂, hs⟩ := hses E (by omega)
    subst n
    exact fun i hi => hs i hi (ih _ h₁ E₁ rfl i hi) (ih _ h₂ E₂ rfl i hi)

theorem sample_prop15_6_concrete_checks :
    (let U : Matrix (Fin 2) (Fin 2) ℚ := !![1, 3; 0, 1]
     (U - 1) ^ 2 = 0 ∧ U * (∑ j ∈ Finset.range 2, (-(U - 1)) ^ j) = 1 ∧ IsUnit U) ∧
    (let b : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := ![!![1, 2; 0, 1], !![1, 5; 0, 1]]
     (orderedProd b - 1) ^ (2 * (2 - 1) + 1) = 0) ∧
    (let M : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 5, 4]
     let adjM : Matrix (Fin 2) (Fin 2) ℚ := !![4, -1; -5, 2]
     M.det = 3 ∧ adjM * M = M.det • (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U
    have hu : (U - 1) ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [U, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    have hi := prop15_6_step3_unipotent_isUnit U hu
    exact ⟨hu, hi.1, hi.2.2⟩
  · intro b
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [b, orderedProd, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · intro M adjM
    have he : M.det = 3 := by norm_num [M, Matrix.det_fin_two]
    refine ⟨he, ?_⟩
    rw [he]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, adjM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

end Liuxiv.OperCriticalLevelExistence
