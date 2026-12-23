import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Monoid.ToMulBot
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.PNat.Defs
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Order.Filter.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Valuation.Basic
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book000
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book007
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book008
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book014

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.RingTheory.LocalAlgebra.Factorial
section
/-!
# Regular local rings of positive characteristic are UFDs

We show flatness of Frobenius, inducting on dimension and using a local
flatness criterion proved here by a lifting argument. Then we prove factoriality
by applying Frobenius to colon ideals. Over a perfect field this also
gives factoriality of formally smooth local algebras essentially of finite type.

## Outline of the flatness criterion

For `R → S`, assume flatness mod `x ∈ R` and `y ∈ S`, where `x` maps to `y^q`.
Consider the flatness obstruction, the kernel of multiplication on `S ⊗ I` for
an ideal `I`. We show every kernel element comes by multiplication by `x` from
a kernel element for `(I : x)`. Indeed, flatness modulo `x` and `y` shows
it comes from such a tensor up to error divisible by `y`; we iterate through
`q` layers, using regularity of `y`. This clears the error since `x` maps
to `y^q`. Noetherian induction (and Nakayama when the colon does not strictly
enlarge `I`) finishes.

In the Frobenius application the quotient by `x` (and `y`) is again regular
local, so the theorem yields an induction on dimension.
-/

section

open IsLocalRing

namespace OAI.RingTheory.LocalAlgebra

private lemma flat_relation {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    {f : R →+* S} (hf : f.Flat)
    (a : ι → R) (b : ι → S) (h : ∑ i, f (a i) * b i = 0) :
    ∃ (n : ℕ) (c : ι → Fin n → R) (d : Fin n → S),
      (∀ i, b i = ∑ j, f (c i j) * d j) ∧ ∀ j, ∑ i, c i j * a i = 0 := by
  letI : Algebra R S := f.toAlgebra
  haveI : Module.Flat R S := hf
  have hsm : ∑ i, a i • b i = 0 := h
  obtain ⟨n, c, d, he, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := S) hsm
  refine ⟨n, c, d, he, fun j => ?_⟩
  simp_rw [show ∀ i, c i j * a i = a i * c i j from fun i => mul_comm _ _]
  exact hz j

namespace FlatLift

open TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private noncomputable def multiplyTensor (I : Ideal R) : S ⊗[R] I →ₗ[S] S :=
  (AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ I.subtype.baseChange S

private lemma multiplyTensor_tmul (I : Ideal R) (s : S) (a : I) :
    multiplyTensor I (s ⊗ₜ[R] a) = algebraMap R S a * s := by
  rw [multiplyTensor, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
    AlgebraTensorModule.rid_tmul, Algebra.smul_def]
  rfl

section

variable {x : R} {y : S} {I J : Ideal R}
variable (u : J →ₗ[R] I)

private lemma multiplyTensor_baseChange (hu : ∀ a : J, (u a : R) = x * a)
    (w : S ⊗[R] J) :
    multiplyTensor I (u.baseChange S w) = algebraMap R S x * multiplyTensor J w := by
  induction w with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
  | tmul a b =>
    rw [LinearMap.baseChange_tmul, multiplyTensor_tmul, multiplyTensor_tmul, hu, map_mul, mul_assoc]

variable (g : R ⧸ Ideal.span {x} →+* S ⧸ Ideal.span {y})
variable (hg : ∀ a : R,
  g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap R S a))
variable (hflat : g.Flat)
include hg hflat

/-- Lift a relation mod `y` on a tuple coming from `R` to a combination of relations
mod `x`, up to error divisible by `y`. -/
private lemma lift_relation {ι : Type*} [Fintype ι] (a : ι → R) (b : ι → S)
    (h : y ∣ ∑ i, algebraMap R S (a i) * b i) :
    ∃ (n : ℕ) (c : ι → Fin n → R) (d : Fin n → S) (e : ι → S),
      (∀ i, b i = (∑ j, c i j • d j) + y • e i) ∧ ∀ j, x ∣ ∑ i, c i j * a i := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sum] at h
  simp_rw [map_mul, ← hg] at h
  obtain ⟨n, c', d', he, hz⟩ := flat_relation hflat _ _ h
  choose c hc using fun i j => Ideal.Quotient.mk_surjective (c' i j)
  choose d hd using fun j => Ideal.Quotient.mk_surjective (d' j)
  simp_rw [← hc, ← hd, hg, ← map_mul, ← map_sum,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton] at he
  choose e he using he
  refine ⟨n, c, d, e, ?_, ?_⟩
  · simp_rw [smul_eq_mul, Algebra.smul_def]
    exact fun i => sub_eq_iff_eq_add'.mp (he i)
  · simp_rw [← hc, ← map_mul, ← map_sum, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hz
    exact hz

variable (hsurj : ∀ a : I, x ∣ (a : R) → ∃ b : J, u b = a)
include hsurj

private lemma lift_sum_mod {ι : Type*} [Fintype ι] (a : ι → I) (b : ι → S)
    (h : y ∣ multiplyTensor I (∑ i, b i ⊗ₜ[R] a i)) :
    ∃ v w, (∑ i, b i ⊗ₜ[R] a i) = u.baseChange S v + y • w := by
  simp_rw [map_sum, multiplyTensor_tmul] at h
  obtain ⟨n, c, d, e, he, hz⟩ := lift_relation g hg hflat _ _ h
  choose z hz using fun j => hsurj (∑ i, c i j • a i) (by rw [Submodule.coe_sum]; exact hz j)
  refine ⟨∑ j, d j ⊗ₜ[R] z j, ∑ i, e i ⊗ₜ[R] a i, ?_⟩
  simp_rw [he, add_tmul, Finset.sum_add_distrib, map_sum, sum_tmul,
    LinearMap.baseChange_tmul, hz, tmul_sum, ← smul_tmul, Finset.smul_sum, smul_tmul']
  rw [Finset.sum_comm]

private lemma lift_mod (w₀ : S ⊗[R] I) (h : y ∣ multiplyTensor I w₀) :
    ∃ v w, w₀ = u.baseChange S v + y • w := by
  obtain ⟨t, e⟩ := TensorProduct.exists_finset w₀
  rw [← Finset.sum_attach] at e
  subst w₀
  exact lift_sum_mod u g hg hflat hsurj (fun i : ↥t => i.1.2) (fun i => i.1.1) h

variable (hu : ∀ a : J, (u a : R) = x * a) (hy : IsRegular y)
include hu hy

/-- Iterate the lifting. The error term still has highly divisible image since all
terms removed have image divisible by the image of `x`. -/
private lemma lift_mod_pow (n : ℕ) (hx : y ^ n ∣ algebraMap R S x)
    (w₀ : S ⊗[R] I) (h : y ^ n ∣ multiplyTensor I w₀) :
    ∃ v w, w₀ = u.baseChange S v + y ^ n • w := by
  induction n generalizing w₀ with
  | zero => exact ⟨0, w₀, by simp⟩
  | succ n ih =>
    rw [pow_succ'] at hx h ⊢
    obtain ⟨v, w, rfl⟩ := lift_mod u g hg hflat hsurj w₀ (dvd_of_mul_right_dvd h)
    rw [map_add, multiplyTensor_baseChange u hu, map_smul, smul_eq_mul,
      dvd_add_right (dvd_mul_of_dvd_left hx _)] at h
    obtain ⟨a, ha⟩ := h
    rw [mul_assoc] at ha
    obtain ⟨v', w', rfl⟩ := ih (dvd_of_mul_left_dvd hx) w ⟨a, hy.left ha⟩
    exact ⟨v + y • v', w', by rw [smul_add, map_add, map_smul, mul_smul, add_assoc]⟩

variable (hij : I ≤ J)

omit hg hflat hsurj hy in
private lemma scalar_map (w : S ⊗[R] I) :
    algebraMap R S x • w = u.baseChange S ((Submodule.inclusion hij).baseChange S w) := by
  induction w with
  | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb]
  | tmul a b =>
    have h : u (Submodule.inclusion hij b) = x • b := Subtype.ext (hu _)
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h, tmul_smul,
      IsScalarTower.algebraMap_smul]

variable {q : ℕ} (hx : algebraMap R S x = y ^ q)
include hij hx

/-- A kernel element lifts to a kernel element on the colon ideal. -/
private lemma kernel_lift (w₀ : S ⊗[R] I) (h : multiplyTensor I w₀ = 0) :
    ∃ v, multiplyTensor J v = 0 ∧ w₀ = u.baseChange S v := by
  obtain ⟨v, w, e⟩ := lift_mod_pow u g hg hflat hsurj hu hy q (dvd_of_eq hx.symm) w₀
    (h.symm ▸ dvd_zero _)
  rw [← hx, scalar_map u hu hij, ← map_add] at e
  refine ⟨_, ?_, e⟩
  rw [e, multiplyTensor_baseChange u hu, hx] at h
  exact (hy.pow q).left (h.trans (mul_zero _).symm)

private lemma kernel_zero_step [IsNoetherianRing R] [IsNoetherianRing S]
    (hm : algebraMap R S x ∈ (⊥ : Ideal S).jacobson)
    (ih : I < J → (multiplyTensor (S := S) J).ker = ⊥) :
    (multiplyTensor (S := S) I).ker = ⊥ := by
  rcases hij.lt_or_eq with h | h
  · rw [eq_bot_iff]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := kernel_lift u g hg hflat hsurj hu hy hij hx w hw
    rw [← LinearMap.mem_ker, ih h, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact zero_mem _
  · subst J
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
      (IsNoetherian.noetherian _) ?_ le_rfl
    intro w hw
    obtain ⟨v, hv, rfl⟩ := kernel_lift u g hg hflat hsurj hu hy hij hx w hw
    have e := scalar_map u hu hij v
    rw [show Submodule.inclusion hij = LinearMap.id from rfl,
      LinearMap.baseChange_id, LinearMap.id_apply] at e
    rw [← e]
    exact Submodule.smul_mem_smul hm hv

end

end FlatLift

open FlatLift TensorProduct in
/-- A lifting criterion for flatness: suppose `x` maps to `y^q` in the Jacobson
radical, `y` is regular, and flatness holds modulo `x` and `y`. Then flatness lifts. -/
lemma flat_of_flat_quotient {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) {x : R} {y : S} {q : ℕ} (hx : f x = y ^ q)
    (hm : f x ∈ (⊥ : Ideal S).jacobson) (hy : IsRegular y)
    (g : R ⧸ Ideal.span {x} →+* S ⧸ Ideal.span {y})
    (hg : ∀ a, g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a))
    (hflat : g.Flat) : f.Flat := by
  let := f.toAlgebra
  change Module.Flat R S
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  suffices h : (multiplyTensor (S := S) I).ker = ⊥ by
    intro a b hab
    apply LinearMap.ker_eq_bot.mp h
    exact congrArg (AlgebraTensorModule.rid R S S) hab
  -- Noetherian induction with the ideal (I : x)
  have wf : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) :=
    IsNoetherian.wf inferInstance
  induction I using wf.induction with
  | h I ih =>
    let J := Submodule.comap (LinearMap.mulLeft R x) I
    let u : J →ₗ[R] I := (LinearMap.mulLeft R x).restrict (fun _ h => h)
    have hij : I ≤ J := fun _ h => I.mul_mem_left x h
    refine kernel_zero_step u g hg hflat ?_ (fun _ => rfl) hy hij hx hm (ih J)
    rintro ⟨a, ha⟩ ha'
    change x ∣ a at ha'
    obtain ⟨b, rfl⟩ := ha'
    exact ⟨⟨b, ha⟩, rfl⟩

/-- The easy direction of Kunz's theorem: the Frobenius (or iterate)
on a regular local ring is flat. -/
lemma flat_of_pow {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (f : R →+* R) {q : ℕ} (hq : 0 < q) (hf : ∀ a, f a = a ^ q) : f.Flat := by
  induction he : embeddingDim R using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos (embeddingDim R) with h | h
    · exact RingHom.Flat.of_isField (finrank_cotangentSpace_eq_zero_iff.mp h) f
    obtain ⟨z, hz, -⟩ := exists_partialParameters_span_maximalIdeal R
    let i : Fin (embeddingDim R) := ⟨0, h⟩
    let x := z i
    obtain ⟨_, he'⟩ := regular_quotient_singleton (hz.mem i) (hz.notMem_sq i)
    have := regular_isDomain R
    have hstable (I : Ideal R) : I ≤ I.comap f := by
      intro a ha
      rw [Ideal.mem_comap, hf]
      exact I.pow_mem_of_mem ha q hq
    let I := Ideal.span {x}
    let g := Ideal.quotientMap I f (hstable I)
    refine flat_of_flat_quotient f (hf x) ?_ (IsRegular.of_ne_zero (hz.ne_zero i)) g (fun _ => rfl) ?_
    · rw [jacobson_eq_maximalIdeal _ bot_ne_top]
      exact hstable _ (hz.mem i)
    · refine ih _ ?_ g ?_ rfl
      · dsimp only [I, x]
        omega
      · intro a
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.Quotient.mk _ (f a) = _
        rw [hf, map_pow]

lemma mem_map_colon_of_flat {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.Flat) {I : Ideal R} {x : R} {y : S}
    (h : f x * y ∈ I.map f) :
    y ∈ (I.colon {x}).map f := by
  change f x * y ∈ Submodule.span S (f '' I) at h
  obtain ⟨t, ht, b, hb⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp h
  have hsum : ∑ i : t, f (i : R) * (-b i) = -(f x * y) := by
    rw [← hb, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_neg, smul_eq_mul, mul_comm (b i)]
  obtain ⟨n, c, d, he, hz⟩ := flat_relation hf
    (fun i : Option t => i.elim x (↑·)) (fun i => i.elim y (fun j => -b j))
    (by rw [Fintype.sum_option]; exact add_eq_zero_iff_neg_eq.mpr hsum.symm)
  rw [show y = _ from he none]
  refine sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f ?_)
  specialize hz j
  simp only [Fintype.sum_option, Option.elim] at hz
  rw [Submodule.mem_colon_singleton, smul_eq_mul, add_eq_zero_iff_eq_neg.mp hz]
  exact neg_mem (sum_mem fun i _ => I.mul_mem_left _ (ht i.2))

lemma mem_of_mem_maximalIdeal_pow_sup {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {I : Ideal R} {y : R} (h : ∀ n : ℕ, y ∈ maximalIdeal R ^ n ⊔ I) : y ∈ I := by
  by_cases hi : I = ⊤
  · simp [hi]
  have := Ideal.Quotient.nontrivial_iff.mpr hi
  have hs := Ideal.Quotient.mk_surjective (I := I)
  have := of_surjective' _ hs
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal (R ⧸ I)).ne_top,
    Ideal.mem_iInf]
  intro n
  rw [← map_maximalIdeal_of_surjective _ hs, ← Ideal.map_pow, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective' _ hs, Ideal.mk_ker]
  exact h n

section

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

/-- If `x,y` belong to the colon ideal `I = ((a) : b)`, then
`x^(q - 1)y` lies in the q-th Frobenius power of `I`, by flatness. Writing
`I = J + (x)` with `J` strictly smaller captures `y` in `(x)` up to a q-th order error. -/
private lemma mem_pow_sup_span_of_mem_colon {f : R →+* R} {q : ℕ} (hq : 0 < q) (hf : ∀ a, f a = a ^ q)
    {a b x y : R} {J : Ideal R}
    (hi : (Ideal.span {a}).colon {b} = J ⊔ Ideal.span {x}) (hx : x ∉ J)
    (hy : y ∈ (Ideal.span {a}).colon {b}) :
    y ∈ maximalIdeal R ^ q ⊔ Ideal.span {x} := by
  have hflat := flat_of_pow f hq hf
  have hx' : x ∈ (Ideal.span {a}).colon {b} :=
    hi.symm ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
  rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton] at hx' hy
  have ht : x ^ (q - 1) * y ∈ ((Ideal.span {a}).colon {b}).map f := by
    apply mem_map_colon_of_flat hflat
    rw [Ideal.map_span, Set.image_singleton, hf, hf, Ideal.mem_span_singleton]
    have hd := mul_dvd_mul (pow_dvd_pow_of_dvd hx' (q - 1)) hy
    rw [← pow_succ, Nat.sub_add_cancel hq, mul_pow] at hd
    convert hd using 1
    rw [← pow_sub_mul_pow b (show 1 ≤ q by omega), pow_one]
    ac_rfl
  rw [hi, Ideal.map_sup, Ideal.map_span, Set.image_singleton] at ht
  obtain ⟨s, hs, t, ht, e⟩ := Submodule.mem_sup.mp ht
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ht
  have hmem : f x * (y - x * c) ∈ J.map f := by
    have he : f x * y = x * (s + f x * c) := by
      rw [e, ← mul_assoc x, ← pow_succ', Nat.sub_add_cancel hq, hf]
    rw [mul_sub, he, mul_add, mul_left_comm x (f x), add_sub_cancel_right]
    exact Ideal.mul_mem_left _ _ hs
  have hj : J.colon {x} ≤ maximalIdeal R := by
    apply le_maximalIdeal
    intro h
    have : (1 : R) ∈ J.colon {x} := h.symm ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, one_smul] at this
    exact hx this
  have hmap : (J.colon {x}).map f ≤ maximalIdeal R ^ q := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap, hf]
    exact Ideal.pow_mem_pow (hj hz) _
  exact Submodule.mem_sup.mpr ⟨_, hmap (mem_map_colon_of_flat hflat hmem), _,
    Ideal.mem_span_singleton.mpr (dvd_mul_right x c), sub_add_cancel y (x * c)⟩

private lemma exists_span_colon (p : ℕ) [Fact p.Prime] [CharP R p] (a b : R) :
    ∃ x : R, (Ideal.span {a}).colon {b} = Ideal.span {x} := by
  let I := (Ideal.span {a}).colon {b}
  change ∃ _, I = _
  rcases (bot_le (a := I)).eq_or_lt with h | h
  · exact ⟨0, by simp [← h]⟩
  have wf : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) :=
    IsNoetherian.wf inferInstance
  obtain ⟨J, hj, hmax⟩ := wf.has_min {J | J < I} ⟨_, h⟩
  obtain ⟨hle, x, hx, hx'⟩ := SetLike.lt_iff_le_and_exists.mp (show J < I from hj)
  have hxi := I.span_singleton_le_iff_mem.mpr hx
  have hi : J ⊔ Ideal.span {x} = I := by
    refine (sup_le hle hxi).eq_or_lt.resolve_right fun ht => hmax _ ht ?_
    exact SetLike.lt_iff_le_and_exists.mpr
      ⟨le_sup_left, x, Ideal.mem_sup_right (Ideal.mem_span_singleton_self x), hx'⟩
  refine ⟨x, le_antisymm ?_ hxi⟩
  intro y hy
  refine mem_of_mem_maximalIdeal_pow_sup fun n => ?_
  have hn : n < p ^ n := Nat.lt_pow_self (Fact.out (p := p.Prime)).one_lt
  have hle' : maximalIdeal R ^ (p ^ n) ⊔ Ideal.span {x} ≤ maximalIdeal R ^ n ⊔ Ideal.span {x} :=
    sup_le_sup (Ideal.pow_le_pow_right hn.le) le_rfl
  exact hle' (mem_pow_sup_span_of_mem_colon (lt_of_le_of_lt (Nat.zero_le _) hn) (iterateFrobenius_def p n)
    hi.symm hx' hy)

end

/-- Regular local rings of positive characteristic are UFDs. -/
theorem uniqueFactorizationMonoid_of_regular (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] : UniqueFactorizationMonoid R := by
  have := regular_isDomain R
  constructor
  intro a
  refine ⟨fun ha => ⟨ha.ne_zero, ha.not_isUnit, ?_⟩, Prime.irreducible⟩
  intro c b h
  obtain ⟨x, e⟩ := exists_span_colon p a b
  have dvd (z : R) : x ∣ z ↔ a ∣ z * b := by
    rw [← Ideal.mem_span_singleton, ← e, Submodule.mem_colon_singleton, smul_eq_mul,
      Ideal.mem_span_singleton]
  obtain ⟨y, hy⟩ := (dvd a).mpr (dvd_mul_right a b)
  rcases ha.isUnit_or_isUnit hy with h' | h'
  · right
    simpa using (dvd 1).mp h'.dvd
  · left
    have : a ∣ x := by
      rw [hy]
      simpa using mul_dvd_mul (dvd_refl x) (h'.dvd (a := 1))
    exact this.trans ((dvd c).mpr h)

/-- A formally smooth local algebra essentially of finite type over a perfect field
of positive characteristic has unique factorization. -/
theorem factorial_of_formallySmooth (k R : Type*) [Field k] [PerfectField k]
    [Fact (ringChar k).Prime] [CommRing R] [Algebra k R] [IsLocalRing R]
    [Algebra.EssFiniteType k R] (h : Algebra.FormallySmooth k R) :
    UniqueFactorizationMonoid R := by
  have := charP_of_injective_algebraMap (algebraMap k R).injective (ringChar k)
  have := (regular_iff_formallySmooth k R).mpr h
  exact uniqueFactorizationMonoid_of_regular R (ringChar k)

end OAI.RingTheory.LocalAlgebra
end
-- <<< OAI.RingTheory.LocalAlgebra.Factorial


-- >>> OAI.AlgebraicGeometry.Resolution.Atlas.PolarIdeals
section
/-!
# Coherent pairs indexed by the atlas

For each affine chart, choose finitely many algebra generators (including 1) of its
coordinate ring in the function field.
Form on the atlas the sheaf of their common denominators and its polar. The product
is the unit ideal on the smooth part by unique factorization, and the polar contains
the generators everywhere while it is just the unit ideal on that affine chart.
Together with the marking itself, these pairs provide a `CoxSystem`.
-/

open OAI.RingTheory.CommonField OAI.RingTheory.LocalAlgebra

universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

open Graded
namespace PolarIdeal

section Polar

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M : Submodule k K}

/-- The polar: multiply a (possibly fractional) submodule into the algebra. -/
def polar (A : Subalgebra k K) (M : Submodule k K) : Submodule k K :=
  A.toSubmodule / M

theorem mem_polar {x : K} : x ∈ polar A M ↔ ∀ y ∈ M, x * y ∈ A :=
  Submodule.mem_div_iff_forall_mul_mem

theorem mul_polar_le : M * polar A M ≤ A.toSubmodule := by
  rw [mul_comm]
  exact Submodule.le_div_iff_mul_le.mp le_rfl

theorem le_polar_polar : M ≤ polar A (polar A M) :=
  Submodule.le_div_iff_mul_le.mpr mul_polar_le

theorem one_mem_polar : 1 ∈ polar A M ↔ M ≤ A.toSubmodule :=
  Submodule.one_mem_div

theorem polar_le (h : 1 ∈ M) : polar A M ≤ A.toSubmodule := by
  intro x hx
  change x ∈ A
  simpa only [mul_one] using mem_polar.mp hx 1 h

theorem mem_of_relPrime [UniqueFactorizationMonoid A]
    {r s : A} (hrs : IsRelPrime r s) (hr : r ≠ 0)
    {x : K} (hrx : (r : K) * x ∈ A) (hsx : (s : K) * x ∈ A) :
    x ∈ A := by
  have hrsx : (⟨_, hrx⟩ : A) * s = r * ⟨_, hsx⟩ := by
    apply Subtype.ext
    change (r : K) * x * s = r * ((s : K) * x)
    ac_rfl
  obtain ⟨y, hy⟩ := hrs.dvd_of_dvd_mul_right ⟨_, hrsx⟩
  have : x = (y : K) := mul_left_cancel₀ (mt A.coe_eq_zero.mp hr) (congrArg Subtype.val hy)
  rw [this]
  exact y.property

/-- In a UFD a nonzero denominator ideal has a generator. A minimal denominator
divides every other denominator, since a gcd of denominators is a denominator. -/
theorem denominator_dvd [UniqueFactorizationMonoid A]
    (hm : 1 ∈ M) (h : polar A M ≠ 0) :
    ∃ d : A, (d : K) ∈ polar A M ∧ d ≠ 0 ∧
      ∀ y : A, (y : K) ∈ polar A M → d ∣ y := by
  obtain ⟨x, hx, h0⟩ := Submodule.ne_bot_iff _ |>.mp h
  obtain ⟨d, ⟨hd, hd0⟩, min⟩ := wellFounded_dvdNotUnit.has_min
    {d : A | (d : K) ∈ polar A M ∧ d ≠ 0}
    ⟨⟨x, polar_le hm hx⟩, hx, mt A.coe_eq_zero.mpr h0⟩
  refine ⟨d, hd, hd0, ?_⟩
  intro y hy
  obtain ⟨r, s, g, hrs, rfl, rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors d hd0 y
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hd0
  have hg : (g : K) ∈ polar A M := by
    rw [mem_polar]
    intro z hz
    apply mem_of_relPrime hrs (right_ne_zero_of_mul hd0)
    · rw [← mul_assoc, mul_comm (r : K)]
      exact mem_polar.mp hd z hz
    · rw [← mul_assoc, mul_comm (s : K)]
      exact mem_polar.mp hy z hz
  have hu : IsUnit r := by
    by_contra hnu
    exact min g ⟨hg, hg0⟩ ⟨hg0, r, hnu, rfl⟩
  exact mul_dvd_mul_left g hu.dvd

/-- Here is the product criterion we need locally over the smooth open. -/
theorem one_mem_product [UniqueFactorizationMonoid A]
    (hm : 1 ∈ M) (h : polar A M ≠ 0) :
    1 ∈ polar A M * polar A (polar A M) := by
  obtain ⟨d, hd, hd0, dvd⟩ := denominator_dvd hm h
  have hd0' : (d : K) ≠ 0 := mt A.coe_eq_zero.mp hd0
  rw [← mul_inv_cancel₀ hd0']
  refine Submodule.mul_mem_mul hd (mem_polar.mpr ?_)
  intro y hy
  obtain ⟨z, hz⟩ := dvd ⟨y, polar_le hm hy⟩ hy
  rw [show y = (d : K) * z from congrArg Subtype.val hz, inv_mul_cancel_left₀ hd0']
  exact z.property

theorem stable_polar : Stable A (polar A M) :=
  (stable_self A).div M

theorem polar_extendSpan : polar A (extendSpan A M) = polar A M :=
  (stable_self A).div_extendSpan M

theorem finite_polar [IsNoetherianRing A] (h : M ≠ 0) :
    FinitelyGenerated A (polar A M) :=
  (finitelyGenerated_self A).div h

theorem extendSpan_polar (h : LocalizationOf A B) (hm : FinitelyGenerated A M) :
    extendSpan B (polar A M) = polar B M := by
  apply le_antisymm
  · apply stable_polar.extendSpan_le.mpr
    intro x hx
    exact mem_polar.mpr fun y hy ↦ h.le (mem_polar.mp hx y hy)
  · intro x hx
    obtain ⟨s, hs, hf, hs'⟩ := hm.exists_generators
    have hsub : (x * ·) '' s ⊆ B :=
      Set.image_subset_iff.mpr fun y hy ↦ mem_polar.mp hx _ (hs hy)
    obtain ⟨d, -, hu, hdr⟩ := h.exists_common_denominator (hf.image _) hsub
    apply ((stable_extendSpan ..).unit_mul_mem_iff hu).mp
    apply mem_extendSpan
    rw [← polar_extendSpan, hs', mem_polar]
    intro y hy
    induction hy using ringSpan_induction with
    | mem y hy =>
        rw [mul_assoc]
        exact hdr _ (Set.mem_image_of_mem _ hy)
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ ih ih' => rw [mul_add]; exact add_mem ih ih'
    | mul _ hr _ _ ih => rw [mul_left_comm]; exact mul_mem hr ih

theorem ne_zero_mem_one (h : 1 ∈ M) : M ≠ 0 :=
  (Submodule.ne_bot_iff _).mpr ⟨_, h, one_ne_zero⟩

theorem polar_ne [IsFractionRing A K] (hm : FinitelyGenerated A M) :
    polar A M ≠ 0 := by
  have h : LocalizationOf A ⊤ := by
    refine ⟨le_top, fun x _ ↦ ?_⟩
    obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors A) x
    refine ⟨(d.val : K), d.val.prop, ⟨trivial, trivial, (IsLocalization.map_units K d).ne_zero⟩, ?_⟩
    rw [mul_comm, show x * (d.val : K) = a from hd]
    exact a.prop
  rw [← extendSpan_ne_zero (A := ⊤), extendSpan_polar h hm]
  exact ne_zero_mem_one (one_mem_polar.mpr (fun _ _ ↦ trivial))

theorem polar_polar_eq (h : 1 ∈ M) (hle : M ≤ A.toSubmodule) :
    polar A (polar A M) = A.toSubmodule := by
  apply le_antisymm (polar_le <| one_mem_polar.mpr hle)
  rw [← extendSpan_one]
  exact stable_polar.extendSpan_le.mpr <| Submodule.one_le.mpr <| le_polar_polar h

theorem unitSpan_pair [IsNoetherianRing A] [IsFractionRing A K]
    [UniqueFactorizationMonoid B] (h : LocalizationOf A B)
    (hm : FinitelyGenerated A M) (h1 : 1 ∈ M) :
    UnitSpan B (polar A M * polar A (polar A M)) := by
  refine unitSpan_iff.mpr ⟨?_, fun _ hx ↦ h.le (mul_polar_le hx)⟩
  rw [extendSpan_mul, extendSpan_polar h hm, extendSpan_polar h (finite_polar (ne_zero_mem_one h1))]
  rw [← polar_extendSpan (M := polar A M), extendSpan_polar h hm]
  apply one_mem_product h1
  rw [← extendSpan_polar h hm, extendSpan_ne_zero]
  exact polar_ne hm

end Polar

/-! ## The atlas construction -/

variable {k K ι : Type u} [Field k] [Field K] [Algebra k K]
  {A : ι → Subalgebra k K} {a : ι → Submodule k K}

theorem polar_compatible (hA : IsBirational A)
    (ha : Compatible A a) (haf : ∀ i, FinitelyGenerated (A i) (a i)) :
    Compatible A (fun i ↦ polar (A i) (a i)) := by
  refine ⟨fun i j ↦ extendSpan_eq_of_localizationOf fun R _ h ↦ ?_⟩
  have hi := (hA.overlap i j).localization R h
  have hj := (hA.overlap j i).localization R (by rw [sup_comm]; exact h)
  have eq : extendSpan R (a i) = extendSpan R (a j) := by
    rw [← extendSpan_trans h.le, ha.agree i j, extendSpan_trans h.le]
  rw [extendSpan_polar hi (haf i), extendSpan_polar hj (haf j), ← polar_extendSpan, eq, polar_extendSpan]

theorem exists_generators (hA : IsBirational A) (j : ι) :
    ∃ V : Submodule k K, 1 ∈ V ∧ V ≤ (A j).toSubmodule ∧
      A j ≤ Algebra.adjoin k (V : Set K) ∧ ∀ i, FinitelyGenerated (A i) V := by
  obtain ⟨s, hs, he⟩ := Subalgebra.fg_def.mp ((A j).fg_iff_finiteType.mpr (hA.finiteType j))
  refine ⟨Submodule.span k (insert 1 s), Submodule.subset_span (Set.mem_insert ..),
    ?_, ?_, fun _ ↦ finitelyGenerated_span _ (hs.insert _)⟩
  · rw [Submodule.span_le, Set.insert_subset_iff, ← he]
    exact ⟨one_mem (Algebra.adjoin k s), Algebra.subset_adjoin⟩
  · exact he.ge.trans (Algebra.adjoin_mono
      (fun _ hx ↦ Submodule.subset_span (Set.mem_insert_of_mem 1 hx)))

end PolarIdeal
open PolarIdeal

/-- Existence of a family as in `CoxSystem`. -/
theorem exists_coxSystem
    {k K ι : Type u} [Field k] [Field K] [Algebra k K] [Fintype ι]
    {A : ι → Subalgebra k K} {a : ι → Submodule k K}
    [PerfectField k] [Fact (ringChar k).Prime] (hA : IsBirational A) (ha : IsMarking A a)
    (hs : ∀ i, SmoothOff (A i) (a i)) :
    ∃ (J : Type u) (_ : Fintype J) (M : ι → J → Submodule k K) (δ : ι → J),
      CoxSystem A a M δ := by
  choose V hv1 hv hvgen hvf using exists_generators hA
  have finiteType := hA.finiteType
  have fractionRing := hA.fractionRing
  have noeth (i) : IsNoetherianRing (A i) := Algebra.FiniteType.isNoetherianRing k _
  let D i j := polar (A i) (V j)
  let F i j := polar (A i) (D i j)
  let M (i : ι) : Option (ι ⊕ ι) → Submodule k K := fun q ↦ q.elim (a i) (Sum.elim (D i) (F i))
  have prod (i) : (∏ q, M i q) = a i * ∏ j, (D i j * F i j) := by
    rw [Fintype.prod_option, Fintype.prod_sum_type, Finset.prod_mul_distrib]
    rfl
  have fd (j i) : FinitelyGenerated (A i) (D i j) := finite_polar (ne_zero_mem_one (hv1 j))
  have nd (i j) : D i j ≠ 0 := polar_ne (hvf j i)
  have cd (j) : Compatible A (fun i ↦ D i j) :=
    polar_compatible hA (Compatible.const ..) (hvf j)
  refine ⟨_, inferInstance, M, fun i ↦ some (.inr i), {
    ne_zero := ?_
    stable := ?_
    finitelyGenerated := ?_
    compatible := ?_
    prod_le := ?_
    prod_unit := ?_
    diagonal := fun i ↦ polar_polar_eq (hv1 i) (hv i)
    one_mem := fun i _ ↦ le_polar_polar (hv1 i)
    generates_chart := fun i ↦ (hvgen i).trans (Algebra.adjoin_mono fun _ hx _ ↦ le_polar_polar hx)
  }⟩
  · rintro i (_ | j | j)
    · exact ha.ne_zero i
    · exact nd i j
    · exact polar_ne (fd j i)
  · rintro i (_ | j | j)
    · exact ha.stable i
    · exact stable_polar
    · exact stable_polar
  · rintro i (_ | j | j)
    · exact finitelyGenerated_of_le (ha.le i)
    · exact fd j i
    · exact finite_polar (nd i j)
  · rintro (_ | j | j)
    · exact ha.toCompatible
    · exact cd j
    · exact polar_compatible hA (cd j) (fd j)
  · intro i
    rw [prod]
    exact (ha.stable i).mul_le (prod_le_toSubmodule fun _ _ ↦ mul_polar_le)
  · intro i R _ hle hu
    obtain ⟨S, _, h, hd⟩ := exists_localizationOf_dominatedBy hle
    have hus : UnitSpan S (a i) := hd.of_unitSpan (fun _ hx ↦ h.le (ha.le i hx)) hu
    have := h.essFiniteType
    have := factorial_of_formallySmooth k S (hs i S h hus)
    rw [prod]
    exact hu.mul (UnitSpan.prod fun j _ ↦ (unitSpan_pair h (hvf j i) (hv1 j)).extend hd.le)

end OAI.AlgebraicGeometry.Resolution.Atlas
end
-- <<< OAI.AlgebraicGeometry.Resolution.Atlas.PolarIdeals


-- >>> OAI.RingTheory.LogValuation.Basic
section
/-!
# Logarithmic valuations

A wrapper for Mathlib valuations with values in a linearly ordered additive group
adjoined a **bottom** element. Larger values mean larger norms.

* Use `v x : WithBot Γ` in estimates with possibly-zero elements.
* For nonzero elements prefer `v.value x : Γ` (zero if `v x = ⊥`).
* `[v.Faithful]`: kernel zero.
* `[v.Trivial k]`: trivial on coefficient field.
* `v.map` postcomposes with an ordered hom.
* `v.comap` precomposes with a ring hom.
* `v.toValuation` gives access to Mathlib's multiplicative API.
-/

section

namespace OAI.RingTheory

open WithZero

noncomputable section

variable {A B C k Γ Δ Ω : Type*}
  [CommRing A] [CommRing B] [CommRing C] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  [AddCommGroup Ω] [LinearOrder Ω] [IsOrderedAddMonoid Ω]

/-- A valuation written additively like a logarithm of the absolute value. -/
structure LogValuation (A Γ : Type*) [CommRing A] [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] where
  toFun : A → WithBot Γ
  map_zero' : toFun 0 = ⊥
  map_one' : toFun 1 = 0
  map_mul' : ∀ x y, toFun (x * y) = toFun x + toFun y
  map_add' : ∀ x y, toFun (x + y) ≤ max (toFun x) (toFun y)

namespace LogValuation

instance : FunLike (LogValuation A Γ) A (WithBot Γ) where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

variable (v : LogValuation A Γ) {x y : A} {g : Γ} {b : WithBot Γ}


theorem ext {v w : LogValuation A Γ} : (∀ x, v x = w x) → v = w := DFunLike.ext _ _

@[simp] theorem toFun_eq_coe : v.toFun = v := rfl
@[simp] theorem coe_mk (f : A → WithBot Γ) (h i j l) :
    ⇑(mk f h i j l) = f := rfl

instance : PartialOrder (LogValuation A Γ) := .lift (⇑) DFunLike.coe_injective

theorem le_def {v w : LogValuation A Γ} : v ≤ w ↔ ∀ x, v x ≤ w x := Iff.rfl

@[simp] protected theorem map_zero : v 0 = ⊥ := v.map_zero'
@[simp] protected theorem map_one : v 1 = 0 := v.map_one'
@[simp] protected theorem map_mul (x y) : v (x * y) = v x + v y := v.map_mul' x y
protected theorem map_add (x y) : v (x + y) ≤ max (v x) (v y) := v.map_add' x y

/-- Trivial kernel. -/
class Faithful : Prop where
  eq_bot_iff' {x : A} : v x = ⊥ ↔ x = 0

/-- Unit norm on nonzero base scalars. -/
class Trivial (k : Type*) [Field k] [Algebra k A] : Prop where
  eq_zero' (c : k) : c ≠ 0 → v (algebraMap k A c) = 0

/-- Value in the ordered group, zero for kernel elements. -/
def value (x : A) : Γ := (v x).unbotD 0

/-- Write the valuation multiplicatively to leverage Mathlib's `Valuation` API. -/
def toValuation : Valuation A Γᵐ⁰ where
  toFun := v
  map_one' := v.map_one
  map_zero' := v.map_zero
  map_mul' := v.map_mul
  map_add_le_max' := v.map_add

def ofValuation (w : Valuation A Γᵐ⁰) : LogValuation A Γ where
  toFun := w
  map_zero' := w.map_zero
  map_one' := w.map_one
  map_mul' := w.map_mul
  map_add' := w.map_add

@[simp] theorem of_toValuation : ofValuation v.toValuation = v := rfl
@[simp] theorem to_ofValuation (w : Valuation A Γᵐ⁰) : (ofValuation w).toValuation = w := rfl

/-- Precompose with ring homomorphism. -/
def comap (f : B →+* A) : LogValuation B Γ where
  toFun := fun x => v (f x)
  map_zero' := by rw [map_zero, v.map_zero]
  map_one' := by rw [map_one, v.map_one]
  map_mul' x y := by rw [map_mul, v.map_mul]
  map_add' x y := by rw [map_add]; exact v.map_add _ _

@[simp] theorem comap_apply (f : B →+* A) (x : B) : (v.comap f) x = v (f x) := rfl

/-- Change log-value group functorially; includes coarsening. -/
def map (f : Γ →+o Δ) : LogValuation A Δ where
  toFun := fun x => WithBot.map f (v x)
  map_zero' := by rw [v.map_zero, WithBot.map_bot]
  map_one' := by rw [v.map_one, WithBot.map_zero, map_zero, WithBot.coe_zero]
  map_mul' x y := by rw [v.map_mul, WithBot.map_add]
  map_add' x y := by
    have h := (OrderHomClass.monotone f).withBot_map
    exact (h (v.map_add x y)).trans_eq (h.map_max)

@[simp] theorem map_apply (f : Γ →+o Δ) (x : A) : v.map f x = WithBot.map f (v x) := rfl

/-! ## Basic rules -/

@[simp] theorem eq_bot_iff [v.Faithful] : v x = ⊥ ↔ x = 0 := Faithful.eq_bot_iff'

theorem ne_bot_iff [v.Faithful] : v x ≠ ⊥ ↔ x ≠ 0 := v.eq_bot_iff.not

theorem ne_bot [v.Faithful] (h : x ≠ 0) : v x ≠ ⊥ := v.ne_bot_iff.mpr h

/-- Elements of log value zero are nonzero, even when the valuation has a kernel. -/
theorem ne_zero_of_apply_eq_zero (h : v x = 0) : x ≠ 0 := by
  rintro rfl
  exact WithBot.coe_ne_bot (h.symm.trans v.map_zero)

theorem ne_bot_of_isUnit (h : IsUnit x) : v x ≠ ⊥ :=
  (h.map v.toValuation).ne_zero

instance (w : LogValuation k Γ) : w.Faithful where
  eq_bot_iff' := w.toValuation.zero_iff

@[simp] protected theorem map_neg (x : A) : v (-x) = v x := v.toValuation.map_neg _

protected theorem map_sub (x y : A) : v (x - y) ≤ max (v x) (v y) :=
  v.toValuation.map_sub _ _

theorem map_sub_swap (x y : A) : v (x - y) = v (y - x) := v.toValuation.map_sub_swap _ _

theorem map_add_le (hx : v x ≤ b) (hy : v y ≤ b) : v (x + y) ≤ b :=
  v.toValuation.map_add_le hx hy

theorem map_add_lt (hx : v x < b) (hy : v y < b) : v (x + y) < b :=
  v.toValuation.map_add_lt hx hy

theorem map_sub_le (hx : v x ≤ b) (hy : v y ≤ b) : v (x - y) ≤ b :=
  v.toValuation.map_sub_le hx hy

theorem map_sub_lt (hx : v x < b) (hy : v y < b) : v (x - y) < b :=
  v.toValuation.map_sub_lt hx hy

theorem map_add_eq_of_lt_right (h : v x < v y) : v (x + y) = v y :=
  v.toValuation.map_add_eq_of_lt_right h

theorem map_add_eq_of_lt_left (h : v y < v x) : v (x + y) = v x :=
  v.toValuation.map_add_eq_of_lt_left h

theorem map_sub_eq_of_lt_right (h : v x < v y) : v (x - y) = v y :=
  v.toValuation.map_sub_eq_of_lt_right h

theorem map_sub_eq_of_lt_left (h : v y < v x) : v (x - y) = v x :=
  v.toValuation.map_sub_eq_of_lt_left h

theorem map_add_of_distinct_val (h : v x ≠ v y) : v (x + y) = max (v x) (v y) :=
  v.toValuation.map_add_of_distinct_val h

theorem map_eq_of_sub_lt (h : v (y - x) < v x) : v y = v x :=
  v.toValuation.map_eq_of_sub_lt h

@[simp] protected theorem map_pow (x : A) (n : ℕ) : v (x ^ n) = n • v x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, succ_nsmul, v.map_mul, ih]

section
variable {ι : Type*} {s : Finset ι} {f : ι → A}

theorem map_sum_le (h : ∀ i ∈ s, v (f i) ≤ b) : v (∑ i ∈ s, f i) ≤ b :=
  v.toValuation.map_sum_le h

theorem map_sum_lt (hb : b ≠ ⊥) (h : ∀ i ∈ s, v (f i) < b) : v (∑ i ∈ s, f i) < b :=
  v.toValuation.map_sum_lt hb h

theorem map_sum_eq_of_lt {j : ι} (hj : j ∈ s) (h : ∀ i ∈ s, i ≠ j → v (f i) < v (f j)) :
    v (∑ i ∈ s, f i) = v (f j) := by
  classical
  refine v.toValuation.map_sum_eq_of_lt hj fun i hi => ?_
  obtain ⟨hi, hj⟩ := Finset.mem_sdiff.mp hi
  exact h i hi (by simpa using hj)

protected theorem map_prod (f : ι → A) (s : Finset ι) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on <;> simp [*]

end

/-! ## Group-valued interface -/

/-- Rewrite a nonzero input's value as an expression in the ordered group.
Use `v.eq_value` when `v` has faithful values and a nonzero proof is available. -/
theorem eq_value_of_ne_bot (h : v x ≠ ⊥) : v x = v.value x := by
  unfold value
  generalize v x = y at *
  cases y <;> simp_all

theorem eq_value [v.Faithful] (h : x ≠ 0) : v x = v.value x :=
  v.eq_value_of_ne_bot (v.ne_bot h)

theorem le_value (x : A) : v x ≤ v.value x := by
  by_cases h : v x = ⊥
  · rw [h]; exact bot_le
  exact (v.eq_value_of_ne_bot h).le

theorem value_eq (h : v x = g) : v.value x = g := by
  unfold value
  rw [h]
  exact WithBot.unbotD_coe _ _

@[simp] theorem value_zero : v.value 0 = 0 := by simp [value]
@[simp] theorem value_one : v.value 1 = 0 := v.value_eq v.map_one
@[simp] theorem value_neg (x : A) : v.value (-x) = v.value x := by simp [value]

theorem value_mul_of_ne_bot (hx : v x ≠ ⊥) (hy : v y ≠ ⊥) :
    v.value (x * y) = v.value x + v.value y :=
  v.value_eq (by rw [v.map_mul, v.eq_value_of_ne_bot hx, v.eq_value_of_ne_bot hy,
                      WithBot.coe_add])

theorem value_mul [v.Faithful] (hx : x ≠ 0) (hy : y ≠ 0) :
    v.value (x * y) = v.value x + v.value y :=
  v.value_mul_of_ne_bot (v.ne_bot hx) (v.ne_bot hy)

theorem value_eq_log (x : A) : v.value x = (v.toValuation x).log := rfl

@[simp] theorem value_pow (x : A) (n : ℕ) : v.value (x ^ n) = n • v.value x := by
  rw [v.value_eq_log, v.value_eq_log, map_pow, WithZero.log_pow]

section
variable (w : LogValuation k Γ) {a c : k}

@[simp] theorem value_inv (a : k) : w.value (a⁻¹) = -w.value a := by
  rw [w.value_eq_log, w.value_eq_log, map_inv₀, WithZero.log_inv]

theorem value_div (ha : a ≠ 0) (hc : c ≠ 0) : w.value (a / c) = w.value a - w.value c := by
  rw [div_eq_mul_inv, w.value_mul ha (inv_ne_zero hc), value_inv, sub_eq_add_neg]

@[simp] theorem value_zpow (a : k) (n : ℤ) : w.value (a ^ n) = n • w.value a := by
  rw [w.value_eq_log, w.value_eq_log, map_zpow₀, WithZero.log_zpow]

protected theorem map_inv (ha : a ≠ 0) : w (a⁻¹) = ↑(-w.value a) := by
  rw [w.eq_value (inv_ne_zero ha), value_inv]

protected theorem map_div (a : k) (hc : c ≠ 0) :
    w (a / c) = w a + ↑(-w.value c) := by
  rw [div_eq_mul_inv, w.map_mul, w.map_inv hc]

end

/-! ## Scalar field, functoriality, and order -/

section
variable [Algebra k A] [v.Trivial k]

protected theorem trivial {c : k} (hc : c ≠ 0) : v (algebraMap k A c) = 0 :=
  Trivial.eq_zero' _ hc

theorem trivial_le (c : k) : v (algebraMap k A c) ≤ 0 := by
  by_cases hc : c = 0
  · simp [hc]
  rw [v.trivial hc]

@[simp] theorem value_algebraMap (c : k) : v.value (algebraMap k A c) = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  exact v.value_eq (v.trivial hc)

protected theorem map_smul {c : k} (hc : c ≠ 0) (x : A) : v (c • x) = v x := by
  rw [Algebra.smul_def, v.map_mul, v.trivial hc, zero_add]

protected theorem map_smul_le (c : k) (x : A) : v (c • x) ≤ v x := by
  by_cases hc : c = 0
  · simp [hc]
  rw [v.map_smul hc]

end

@[simp] theorem comap_id : v.comap (.id A) = v := rfl

theorem comap_comap (f : B →+* A) (g : C →+* B) :
    (v.comap f).comap g = v.comap (f.comp g) := rfl

@[simp] theorem comap_value (f : B →+* A) (x : B) : (v.comap f).value x = v.value (f x) := rfl

theorem faithful_comap [v.Faithful] (f : B →+* A) (hf : Function.Injective f) :
    (v.comap f).Faithful where
  eq_bot_iff' := v.eq_bot_iff.trans (map_eq_zero_iff f hf)

theorem trivial_comap (k : Type*) [Field k] [Algebra k A] [Algebra k B] [v.Trivial k]
    (f : B →+* A) (hf : ∀ c, f (algebraMap k B c) = algebraMap k A c) :
    (v.comap f).Trivial k where
  eq_zero' c hc := by rw [comap_apply, hf, v.trivial hc]

instance [Algebra k A] [Algebra k B] [Algebra B A] [IsScalarTower k B A] [v.Trivial k] :
    (v.comap (algebraMap B A)).Trivial k :=
  v.trivial_comap k _ (fun c => (IsScalarTower.algebraMap_apply k B A c).symm)

theorem comap_mono (f : B →+* A) : Monotone (fun v : LogValuation A Γ => v.comap f) :=
  fun _ _ h x => h (f x)

@[simp] theorem map_id : v.map (.id Γ) = v := by
  apply LogValuation.ext; intro x
  simp

theorem map_map (f : Γ →+o Δ) (g : Δ →+o Ω) :
    (v.map f).map g = v.map (g.comp f) := by
  apply LogValuation.ext; intro x
  exact WithBot.map_map _ _ _

@[simp] theorem map_value (f : Γ →+o Δ) (x : A) : (v.map f).value x = f (v.value x) := by
  simp only [value, map_apply]
  cases v x <;> simp

instance [v.Faithful] (f : Γ →+o Δ) : (v.map f).Faithful where
  eq_bot_iff' := WithBot.map_eq_bot_iff.trans v.eq_bot_iff

instance [Algebra k A] [v.Trivial k] (f : Γ →+o Δ) : (v.map f).Trivial k where
  eq_zero' c hc := by simp [v.trivial hc]

theorem map_mono (f : Γ →+o Δ) : Monotone (fun v : LogValuation A Γ => v.map f) :=
  fun _ _ h x => (OrderHomClass.monotone f).withBot_map (h x)

theorem map_comap (f : Γ →+o Δ) (g : B →+* A) :
    (v.map f).comap g = (v.comap g).map f := rfl

theorem value_le_of_le {v w : LogValuation A Γ} (h : v ≤ w) (hx : v x ≠ ⊥) :
    v.value x ≤ w.value x :=
  WithBot.coe_le_coe.mp ((v.eq_value_of_ne_bot hx).symm.le.trans ((h x).trans (w.le_value x)))

theorem faithful_of_le {v w : LogValuation A Γ} [v.Faithful] (h : v ≤ w) : w.Faithful where
  eq_bot_iff' := ⟨fun hx => v.eq_bot_iff.mp (bot_unique ((h _).trans hx.le)), by
    rintro rfl; exact w.map_zero⟩

end LogValuation

end

namespace LogValuation

/-! ### Comparison of finite values

For faithful valuations, inequalities between finite values yield inequalities
in the ordered group with bottom, even when both inputs are zero.
-/

variable {A Γ k : Type*} [CommRing A] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Lift a log valuation along an embedding of value groups. -/
theorem exists_of_mem_range {Δ : Type*} [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
    {f : Γ →+o Δ} (hf : StrictMono f) (w : LogValuation A Δ)
    (h : ∀ x, w.value x ∈ Set.range f) :
    ∃ v : LogValuation A Γ, v.map f = w := by
  have hm := hf.withBot_map
  have H (x : A) : ∃ a, WithBot.map f a = w x := by
    by_cases hx : w x = ⊥
    · exact ⟨⊥, hx.symm⟩
    obtain ⟨a, ha⟩ := h x
    exact ⟨a, by rw [WithBot.map_coe, ha, ← w.eq_value_of_ne_bot hx]⟩
  choose u hu using H
  refine ⟨⟨u, ?_, ?_, ?_, ?_⟩, ext (fun x => hu x)⟩
  · apply hm.injective
    rw [hu, w.map_zero, WithBot.map_bot]
  · apply hm.injective
    rw [hu, w.map_one, WithBot.map_zero, map_zero, WithBot.coe_zero]
  · intro x y
    apply hm.injective
    rw [hu, w.map_mul, WithBot.map_add, hu, hu]
  · intro x y
    apply hm.le_iff_le.mp
    rw [hu, hm.monotone.map_max, hu, hu]
    exact w.map_add x y

theorem value_eq_of_eq {B : Type*} [CommRing B] {v : LogValuation A Γ} {w : LogValuation B Γ}
    {x : A} {y : B} (h : v x = w y) : v.value x = w.value y :=
  congrArg (WithBot.unbotD 0) h

variable (v w : LogValuation A Γ) {x : A} {c : Γ}

theorem value_prod_of_ne_bot {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, v (f i) ≠ ⊥) :
    v.value (∏ i ∈ s, f i) = ∑ i ∈ s, v.value (f i) :=
  v.value_eq (by
    rw [v.map_prod, WithBot.coe_sum]
    exact Finset.sum_congr rfl fun i hi => v.eq_value_of_ne_bot (h i hi))

theorem value_smul [Algebra k A] [v.Trivial k] {c : k} (hc : c ≠ 0) (x : A) :
    v.value (c • x) = v.value x :=
  value_eq_of_eq (v.map_smul hc x)

theorem value_nonpos_iff : v.value x ≤ 0 ↔ v x ≤ 0 := by
  unfold value
  cases v x <;> simp

theorem value_pos_iff : 0 < v.value x ↔ 0 < v x := by
  rw [← not_le, value_nonpos_iff, not_le]

variable [v.Faithful] [w.Faithful]

theorem value_prod {ι : Type*} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, f i ≠ 0) :
    v.value (∏ i ∈ s, f i) = ∑ i ∈ s, v.value (f i) :=
  v.value_prod_of_ne_bot fun _ hi => v.ne_bot (h _ hi)

theorem value_le_value_add_iff (hc : 0 ≤ c) :
    v.value x ≤ w.value x + c ↔ v x ≤ w x + ↑c := by
  by_cases hx : x = 0
  · simp [hx, hc]
  rw [v.eq_value hx, w.eq_value hx, ← WithBot.coe_add, WithBot.coe_le_coe]

theorem value_le_value_iff (x : A) : v.value x ≤ w.value x ↔ v x ≤ w x := by
  simpa using v.value_le_value_add_iff w (x := x) le_rfl

theorem value_lt_value_iff (x : A) : v.value x < w.value x ↔ v x < w x := by
  rw [← not_le, value_le_value_iff, not_le]

theorem value_eq_value_iff (x : A) : v.value x = w.value x ↔ v x = w x := by
  rw [le_antisymm_iff, value_le_value_iff, value_le_value_iff, ← le_antisymm_iff]

end LogValuation

end OAI.RingTheory
end
-- <<< OAI.RingTheory.LogValuation.Basic


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.LaurentMonomial
section
/-!
# Evaluating Laurent monomials
-/

open OAI.RingTheory

section

namespace OAI.AlgebraicGeometry.Resolution.Graded

variable {I J K : Type*} [Fintype I] [Field K]

open Cox

/-- A Laurent monomial. -/
def laurentMonomial (z : I → K) (a : I → ℤ) : K := ∏ i, z i ^ a i

lemma laurentMonomial_ne_zero {z : I → K} (hz : ∀ i, z i ≠ 0) (a : I → ℤ) :
    laurentMonomial z a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hz i)

lemma laurentMonomial_zero (z : I → K) : laurentMonomial z 0 = 1 := by simp [laurentMonomial]

lemma laurentMonomial_add {z : I → K} (hz : ∀ i, z i ≠ 0) (a b : I → ℤ) :
    laurentMonomial z (a + b) = laurentMonomial z a * laurentMonomial z b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add₀ (hz _), Finset.prod_mul_distrib]

lemma laurentMonomial_sub {z : I → K} (hz : ∀ i, z i ≠ 0) (a b : I → ℤ) :
    laurentMonomial z (a - b) = laurentMonomial z a / laurentMonomial z b := by
  rw [eq_div_iff (laurentMonomial_ne_zero hz _), ← laurentMonomial_add hz, sub_add_cancel]

lemma laurentMonomial_smul (z : I → K) (m : ℤ) (a : I → ℤ) :
    laurentMonomial z (m • a) = (laurentMonomial z a) ^ m := by
  simp [laurentMonomial, zpow_mul', Finset.prod_zpow]

lemma laurentMonomial_unit (z : I → K) (i : I) : laurentMonomial z (unit i) = z i := by
  classical
  simp [laurentMonomial, unit_apply, pow_ite]

lemma laurentMonomial_sum {z : I → K} (hz : ∀ i, z i ≠ 0) (s : Finset J) (a : J → I → ℤ) :
    laurentMonomial z (∑ j ∈ s, a j) = ∏ j ∈ s, laurentMonomial z (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero]
  | insert j s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, laurentMonomial_add hz, ih]

lemma laurentMonomial_dot [Fintype J] {z : I → K} (hz : ∀ i, z i ≠ 0) (a : J → ℤ)
    (b : J → I → ℤ) :
    laurentMonomial z (dot a b) = laurentMonomial (fun j => laurentMonomial z (b j)) a := by
  rw [dot, laurentMonomial_sum hz]
  exact Finset.prod_congr rfl fun _ _ => laurentMonomial_smul ..

lemma map_laurentMonomial {L F : Type*} [Field L] [FunLike F K L] [MonoidWithZeroHomClass F K L]
    (f : F) (z : I → K) (a : I → ℤ) :
    f (laurentMonomial z a) = laurentMonomial (fun i => f (z i)) a := by simp [laurentMonomial]

/-- A log valuation converts the value of a Laurent monomial into a linear
combination of the coordinate values. -/
lemma value_laurentMonomial {Γ : Type*}
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : LogValuation K Γ) {z : I → K} (hz : ∀ i, z i ≠ 0) (a : I → ℤ) :
    v.value (laurentMonomial z a) = dot a (fun i => v.value (z i)) := by
  apply v.value_eq
  rw [laurentMonomial, v.map_prod, dot, ← WithBot.coe_addHom, map_sum, WithBot.coe_addHom]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [v.eq_value (zpow_ne_zero _ (hz i)), v.value_zpow]

end OAI.AlgebraicGeometry.Resolution.Graded
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.LaurentMonomial


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Center.CharacterLift
section
/-!
# Character lifts and invariant monomials

A finite tuple of nonzero functions carries degrees in a character lattice. A character
lift assigns to each lattice vector a Laurent monomial of that degree in the active
entries, additively on exponents. Dividing each entry by the lift of its degree produces
an invariant monomial.

In a saturated local ring these monomials are units exactly at the active indices.
Together with inverses of those units, they generate every invariant monomial with
denominators confined to active coordinates.
-/

open OAI.RingTheory

section

namespace OAI.AlgebraicGeometry.Resolution.Graded.Center

noncomputable section

open Cox

variable {K J T : Type*}

lemma zpow_mem_of_nonneg [Field K] {k : Type*} [Field k] [Algebra k K]
    {R : Subalgebra k K} {x : K} {n : ℤ} (hx : x ∈ R) (hn : 0 ≤ n) : x ^ n ∈ R := by
  rw [← Int.toNat_of_nonneg hn, zpow_natCast]
  exact R.pow_mem hx _

lemma zpow_mem_of_inv_mem [Field K] {k : Type*} [Field k] [Algebra k K]
    {R : Subalgebra k K} {x : K} {n : ℤ} (hx : x ∈ R)
    (hxi : n < 0 → x⁻¹ ∈ R) : x ^ n ∈ R := by
  rcases le_or_gt 0 n with hn | hn
  · exact zpow_mem_of_nonneg hx hn
  · rw [← neg_neg n, zpow_neg, ← inv_zpow]
    exact zpow_mem_of_nonneg (hxi hn) (by omega)

/-- Exponents supported on `s`. -/
def SupportedOn (a : J → ℤ) (s : Set J) : Prop := ∀ j ∉ s, a j = 0

/-- Admissible exponents are nonnegative away from the active set. -/
def Admissible (a : J → ℤ) (s : Set J) : Prop := ∀ j ∉ s, 0 ≤ a j

lemma unit_supported {s : Set J} {j : J} (h : j ∈ s) : SupportedOn (unit j) s :=
  fun _ hi => unit_of_ne (fun hij => hi (hij.symm ▸ h))

lemma SupportedOn.admissible {s : Set J} {a : J → ℤ} (h : SupportedOn a s) :
    Admissible a s :=
  fun j hj => (h j hj).ge

lemma SupportedOn.neg {s : Set J} {a : J → ℤ} (h : SupportedOn a s) :
    SupportedOn (-a) s := by
  intro j hj
  rw [Pi.neg_apply, h j hj, neg_zero]

/-- Nonzero functions labelled by their characters, including the auxiliary units. -/
structure Coordinates (K J T : Type*) [Field K] where
  coord : J → K
  ne_zero : ∀ j, coord j ≠ 0
  degree : J → T → ℤ

variable [Field K] [Fintype J] [Fintype T]

namespace Coordinates

variable (F : Coordinates K J T)

def monomial (a : J → ℤ) : K := laurentMonomial F.coord a

/-- Character of an exponent. -/
def weight (a : J → ℤ) : T → ℤ := dot a F.degree

/-- Concretely a character lift records a representative for each basis character. -/
structure CharacterLift (s : Set J) where
  basisLift : T → J → ℤ
  supported : ∀ t, SupportedOn (basisLift t) s
  weight_basisLift : ∀ t, F.weight (basisLift t) = unit t

variable {k : Type*} [Field k] [Algebra k K]

/-- Local saturation by weight-zero monomials. -/
structure Saturated (s : Set J) (R : Subalgebra k K) : Prop where
  mem : ∀ a, Admissible a s → F.weight a = 0 → F.monomial a ∈ R
  inv : ∀ a, Admissible a s → F.weight a = 0 → (F.monomial a)⁻¹ ∈ R → SupportedOn a s
  generates : ∀ U : Subalgebra k K, U ≤ R → (∀ x ∈ U, x⁻¹ ∈ R → x⁻¹ ∈ U) →
    (∀ a, Admissible a s → F.weight a = 0 → F.monomial a ∈ U) → R ≤ U

/-- Every coordinate is a linear combination of monomials of the same character,
with exponents divisible by `p` off `P` and denominators confined to `s`. -/
def CartierExpansion (k : Type*) [Field k] [Algebra k K] (p : ℕ) (s P : Set J) : Prop :=
  ∀ j, F.coord j ∈ Submodule.span k {y | ∃ a, Admissible a s ∧ F.weight a = F.degree j ∧
    (∀ i ∉ P, (p : ℤ) ∣ a i) ∧ y = F.monomial a}

variable {F} {s : Set J}

namespace CharacterLift

variable (g : F.CharacterLift s)

def lift (c : T → ℤ) : J → ℤ := dot c g.basisLift

/-- Normalized exponent for an entry. -/
def exponent (j : J) : J → ℤ := unit j - g.lift (F.degree j)

def invariant (j : J) : K := F.monomial (g.exponent j)

def Generates (p : ℕ) (R : Subalgebra k K) (Q : Set J) : Prop :=
  ∀ U : Subalgebra k K, U ≤ R → (∀ x ∈ R, x ^ p ∈ U) →
    (∀ j ∈ Q, g.invariant j ∈ U) → R ≤ U

end CharacterLift

section

omit [Fintype T]

variable (F)

lemma weight_zero : F.weight 0 = 0 := zero_dot _

lemma weight_add (a b : J → ℤ) : F.weight (a + b) = F.weight a + F.weight b := add_dot ..

lemma weight_neg (a : J → ℤ) : F.weight (-a) = -(F.weight a) :=
  map_neg (dotHom F.degree) a

lemma weight_sub (a b : J → ℤ) : F.weight (a - b) = F.weight a - F.weight b :=
  sub_dot ..

lemma weight_smul (n : ℤ) (a : J → ℤ) : F.weight (n • a) = n • F.weight a :=
  smul_dot ..

lemma weight_unit (j : J) : F.weight (unit j) = F.degree j := unit_dot ..

lemma weight_apply (a : J → ℤ) (t : T) : F.weight a t = ∑ j, a j * F.degree j t := by
  rw [weight, dot_apply, dot]
  simp only [smul_eq_mul]

lemma monomial_ne_zero (a : J → ℤ) : F.monomial a ≠ 0 := laurentMonomial_ne_zero F.ne_zero a

lemma monomial_zero : F.monomial 0 = 1 := laurentMonomial_zero _

lemma monomial_add (a b : J → ℤ) : F.monomial (a + b) = F.monomial a * F.monomial b :=
  laurentMonomial_add F.ne_zero a b

lemma monomial_sub (a b : J → ℤ) : F.monomial (a - b) = F.monomial a / F.monomial b :=
  laurentMonomial_sub F.ne_zero a b

lemma monomial_neg (a : J → ℤ) : F.monomial (-a) = (F.monomial a)⁻¹ := by
  rw [← zero_sub a, monomial_sub, monomial_zero, one_div]

lemma monomial_smul (n : ℤ) (a : J → ℤ) : F.monomial (n • a) = F.monomial a ^ n :=
  laurentMonomial_smul _ n a

lemma monomial_unit (j : J) : F.monomial (unit j) = F.coord j := laurentMonomial_unit _ j

variable {F}

lemma Saturated.inv_mem_iff {R : Subalgebra k K} (h : F.Saturated s R) {a : J → ℤ}
    (ha : Admissible a s) (hw : F.weight a = 0) :
    (F.monomial a)⁻¹ ∈ R ↔ SupportedOn a s := by
  refine ⟨h.inv a ha hw, fun hs => ?_⟩
  rw [← monomial_neg]
  exact h.mem _ hs.neg.admissible (by rw [weight_neg, hw, neg_zero])

end

namespace CharacterLift

variable (g : F.CharacterLift s)

lemma lift_zero : g.lift 0 = 0 := zero_dot _

lemma lift_supported (c : T → ℤ) : SupportedOn (g.lift c) s := by
  intro j hj
  rw [lift, dot_apply]
  rw [show (fun i => g.basisLift i j) = 0 from funext (fun i => g.supported i j hj), dot_zero]

lemma weight_lift (c : T → ℤ) : F.weight (g.lift c) = c := by
  rw [lift, weight, dot_assoc, show (fun t => dot (g.basisLift t) F.degree) = unit from
    funext g.weight_basisLift, dot_units]

lemma exponent_apply (j : J) {i : J} (hi : i ∉ s) : g.exponent j i = unit j i := by
  rw [exponent, Pi.sub_apply, g.lift_supported _ i hi, sub_zero]

lemma exponent_admissible (j : J) : Admissible (g.exponent j) s := by
  intro i hi
  rw [g.exponent_apply j hi]
  exact unit_nonneg j i

lemma exponent_supported_iff (j : J) : SupportedOn (g.exponent j) s ↔ j ∈ s := by
  constructor
  · intro h
    by_contra hj
    have := h j hj
    rw [g.exponent_apply j hj, unit_self] at this
    exact one_ne_zero this
  · intro hj i hi
    rw [g.exponent_apply j hi, unit_supported hj i hi]

lemma weight_exponent (j : J) : F.weight (g.exponent j) = 0 := by
  rw [exponent, weight_sub, weight_unit, weight_lift, sub_self]

lemma invariant_eq (j : J) : g.invariant j = F.coord j / F.monomial (g.lift (F.degree j)) := by
  rw [invariant, exponent, monomial_sub, monomial_unit]

lemma invariant_ne_zero (j : J) : g.invariant j ≠ 0 := F.monomial_ne_zero _

lemma prod_invariant (a : J → ℤ) :
    ∏ j, g.invariant j ^ a j = F.monomial a / F.monomial (g.lift (F.weight a)) := by
  simp only [invariant_eq, div_zpow, Finset.prod_div_distrib]
  unfold weight lift monomial
  rw [dot_assoc, laurentMonomial_dot F.ne_zero]
  rfl

lemma monomial_eq_prod {a : J → ℤ} (h : F.weight a = 0) :
    F.monomial a = ∏ j, g.invariant j ^ a j := by
  rw [prod_invariant, h, lift_zero, monomial_zero, div_one]

variable {R : Subalgebra k K}

lemma invariant_mem (h : F.Saturated s R) (j : J) : g.invariant j ∈ R :=
  h.mem _ (g.exponent_admissible j) (g.weight_exponent j)

lemma inv_invariant_mem_iff (h : F.Saturated s R) (j : J) : (g.invariant j)⁻¹ ∈ R ↔ j ∈ s :=
  (h.inv_mem_iff (g.exponent_admissible j) (g.weight_exponent j)).trans (g.exponent_supported_iff j)

end CharacterLift

end Coordinates

end

end OAI.AlgebraicGeometry.Resolution.Graded.Center
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Center.CharacterLift


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Center.FrobeniusGenerators
section
/-!
# Generators over the Frobenius image

A Cartier expansion uses exponents divisible by the characteristic `p` outside a
small index set `P`. To reduce the number of generators over the Frobenius image,
first express every character using active exponents supported modulo `p` on `P`.
For an active entry, divide its expansion by the entry. Some resulting monomial is
a unit and thus uses only active coordinates. Active characters span the lattice.

Choose a minimal subset `B` of the active indices in `P` that still suffices modulo
`p`. Its size is at least the lattice rank. Minimality forces any representation of
zero supported modulo `p` on `B` to vanish modulo `p`.

Use the resulting representations of the basis characters to normalize the generators.
For indices in `B` the normalized generators are already `p`-th powers. Those in
`P \ B` suffice to generate the local ring over its `p`-th powers.
-/

open OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Graded.Center.Coordinates

open Cox

variable {k K J T : Type*} [Field k] [Field K] [Algebra k K]
variable [Fintype J] [Fintype T]
variable {F : Coordinates K J T} {s P : Set J} {p : ℕ} {R : Subalgebra k K}

omit [Fintype T] in
private lemma cert_scale (hcert : F.CartierExpansion k p s P)
    (M : Submodule k K) (j : J) (b : J → ℤ)
    (h : ∀ a, Admissible a s → F.weight a = F.degree j →
      (∀ i ∉ P, (p : ℤ) ∣ a i) → F.monomial (a - b) ∈ M) :
    F.coord j / F.monomial b ∈ M := by
  refine Submodule.span_induction (p := fun y _ => y / F.monomial b ∈ M) ?_ ?_ ?_ ?_ (hcert j)
  · rintro _ ⟨a, ha, hw, hd, rfl⟩
    rw [← monomial_sub]
    exact h a ha hw hd
  · rw [zero_div]
    exact M.zero_mem
  · intro _ _ _ _ hx hy
    rw [add_div]
    exact M.add_mem hx hy
  · intro c _ _ hx
    rw [smul_div_assoc]
    exact M.smul_mem c hx

-- Each active character can be realised using only active indices (mod p on exponents).
omit [Fintype T] in
private lemma active_rep [IsLocalRing R] (hsat : F.Saturated s R)
    (hcert : F.CartierExpansion k p s P)
    {j : J} (hj : j ∈ s) :
    ∃ a, SupportedOn a s ∧ F.weight a = F.degree j ∧ ∀ i ∉ P, (p : ℤ) ∣ a i := by
  by_contra hn
  let M : Submodule k K :=
    ((IsLocalRing.maximalIdeal R).restrictScalars k).map R.val.toLinearMap
  have h : (1 : K) ∉ M := by
    rintro ⟨x, hx, he⟩
    have hx' : x = 1 := Subtype.ext he
    exact hx (hx'.symm ▸ isUnit_one)
  apply h
  rw [← div_self (F.ne_zero j)]
  have he : F.coord j / F.coord j = F.coord j / F.monomial (unit j) := by rw [monomial_unit]
  rw [he]
  apply cert_scale hcert
  intro a ha hw hd
  have happ (i : J) (hi : i ∉ s) : (a - unit j) i = a i := by
    rw [Pi.sub_apply, unit_supported hj i hi, sub_zero]
  have ha' : Admissible (a - unit j) s := fun i hi => (happ i hi).symm ▸ ha i hi
  have hw' : F.weight (a - unit j) = 0 := by rw [weight_sub, hw, weight_unit, sub_self]
  refine ⟨⟨_, hsat.mem _ ha' hw'⟩, ?_, rfl⟩
  intro hu
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
  have hinv : (y : K) = (F.monomial (a - unit j))⁻¹ :=
    eq_inv_of_mul_eq_one_right (congrArg Subtype.val hy)
  have hs := hsat.inv _ ha' hw' (hinv ▸ y.property)
  exact hn ⟨a, fun i hi => (happ i hi).symm.trans (hs i hi), hw, hd⟩

/-- Can represent all characters, with exponents supported on B modulo p. -/
private def SpansMod (F : Coordinates K J T) (s : Set J) (p : ℕ) (B : Set J) : Prop :=
  ∀ c, ∃ a, SupportedOn a s ∧ F.weight a = c ∧
    ∀ i ∉ B, (a i : ZMod p) = 0

private lemma spansMod_inter [IsLocalRing R] (hf : F.CharacterLift s)
    (hsat : F.Saturated s R) (hcert : F.CartierExpansion k p s P) :
    SpansMod F s p (P ∩ s) := by
  choose! r hr hw hd using fun j (hj : j ∈ s) => active_rep hsat hcert hj
  intro c
  let a := hf.lift c
  have hw' : F.weight a = c := hf.weight_lift c
  have hs' : SupportedOn a s := hf.lift_supported c
  refine ⟨∑ j, a j • r j, ?_, ?_, ?_⟩
  · intro i hi
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.smul_apply]
    by_cases hj : j ∈ s
    · rw [hr j hj i hi, smul_zero]
    · rw [hs' j hj, zero_smul]
  · change dot (dot a r) F.degree = _
    rw [dot_assoc]
    change dot a (fun j => F.weight (r j)) = _
    refine Eq.trans ?_ hw'
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ s
    · exact congrArg (a j • ·) (hw j hj)
    · rw [hs' j hj, zero_smul, zero_smul]
  · intro i hi
    rw [Finset.sum_apply, Int.cast_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.smul_apply]
    by_cases hj : j ∈ s
    · by_cases hi' : i ∈ s
      · rw [smul_eq_mul, Int.cast_mul,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hd j hj i (fun h => hi ⟨h, hi'⟩)),
          mul_zero]
      · rw [hr j hj i hi', smul_zero, Int.cast_zero]
    · rw [hs' j hj, zero_smul, Int.cast_zero]

variable [Fact p.Prime] {B : Set J}

-- Minimality rules out a weight-zero relation supported on B modulo p.
omit [Fintype T] in
private lemma minimal_zero (hm : Minimal (SpansMod F s p) B)
    {e : J → ℤ} (hs : SupportedOn e s) (hw : F.weight e = 0)
    (hd : ∀ i ∉ B, (e i : ZMod p) = 0) (i : J) :
    (p : ℤ) ∣ e i := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra hi
  have hiB : i ∈ B := by_contra fun h => hi (hd i h)
  have hnot : ¬ SpansMod F s p (B \ {i}) :=
    fun h => (hm.2 h Set.sdiff_subset hiB).2 rfl
  apply hnot
  intro c
  obtain ⟨a, hs', hw', hd'⟩ := hm.1 c
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective ((a i : ZMod p) / (e i : ZMod p))
  refine ⟨a - z • e, ?_, ?_, ?_⟩
  · intro j hj
    rw [Pi.sub_apply, hs' j hj, Pi.smul_apply, hs j hj, smul_zero, sub_zero]
  · rw [weight_sub, hw', weight_smul, hw, smul_zero, sub_zero]
  · intro j hj
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]
    by_cases h : j = i
    · rw [h, hz, div_mul_cancel₀ _ hi, sub_self]
    · have hj' : j ∉ B := fun hj' => hj ⟨hj', h⟩
      rw [hd' j hj', hd j hj', mul_zero, sub_self]

private lemma minimal_lift (hm : Minimal (SpansMod F s p) B) (hB : B ⊆ s) :
    ∃ g : F.CharacterLift s, ∀ j ∈ B, ∀ i, (p : ℤ) ∣ g.exponent j i := by
  choose r hs hw hd using fun t => hm.1 (unit t)
  let g : F.CharacterLift s := ⟨r, hs, hw⟩
  refine ⟨g, fun j hj => minimal_zero hm
    ((g.exponent_supported_iff j).mpr (hB hj)) (g.weight_exponent j) ?_⟩
  intro i hi
  rw [CharacterLift.exponent, Pi.sub_apply, Int.cast_sub, unit_supported hj i hi, Int.cast_zero,
    sub_eq_zero, CharacterLift.lift, dot, Finset.sum_apply, Int.cast_sum]
  refine (Finset.sum_eq_zero fun t _ => ?_).symm
  rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  exact mul_eq_zero_of_right _ (hd t i hi)

private lemma card_le_of_spansMod (hf : SpansMod F s p B) : Fintype.card T ≤ B.ncard := by
  classical
  choose a _ hw hd using fun c : T → ZMod p => hf (fun t => (c t).cast)
  have h : Function.Injective (fun c (i : B) => (a c i : ZMod p)) := by
    intro c c' h
    have hh (i : J) : (a c i : ZMod p) = (a c' i : ZMod p) := by
      by_cases hi : i ∈ B
      · exact congrFun h ⟨i, hi⟩
      · rw [hd c i hi, hd c' i hi]
    have he (c : T → ZMod p) (t : T) : c t = (F.weight (a c) t : ZMod p) := by
      rw [hw]
      exact (ZMod.intCast_zmod_cast _).symm
    funext t
    rw [he c t, he c' t]
    simp only [weight_apply, Int.cast_sum, Int.cast_mul, hh]
  have := Fintype.card_le_of_injective _ h
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card,
    Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at this
  rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

-- In the adjusted gauge, pivot exponents are divisible by p. Pivot values
-- can be omitted when generating over p-th powers.
private lemma generates_sdiff (g : F.CharacterLift s)
    (hsat : F.Saturated s R) (hcert : F.CartierExpansion k p s P)
    (hd : ∀ j ∈ B, ∀ i, (p : ℤ) ∣ g.exponent j i) :
    g.Generates p R (P \ B) := by
  intro U hU hp hQ
  have hpos := (Fact.out : p.Prime).pos
  have inv (x : K) (hx : x ∈ U) (hi : x⁻¹ ∈ R) : x⁻¹ ∈ U := by
    by_cases h : x = 0
    · rw [h, inv_zero]
      exact U.zero_mem
    have := U.mul_mem (hp _ hi) (U.pow_mem hx (p - 1))
    rwa [inv_pow, pow_sub₀ x h hpos, inv_mul_cancel_left₀ (pow_ne_zero _ h), pow_one] at this
  have prod (a : J → ℤ) (ha : Admissible a s)
      (hd : ∀ i, g.invariant i ∈ U ∨ (p : ℤ) ∣ a i) : ∏ i, g.invariant i ^ a i ∈ U := by
    refine U.prod_mem fun i _ => ?_
    have hneg (hi : a i < 0) : (g.invariant i)⁻¹ ∈ R :=
      (g.inv_invariant_mem_iff hsat i).mpr (by_contra fun h => hi.not_ge (ha i h))
    rcases hd i with h | ⟨n, hn⟩
    · exact zpow_mem_of_inv_mem h (fun hi => inv _ h (hneg hi))
    · rw [hn, zpow_mul', zpow_natCast]
      refine hp _ (zpow_mem_of_inv_mem (g.invariant_mem hsat i) fun hi => hneg ?_)
      rw [hn]
      exact mul_neg_of_pos_of_neg (Int.natCast_pos.mpr hpos) hi
  have invariant_mem_of_mem (j) (hj : j ∈ P) : g.invariant j ∈ U := by
    by_cases h : j ∈ B
    · rw [CharacterLift.invariant, g.monomial_eq_prod (g.weight_exponent j)]
      exact prod _ (g.exponent_admissible j) fun i => Or.inr (hd j h i)
    · exact hQ j ⟨hj, h⟩
  have all (j) : g.invariant j ∈ U := by
    rw [g.invariant_eq]
    refine cert_scale hcert U.toSubmodule _ _ ?_
    intro a ha hw hd'
    rw [monomial_sub, ← hw, ← g.prod_invariant]
    refine prod _ ha (fun i => ?_)
    by_cases hi : i ∈ P
    · exact Or.inl (invariant_mem_of_mem i hi)
    · exact Or.inr (hd' i hi)
  refine hsat.generates U hU inv (fun a ha hw => ?_)
  rw [g.monomial_eq_prod hw]
  exact prod _ ha fun i => Or.inl (all i)

/-- Choose a character lift to eliminate at least `|T|` active indices.
Nonactive indices can all be retained (in particular any required
boundary coordinates). -/
theorem exists_frobenius_generators [IsLocalRing R]
    (hfull : F.CharacterLift s) (hsat : F.Saturated s R) (hcert : F.CartierExpansion k p s P) :
    ∃ (g : F.CharacterLift s) (Q : Set J), P \ s ⊆ Q ∧
      Q.ncard + Fintype.card T ≤ P.ncard ∧ g.Generates p R Q := by
  let S : Set (Set J) := {B | SpansMod F s p B ∧ B ⊆ P ∩ s}
  obtain ⟨B, ⟨hf, hB⟩, hm⟩ := S.toFinite.exists_minimal
    ⟨P ∩ s, spansMod_inter hfull hsat hcert, Set.Subset.rfl⟩
  have hm' : Minimal (SpansMod F s p) B :=
    ⟨hf, fun _ hf' hB' => hm ⟨hf', le_trans hB' hB⟩ hB'⟩
  obtain ⟨g, hd⟩ := minimal_lift hm' (hB.trans Set.inter_subset_right)
  refine ⟨g, P \ B, fun _ hi => ⟨hi.1, fun h => hi.2 (hB h).2⟩, ?_, generates_sdiff g hsat hcert hd⟩
  calc
    _ ≤ (P \ B).ncard + B.ncard := Nat.add_le_add_left (card_le_of_spansMod hf) _
    _ = _ := Set.ncard_sdiff_add_ncard_of_subset (hB.trans Set.inter_subset_left)

end OAI.AlgebraicGeometry.Resolution.Graded.Center.Coordinates
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Center.FrobeniusGenerators


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Basic
section
/-!
# Formal motions of a field

A `FormalMotion A` is a power series motion of the field `K` over `k` whose
constant term is the identity and whose Taylor coefficients preserve the
subalgebra `A`. A shift translates a single coordinate and fixes the others.

Given a logarithmic valuation and a cost (the log radius of the parameter),
`FormalMotion.Contracts` bounds the weighted values of all Taylor coefficients
by the value of the argument. In `FormalMotion.StrictlyContracts` the bound
is strict in positive orders for nonzero arguments.
-/

open OAI.RingTheory

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

noncomputable section

variable {k K ι κ Γ Δ : Type*} [Field k] [Field K] [Algebra k K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

open PowerSeries

/-- A series motion preserving a subalgebra. -/
structure FormalMotion (A : Subalgebra k K) where
  series : K →ₐ[k] PowerSeries K
  initial : ∀ x, constantCoeff (series x) = x
  preserves : ∀ j, ∀ ⦃x⦄, x ∈ A → coeff j (series x) ∈ A

variable {A : Subalgebra k K}

namespace FormalMotion

variable (σ : FormalMotion A)

@[simp] theorem initial_apply (x : K) : constantCoeff (σ.series x) = x := σ.initial x


/-- Taylor coefficient operator of order j. -/
def taylor (j : ℕ) : K →ₗ[k] K where
  toFun x := coeff j (σ.series x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' r x := by rw [map_smul, coeff_smul]; rfl

lemma taylor_apply (j : ℕ) (x : K) : σ.taylor j x = coeff j (σ.series x) := rfl

@[simp] lemma taylor_zero (x : K) : σ.taylor 0 x = x := by simp [taylor_apply]

lemma taylor_mem (j : ℕ) {x : K} (hx : x ∈ A) : σ.taylor j x ∈ A :=
  σ.preserves j hx

lemma taylor_mul (j : ℕ) (x y : K) :
    σ.taylor j (x * y) =
      ∑ ab ∈ Finset.antidiagonal j, σ.taylor ab.1 x * σ.taylor ab.2 y := by
  simp only [taylor_apply, map_mul, coeff_mul]

@[simp] lemma taylor_one (j : ℕ) : σ.taylor j 1 = if j = 0 then 1 else 0 := by
  simp [taylor_apply]

lemma series_algebraMap (a : k) :
    σ.series (algebraMap k K a) = C (algebraMap k K a) :=
  (σ.series.commutes a).trans PowerSeries.algebraMap_apply

lemma taylor_algebraMap (j : ℕ) (a : k) :
    σ.taylor j (algebraMap k K a) = if j = 0 then algebraMap k K a else 0 := by
  rw [taylor_apply, series_algebraMap, coeff_C]

/-- The letter shifts coordinate i by d times its parameter and fixes all others. -/
structure IsShift (x : ι → K) (i : ι) (d : K) : Prop where
  move : σ.series (x i) = C (x i) + C d * X
  fix : ∀ j, j ≠ i → σ.series (x j) = C (x j)

namespace IsShift

variable {σ} {x : ι → K} {i : ι} {d : K}

lemma taylor_move (h : σ.IsShift x i d) {j : ℕ} (hj : 0 < j) :
    σ.taylor j (x i) = if j = 1 then d else 0 := by
  simp [taylor_apply, h.move, coeff_C, hj.ne', coeff_X]

lemma taylor_one_move (h : σ.IsShift x i d) : σ.taylor 1 (x i) = d := by
  simpa using h.taylor_move Nat.zero_lt_one

lemma taylor_fix (h : σ.IsShift x i d) {l : ι} (hl : l ≠ i) {j : ℕ} (hj : 0 < j) :
    σ.taylor j (x l) = 0 := by
  rw [taylor_apply, h.fix l hl, coeff_C, ite_eq_right hj.ne']

lemma mem (h : σ.IsShift x i d) (hi : x i ∈ A) : d ∈ A := by
  rw [← h.taylor_one_move]
  exact σ.taylor_mem _ hi

end IsShift

/-! ## Contraction -/

/-- Each Taylor coefficient is non-increasing after adding the parameter cost. -/
def Contracts (m : LogValuation K Γ) (c : Γ) : Prop :=
  ∀ j x, m (σ.taylor j x) + ↑(j • c) ≤ m x

/-- StrictlyContracts decrease at positive orders. -/
def StrictlyContracts (m : LogValuation K Γ) (c : Γ) : Prop :=
  ∀ j, 0 < j → ∀ x, x ≠ 0 → m (σ.taylor j x) + ↑(j • c) < m x

variable {σ} {m : LogValuation K Γ} {c d : Γ}

lemma StrictlyContracts.contracts (h : σ.StrictlyContracts m c) : σ.Contracts m c := by
  intro j x
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  by_cases hx : x = 0
  · simp [hx]
  exact (h j hj x hx).le

lemma Contracts.mono (h : σ.Contracts m c) (hd : d ≤ c) : σ.Contracts m d :=
  fun j x =>
    LE.le.trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr (nsmul_le_nsmul_right hd j))) (h j x)

lemma StrictlyContracts.mono (h : σ.StrictlyContracts m c) (hd : d ≤ c) : σ.StrictlyContracts m d :=
  fun j hj x hx =>
    lt_of_le_of_lt (add_le_add le_rfl (WithBot.coe_le_coe.mpr (nsmul_le_nsmul_right hd j)))
      (h j hj x hx)

lemma Contracts.strict (h : σ.Contracts m c) (hd : d < c) : σ.StrictlyContracts m d := by
  intro j hj x hx
  by_cases hbot : m (σ.taylor j x) = ⊥
  · rw [hbot, WithBot.bot_add]
    exact bot_lt_iff_ne_bot.mpr (m.ne_bot hx)
  exact lt_of_lt_of_le (WithBot.add_lt_add_left hbot
    (WithBot.coe_lt_coe.mpr (nsmul_lt_nsmul_right hj.ne' hd))) (h j x)

lemma Contracts.map (h : σ.Contracts m c) (g : Γ →+o Δ) : σ.Contracts (m.map g) (g c) := by
  intro j x
  have this := (OrderHomClass.monotone g).withBot_map (h j x)
  rwa [WithBot.map_add, WithBot.map_coe, map_nsmul] at this

lemma Contracts.value_le (h : σ.Contracts m c) {j : ℕ} {x : K} (hx : σ.taylor j x ≠ 0) :
    m.value (σ.taylor j x) + j • c ≤ m.value x := by
  apply WithBot.coe_le_coe.mp
  rw [WithBot.coe_add, ← m.eq_value hx]
  exact (h j x).trans (m.le_value x)

lemma Contracts.shift_le (h : σ.Contracts m c) {x : ι → K} {i : ι} {dx : K}
    (hs : σ.IsShift x i dx) : m dx + ↑c ≤ m (x i) := by
  simpa only [hs.taylor_one_move, one_smul] using h 1 (x i)

end FormalMotion

end

end OAI.AlgebraicGeometry.Resolution.Simultaneous
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Basic


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.FractionField
section
/-!
# Contraction extends to the fraction field

If weighted Taylor coefficients are non-expanding on A then they are so on K = frac(A),
by the higher Leibniz rule. Same for strict contraction.
-/

open OAI.RingTheory

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable (σ : FormalMotion A)

open Finset

/-- Control a coefficient of x via coefficients of the numerator xy, the denominator y,
and lower-order coefficients of x. -/
lemma coeff_via_denominator (m : LogValuation K Γ) (c : Γ) (x y : K) (j : ℕ) :
    m (σ.taylor j x) + ↑(j • c) + m y = m (σ.taylor j (x * y)) + ↑(j • c) ∨
      ∃ a b : ℕ, a + b = j ∧ 0 < b ∧ m (σ.taylor j x) + ↑(j • c) + m y ≤
        (m (σ.taylor a x) + ↑(a • c)) + (m (σ.taylor b y) + ↑(b • c)) := by
  by_cases h : ∀ ab ∈ antidiagonal j, ab ≠ (j,0) →
      m (σ.taylor ab.1 x * σ.taylor ab.2 y) < m (σ.taylor j x * σ.taylor 0 y)
  · left
    have mem : (j,0) ∈ antidiagonal j := mem_antidiagonal.mpr (add_zero j)
    rw [taylor_mul, m.map_sum_eq_of_lt mem h]
    simp [add_right_comm]
  · right
    push Not at h
    obtain ⟨⟨a,b⟩, hm, hn, h⟩ := h
    have e : a + b = j := mem_antidiagonal.mp hm
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact False.elim (hn (Prod.ext (by simpa using e) rfl))
      · exact hb
    refine ⟨a,b,e,hb,?_⟩
    rw [taylor_zero, m.map_mul, m.map_mul] at h
    rw [add_right_comm, add_add_add_comm, ← WithBot.coe_add, ← add_nsmul, e]
    exact add_le_add h le_rfl

variable {m : LogValuation K Γ} {c : Γ}

lemma taylor_le_of_mul {x y : K} (hy : y ≠ 0)
    (hxy : ∀ j, m (σ.taylor j (x * y)) + ↑(j • c) ≤ m (x * y))
    (hyd : ∀ j, m (σ.taylor j y) + ↑(j • c) ≤ m y) (j : ℕ) :
    m (σ.taylor j x) + ↑(j • c) ≤ m x := by
  induction j using Nat.strong_induction_on with | ind j ih =>
  apply (WithBot.add_le_add_iff_right (m.ne_bot hy)).mp
  rcases σ.coeff_via_denominator m c x y j with e | ⟨a,b,e,hb,he⟩
  · rw [e, ← m.map_mul]
    exact hxy j
  · exact he.trans (add_le_add (ih a (by omega)) (hyd b))

lemma taylor_lt_of_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : ∀ j, 0 < j → m (σ.taylor j (x * y)) + ↑(j • c) < m (x * y))
    (hyd : ∀ j, 0 < j → m (σ.taylor j y) + ↑(j • c) < m y) {j : ℕ} (hj : 0 < j) :
    m (σ.taylor j x) + ↑(j • c) < m x := by
  induction j using Nat.strong_induction_on with | ind j ih =>
  apply (WithBot.add_lt_add_iff_right (m.ne_bot hy)).mp
  rcases σ.coeff_via_denominator m c x y j with e | ⟨a,b,e,hb,he⟩
  · rw [e, ← m.map_mul]
    exact hxy j hj
  · have ha : m (σ.taylor a x) + ↑(a • c) ≤ m x := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · exact (ih a (by omega) ha).le
    exact lt_of_le_of_lt (he.trans (add_le_add ha le_rfl))
      (WithBot.add_lt_add_left (m.ne_bot hx) (hyd b hb))

private lemma exists_denominator (A : Subalgebra k K) [IsFractionRing A K] (x : K) :
    ∃ y ∈ A, y ≠ 0 ∧ x * y ∈ A := by
  obtain ⟨⟨n,d⟩,e⟩ := IsLocalization.surj (nonZeroDivisors A) x
  refine ⟨algebraMap A K (d : A), d.val.property, (IsLocalization.map_units K d).ne_zero, ?_⟩
  change x * algebraMap A K (d : A) = n at e
  rw [e]
  exact n.property

lemma contracts_of_frac [IsFractionRing A K]
    (h : ∀ j (x : K), x ∈ A → m (σ.taylor j x) + ↑(j • c) ≤ m x) :
    σ.Contracts m c := by
  intro j x
  obtain ⟨y,hy,h0,hxy⟩ := exists_denominator A x
  exact σ.taylor_le_of_mul h0 (fun i => h i _ hxy) (fun i => h i _ hy) j

lemma strict_of_frac [IsFractionRing A K]
    (h : ∀ j, 0 < j → ∀ x, x ∈ A → x ≠ 0 → m (σ.taylor j x) + ↑(j • c) < m x) :
    σ.StrictlyContracts m c := by
  intro j hj x hx
  obtain ⟨y,hy,h0,hxy⟩ := exists_denominator A x
  exact σ.taylor_lt_of_mul hx h0 (fun i hi => h i hi _ hxy (mul_ne_zero hx h0))
    (fun i hi => h i hi _ hy h0) hj

end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.FractionField


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Word
section
/-!
# Reduced words of motion indices

We index a composite Taylor coefficient by a sequence of pairs (letter, **positive**
order). Order zero acts by the identity, so can always be skipped; keeping only
positive orders means a degree cutoff makes for a finite set of indices.

Given a family `s` of formal motions, `w.taylor s` composes their coefficient
operators, with the rightmost one acting first. Repeated letters correspond
to distinct formal parameters. Adding the cost of the word to the value of
this coefficient gives `w.weightedValue`. Contractivity of the individual
motions bounds every such weighted value.

Use `nil`, `single i j`, `w.pre i j`, `w.post i j`, `u ++ w`, allowing order zero
(skipped automatically). Induct using `recPre` (cons) or `recPost` (snoc).
-/

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

/-- A sequence of letters with positive orders. -/
structure Word (ι : Type*) where
  toList : List (ι × ℕ+)
  deriving DecidableEq

namespace Word

variable {ι κ ρ Γ Δ : Type*}

theorem ext {u v : Word ι} (h : u.toList = v.toList) : u = v := by
  cases u; cases v; congr

/-- The empty sequence. -/
def nil : Word ι := ⟨[]⟩

instance : Inhabited (Word ι) := ⟨nil⟩

instance : Append (Word ι) := ⟨fun u v => ⟨u.toList ++ v.toList⟩⟩

/-- Use a letter once (drops it if order zero). -/
def single (i : ι) (j : ℕ) : Word ι := if h : 0 < j then ⟨[(i, ⟨j, h⟩)]⟩ else nil

/-- Prepend one letter (drops it if order zero). -/
def pre (i : ι) (j : ℕ) (w : Word ι) : Word ι := single i j ++ w

/-- Append one letter (drops it if order zero). -/
def post (w : Word ι) (i : ι) (j : ℕ) : Word ι := w ++ single i j

variable (i : ι) (j : ℕ) (u v w : Word ι)

@[simp] lemma toList_nil : (nil : Word ι).toList = [] := rfl
@[simp] lemma toList_append : (u ++ v).toList = u.toList ++ v.toList := rfl

lemma toList_single {j} (hj : 0 < j) : (single i j).toList = [(i, ⟨j, hj⟩)] := by
  simp [single, hj]

lemma toList_pre {j} (hj : 0 < j) : (w.pre i j).toList = (i, ⟨j, hj⟩) :: w.toList := by
  simp [pre, toList_single i hj]

lemma toList_post {j} (hj : 0 < j) :
    (w.post i j).toList = w.toList ++ [(i, ⟨j, hj⟩)] := by
  simp [post, toList_single i hj]

@[simp] lemma nil_append : nil ++ w = w := rfl
@[simp] lemma append_nil : w ++ nil = w := by apply Word.ext; simp
lemma append_assoc : u ++ v ++ w = u ++ (v ++ w) := by apply Word.ext; simp
@[simp] lemma single_zero : single i 0 = nil := rfl
@[simp] lemma pre_zero : w.pre i 0 = w := rfl
@[simp] lemma post_zero : w.post i 0 = w := append_nil _
@[simp] lemma pre_nil : nil.pre i j = single i j := append_nil _
@[simp] lemma post_nil : nil.post i j = single i j := rfl

/-- Induct by prepending letters of positive order. -/
def recPre {motive : Word ι → Sort*} (nil : motive nil)
    (pre : ∀ i j w, 0 < j → motive w → motive (w.pre i j)) (w : Word ι) : motive w := by
  cases w with
  | mk l =>
    induction l with
    | nil => exact nil
    | cons p l ih =>
      have h := pre p.1 p.2 ⟨l⟩ p.2.2 ih
      have e : Word.pre p.1 p.2 ⟨l⟩ = mk (p :: l) := Word.ext (toList_pre _ _ p.2.2)
      exact e ▸ h

/-- Induct by appending letters of positive order. -/
noncomputable def recPost {motive : Word ι → Sort*} (nil : motive nil)
    (post : ∀ w i j, 0 < j → motive w → motive (w.post i j)) (w : Word ι) : motive w := by
  cases w with
  | mk l =>
    induction l using List.reverseRecOn with
    | nil => exact nil
    | append_singleton l p ih =>
      have h := post ⟨l⟩ p.1 p.2 p.2.2 ih
      have e : Word.post ⟨l⟩ p.1 p.2 = mk (l ++ [p]) := Word.ext (toList_post _ _ p.2.2)
      exact e ▸ h

/-! ## Letters appearing -/

/-- Forget the orders. -/
def labels (w : Word ι) : List ι := w.toList.map Prod.fst

instance : Membership ι (Word ι) := ⟨fun w i => i ∈ w.labels⟩

lemma mem_def : i ∈ w ↔ i ∈ w.labels := Iff.rfl

@[simp] lemma labels_nil : (nil : Word ι).labels = [] := rfl
@[simp] lemma labels_append : (u ++ v).labels = u.labels ++ v.labels := List.map_append

lemma labels_single {j} (hj : 0 < j) : (single i j).labels = [i] := by
  simp [labels, toList_single i hj]

@[simp] lemma notMem_nil : i ∉ (nil : Word ι) := List.not_mem_nil
@[simp] lemma mem_append : i ∈ u ++ v ↔ i ∈ u ∨ i ∈ v := by
  simp [mem_def]

@[simp] lemma mem_single (i' : ι) : i' ∈ single i j ↔ 0 < j ∧ i' = i := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp
  simp [mem_def, labels_single i h, h]

@[simp] lemma mem_pre (i' : ι) : i' ∈ w.pre i j ↔ (0 < j ∧ i' = i) ∨ i' ∈ w := by
  simp [pre]

@[simp] lemma mem_post (i' : ι) : i' ∈ w.post i j ↔ i' ∈ w ∨ (0 < j ∧ i' = i) := by
  simp [post]

/-! ## Cost and degree -/

/-- Word cost, the sum of letter costs with multiplicity their orders. -/
def cost [AddCommMonoid Γ] (w : Word ι) (c : ι → Γ) : Γ :=
  (w.toList.map (fun p => (p.2 : ℕ) • c p.1)).sum

section
variable [AddCommMonoid Γ] (c c' : ι → Γ)

@[simp] lemma cost_nil : nil.cost c = 0 := rfl
@[simp] lemma cost_append : (u ++ v).cost c = u.cost c + v.cost c := by simp [cost]

@[simp] lemma cost_single : (single i j).cost c = j • c i := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp
  simp [cost, toList_single i h]

@[simp] lemma cost_pre : (w.pre i j).cost c = j • c i + w.cost c := by simp [pre]
@[simp] lemma cost_post : (w.post i j).cost c = w.cost c + j • c i := by simp [post]

lemma cost_add : w.cost (fun i => c i + c' i) = w.cost c + w.cost c' := by
  induction w using recPre with
  | nil => simp
  | pre i j w _ ih =>
    rw [cost_pre, cost_pre, cost_pre, ih, nsmul_add, add_add_add_comm]

lemma cost_map [AddCommMonoid Δ] {F : Type*} [FunLike F Γ Δ] [AddMonoidHomClass F Γ Δ]
    (f : F) : w.cost (fun i => f (c i)) = f (w.cost c) := by
  induction w using recPre <;> simp [*, map_nsmul]

lemma cost_congr {c c' : ι → Γ} (h : ∀ i ∈ w, c i = c' i) : w.cost c = w.cost c' := by
  induction w using recPre with
  | nil => simp
  | pre i j w hj ih =>
    rw [cost_pre, cost_pre, h i (by simp [hj]), ih]
    exact fun k hk => h k (by simp [hk])

variable [Preorder Γ] [IsOrderedAddMonoid Γ]

lemma cost_le_cost {c c' : ι → Γ} (h : ∀ i ∈ w, c i ≤ c' i) : w.cost c ≤ w.cost c' := by
  induction w using recPre with
  | nil => simp
  | pre i j w hj ih =>
    rw [cost_pre, cost_pre]
    exact add_le_add (nsmul_le_nsmul_right (h i (by simp [hj])) j)
      (ih fun k hk => h k (by simp [hk]))

lemma cost_mono {c c' : ι → Γ} (h : ∀ i, c i ≤ c' i) : w.cost c ≤ w.cost c' :=
  w.cost_le_cost (fun i _ => h i)

end

lemma cost_sub [AddCommGroup Γ] (c c' : ι → Γ) :
    w.cost (fun i => c i - c' i) = w.cost c - w.cost c' := by
  apply eq_sub_of_add_eq
  rw [← cost_add]
  simp

/-- Word degree, the sum of orders. -/
def degree (w : Word ι) : ℕ := w.cost fun _ => 1

@[simp] lemma degree_nil : (nil : Word ι).degree = 0 := rfl
@[simp] lemma degree_append : (u ++ v).degree = u.degree + v.degree := cost_append ..
@[simp] lemma degree_single : (single i j).degree = j := by simp [degree]
@[simp] lemma degree_pre : (w.pre i j).degree = j + w.degree := by simp [pre]
@[simp] lemma degree_post : (w.post i j).degree = w.degree + j := by simp [post]

@[simp] lemma degree_eq_zero : w.degree = 0 ↔ w = nil := by
  constructor
  · induction w using recPre with
    | nil => simp
    | pre i j w hj => simp [hj.ne']
  · rintro rfl; rfl

lemma degree_pos : 0 < w.degree ↔ w ≠ nil := Nat.pos_iff_ne_zero.trans (degree_eq_zero _).not

lemma cost_const [AddCommMonoid Γ] (b : Γ) : w.cost (fun _ => b) = w.degree • b := by
  induction w using recPre <;> simp [*, add_nsmul]

lemma cost_add_const [AddCommMonoid Γ] (c : ι → Γ) (b : Γ) :
    w.cost (fun i => c i + b) = w.cost c + w.degree • b := by rw [cost_add, cost_const]

lemma cost_sub_const [AddCommGroup Γ] (c : ι → Γ) (b : Γ) :
    w.cost (fun i => c i - b) = w.cost c - w.degree • b := by rw [cost_sub, cost_const]

/-- Over a finite alphabet there are only finitely many sequences of bounded degree. -/
lemma finite_degree_le [Finite ι] (d : ℕ) : Set.Finite {w : Word ι | w.degree ≤ d} := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine (((Set.finite_univ.prod (Set.finite_le_nat (d + 1))).prod ih).image
      (fun t => t.2.pre t.1.1 t.1.2) |>.insert nil).subset ?_
    intro w
    induction w using recPre with
    | nil => simp
    | pre i j w hj =>
      intro h
      have h' : j + w.degree ≤ d + 1 := by simpa using h
      have hj' : j ≤ d + 1 := by omega
      have hw : w.degree ≤ d := by omega
      exact Set.mem_insert_of_mem _ ⟨((i, j), w), ⟨⟨Set.mem_univ _, hj'⟩, hw⟩, rfl⟩

/-! ## Length and counting letters -/

/-- Number of letters, ignoring orders. -/
def length (w : Word ι) : ℕ := w.toList.length

@[simp] lemma length_nil : (nil : Word ι).length = 0 := rfl
@[simp] lemma length_append : (u ++ v).length = u.length + v.length := by simp [length]

lemma length_single {j} (hj : 0 < j) : (single i j).length = 1 := by
  simp [length, toList_single i hj]

lemma length_pre {j} (hj : 0 < j) : (w.pre i j).length = w.length + 1 := by
  simp [pre, length_single i hj, add_comm]

lemma length_post {j} (hj : 0 < j) : (w.post i j).length = w.length + 1 := by
  simp [post, length_single i hj]

lemma length_le_degree : w.length ≤ w.degree := by
  induction w using recPre with
  | nil => simp
  | pre i j w hj ih =>
    rw [length_pre i w hj, degree_pre]
    omega

section

open scoped Classical

/-- Number of letters satisfying a predicate, ignoring orders. -/
noncomputable def countP (w : Word ι) (p : ι → Prop) : ℕ :=
  w.labels.countP (fun i => decide (p i))

/-- Total order of the letters satisfying a predicate. -/
noncomputable def degreeP (w : Word ι) (p : ι → Prop) : ℕ :=
  w.cost fun i => if p i then 1 else 0

variable (p : ι → Prop)

@[simp] lemma countP_nil : nil.countP p = 0 := rfl

@[simp] lemma countP_append : (u ++ v).countP p = u.countP p + v.countP p := by
  simp [countP]

@[simp] lemma countP_single :
    (single i j).countP p = if 0 < j ∧ p i then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp
  simp [countP, labels_single i h, h]

@[simp] lemma countP_pre :
    (w.pre i j).countP p = (if 0 < j ∧ p i then 1 else 0) + w.countP p := by
  simp [pre]

@[simp] lemma countP_post :
    (w.post i j).countP p = w.countP p + if 0 < j ∧ p i then 1 else 0 := by
  simp [post]

@[simp] lemma degreeP_nil : nil.degreeP p = 0 := rfl

@[simp] lemma degreeP_append :
    (u ++ v).degreeP p = u.degreeP p + v.degreeP p := cost_append ..

@[simp] lemma degreeP_single : (single i j).degreeP p = if p i then j else 0 := by
  by_cases h : p i <;> simp [degreeP, h]

@[simp] lemma degreeP_pre :
    (w.pre i j).degreeP p = (if p i then j else 0) + w.degreeP p := by
  simp [pre]

@[simp] lemma degreeP_post :
    (w.post i j).degreeP p = w.degreeP p + if p i then j else 0 := by
  simp [post]

lemma degreeP_le_degree : w.degreeP p ≤ w.degree :=
  w.cost_mono (fun i => by split <;> simp)

lemma countP_le_degreeP : w.countP p ≤ w.degreeP p := by
  induction w using recPre with
  | nil => simp
  | pre i j w hj ih =>
    rw [countP_pre, degreeP_pre]
    by_cases h : p i <;> simp [hj, h] <;> omega

lemma countP_pos : 0 < w.countP p ↔ ∃ i ∈ w, p i := by
  induction w using recPre with
  | nil => simp
  | pre i j w hj ih =>
    by_cases h : p i <;> simp [hj, h, or_and_right, exists_or, ih]

lemma degreeP_pos : 0 < w.degreeP p ↔ ∃ i ∈ w, p i := by
  constructor
  · contrapose!
    intro h
    have he : w.degreeP p = w.cost (fun _ => 0) :=
      w.cost_congr (fun i hi => by simp [h i hi])
    simp [he, cost_const]
  · exact fun h => ((w.countP_pos p).mpr h).trans_le (w.countP_le_degreeP p)

/-- Cost for an increment applied just to certain letters, e.g. the new ones. -/
lemma cost_ite [AddCommMonoid Γ] [DecidablePred p] (b : Γ) :
    w.cost (fun i => if p i then b else 0) = w.degreeP p • b := by
  induction w using recPre with
  | nil => simp
  | pre i j w hj ih =>
    rw [cost_pre, degreeP_pre, ih, add_nsmul]
    by_cases h : p i <;> simp [h]

end

/-! ## Reindexing the alphabet -/

/-- Change the alphabet by mapping each letter, leaving the order positive. -/
def reindex (w : Word ι) (f : ι → κ) : Word κ :=
  ⟨w.toList.map fun p => (f p.1, p.2)⟩

variable (f : ι → κ)

@[simp] lemma reindex_nil : nil.reindex f = nil := rfl

@[simp] lemma reindex_append :
    (u ++ v).reindex f = u.reindex f ++ v.reindex f := Word.ext List.map_append

@[simp] lemma reindex_single : (single i j).reindex f = single (f i) j := by
  unfold single
  split <;> rfl

@[simp] lemma reindex_pre :
    (w.pre i j).reindex f = (w.reindex f).pre (f i) j := by simp [pre]

@[simp] lemma reindex_post :
    (w.post i j).reindex f = (w.reindex f).post (f i) j := by simp [post]

@[simp] lemma reindex_id : w.reindex id = w := by
  induction w using recPre <;> simp [*]

lemma reindex_reindex (g : κ → ρ) :
    (w.reindex f).reindex g = w.reindex (g ∘ f) := by
  induction w using recPre <;> simp [*]

@[simp] lemma labels_reindex : (w.reindex f).labels = w.labels.map f := by
  simp [labels, reindex, Function.comp_def]

lemma mem_reindex (k : κ) : k ∈ w.reindex f ↔ ∃ i ∈ w, f i = k := by simp [mem_def]

lemma cost_reindex [AddCommMonoid Γ] (c : κ → Γ) :
    (w.reindex f).cost c = w.cost (fun i => c (f i)) := by
  induction w using recPre <;> simp [*]

@[simp] lemma degree_reindex : (w.reindex f).degree = w.degree := cost_reindex ..

lemma exists_reindex {g : κ → ι} (h : ∀ i ∈ w, i ∈ Set.range g) :
    ∃ t : Word κ, t.reindex g = w := by
  induction w using recPre with
  | nil => exact ⟨nil, rfl⟩
  | pre i j w hj ih =>
    obtain ⟨i, rfl⟩ := h i (by simp [hj])
    obtain ⟨t, rfl⟩ := ih (fun k hk => h k (by simp [hk]))
    exact ⟨t.pre i j, reindex_pre ..⟩

end Word

/-! ## Word coefficients -/

namespace Word

noncomputable section

open OAI.RingTheory

variable {k K ι κ Γ Δ : Type*} [Field k] [Field K] [Algebra k K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

variable {A : Subalgebra k K}

/-- Compose Taylor coefficient operators. Rightmost acts first. -/
def taylor (w : Word ι) (s : ι → FormalMotion A) : K →ₗ[k] K :=
  w.toList.foldr (fun p d => ((s p.1).taylor p.2).comp d) LinearMap.id

variable (u v w : Word ι) (s : ι → FormalMotion A) (i : ι) (j : ℕ)

@[simp] lemma taylor_nil (x : K) : nil.taylor s x = x := rfl

@[simp] lemma taylor_pre (x : K) :
    (w.pre i j).taylor s x = (s i).taylor j (w.taylor s x) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  simp [taylor, toList_pre _ _ hj]

@[simp] lemma taylor_append (x : K) :
    (u ++ v).taylor s x = u.taylor s (v.taylor s x) := by
  induction u using recPre with
  | nil => rfl
  | pre i j u hj ih =>
    have e : u.pre i j ++ v = (u ++ v).pre i j := append_assoc _ _ _
    rw [e, taylor_pre, taylor_pre, ih]

@[simp] lemma taylor_single (x : K) :
    (single i j).taylor s x = (s i).taylor j x := by
  rw [← pre_nil, taylor_pre, taylor_nil]

@[simp] lemma taylor_post (x : K) :
    (w.post i j).taylor s x = w.taylor s ((s i).taylor j x) := by
  simp [post]

lemma taylor_reindex (g : ι → κ) (t : κ → FormalMotion A) (x : K) :
    (w.reindex g).taylor t x = w.taylor (fun i => t (g i)) x := by
  induction w using recPre <;> simp [*]

lemma taylor_mem {x : K} (hx : x ∈ A) : w.taylor s x ∈ A := by
  induction w using recPre with
  | nil => exact hx
  | pre i j w hj ih =>
    rw [taylor_pre]
    exact (s i).taylor_mem j ih

lemma taylor_algebraMap (hw : w ≠ nil) (a : k) : w.taylor s (algebraMap k K a) = 0 := by
  induction w using recPost with
  | nil => contradiction
  | post w i j hj => simp [FormalMotion.taylor_algebraMap, hj.ne']

lemma taylor_one (hw : w ≠ nil) : w.taylor s 1 = 0 := by
  simpa using taylor_algebraMap w s hw 1

/-- Contribution of a word coefficient to a Gauss maximum. -/
def weightedValue (w : Word ι) (s : ι → FormalMotion A) (m : LogValuation K Γ) (c : ι → Γ)
    (x : K) : WithBot Γ :=
  m (w.taylor s x) + ↑(w.cost c)

variable (m : LogValuation K Γ) (c : ι → Γ)

@[simp] lemma weightedValue_nil (x : K) : nil.weightedValue s m c x = m x := by
  simp [weightedValue]

@[simp] lemma weightedValue_zero : w.weightedValue s m c 0 = ⊥ := by
  simp [weightedValue]

@[simp] lemma weightedValue_neg (x : K) : w.weightedValue s m c (-x) = w.weightedValue s m c x := by
  simp [weightedValue]

lemma weightedValue_append (x : K) :
    (u ++ v).weightedValue s m c x = u.weightedValue s m c (v.taylor s x) + ↑(v.cost c) := by
  simp [weightedValue, add_assoc]

@[simp] lemma weightedValue_single (x : K) :
    (single i j).weightedValue s m c x = m ((s i).taylor j x) + ↑(j • c i) := by
  simp [weightedValue]

lemma weightedValue_post (x : K) :
    (w.post i j).weightedValue s m c x = w.weightedValue s m c ((s i).taylor j x) + ↑(j • c i) := by
  simp [post, weightedValue_append]

lemma weightedValue_eq_bot_iff (x : K) :
    w.weightedValue s m c x = ⊥ ↔ w.taylor s x = 0 := by
  simp [weightedValue]

lemma weightedValue_eq_value {x : K} (hx : w.taylor s x ≠ 0) :
    w.weightedValue s m c x = ↑(m.value (w.taylor s x) + w.cost c) := by
  rw [weightedValue, m.eq_value hx, WithBot.coe_add]

lemma weightedValue_add (x y : K) :
    w.weightedValue s m c (x + y) ≤
      max (w.weightedValue s m c x) (w.weightedValue s m c y) := by
  unfold weightedValue
  rw [map_add, max_add_add_right]
  exact add_le_add (m.map_add _ _) le_rfl

lemma weightedValue_sub (x y : K) :
    w.weightedValue s m c (x - y) ≤
      max (w.weightedValue s m c x) (w.weightedValue s m c y) := by
  simpa [sub_eq_add_neg] using w.weightedValue_add s m c x (-y)

lemma weightedValue_add_cost (d : ι → Γ) (x : K) :
    w.weightedValue s m (fun i => c i + d i) x = w.weightedValue s m c x + ↑(w.cost d) := by
  rw [weightedValue, weightedValue, cost_add, WithBot.coe_add, add_assoc]

lemma weightedValue_add_const (b : Γ) (x : K) :
    w.weightedValue s m (fun i => c i + b) x = w.weightedValue s m c x + ↑(w.degree • b) := by
  rw [weightedValue_add_cost, cost_const]

lemma weightedValue_sub_cost_add (d : ι → Γ) (x : K) :
    w.weightedValue s m (fun i => c i - d i) x + ↑(w.cost d) = w.weightedValue s m c x := by
  rw [← weightedValue_add_cost]
  simp

lemma weightedValue_sub_const_add (b : Γ) (x : K) :
    w.weightedValue s m (fun i => c i - b) x + ↑(w.degree • b) = w.weightedValue s m c x := by
  rw [← cost_const, weightedValue_sub_cost_add]

lemma weightedValue_mono {c d : ι → Γ} (h : ∀ i, c i ≤ d i) (x : K) :
    w.weightedValue s m c x ≤ w.weightedValue s m d x := add_le_add le_rfl (WithBot.coe_le_coe.mpr (w.cost_mono h))

lemma weightedValue_map (g : Γ →+o Δ) (x : K) :
    w.weightedValue s (m.map g) (fun i => g (c i)) x = WithBot.map g (w.weightedValue s m c x) := by
  rw [weightedValue, weightedValue, cost_map, WithBot.map_add, WithBot.map_coe, LogValuation.map_apply]

lemma weightedValue_reindex (g : ι → κ) (t : κ → FormalMotion A) (d : κ → Γ) (x : K) :
    (w.reindex g).weightedValue t m d x = w.weightedValue (fun i => t (g i)) m (fun i => d (g i)) x := by
  rw [weightedValue, weightedValue, taylor_reindex, cost_reindex]

/-! ## Contraction along words -/

variable {s m c}

lemma weightedValue_le_of_contractsOn (h : ∀ i ∈ w, (s i).Contracts m (c i)) (x : K) :
    w.weightedValue s m c x ≤ m x := by
  induction w using recPost generalizing x with
  | nil => simp
  | post w i j hj ih =>
    rw [weightedValue_post]
    exact le_trans
      (add_le_add (ih (fun a ha => h a (by simp [ha])) _) le_rfl)
      (h i (by simp [hj]) j x)

lemma weightedValue_le_of_contracts (h : ∀ i, (s i).Contracts m (c i)) (x : K) :
    w.weightedValue s m c x ≤ m x :=
  w.weightedValue_le_of_contractsOn (fun i _ => h i) x

/-- If all letters contract and one occurring letter contracts strictly,
its loss propagates to the whole word. -/
lemma weightedValue_lt_of_strict (h : ∀ i, (s i).Contracts m (c i)) {i : ι}
    (hi : i ∈ w) (hs : (s i).StrictlyContracts m (c i)) {x : K} (hx : x ≠ 0) :
    w.weightedValue s m c x < m x := by
  induction w using recPost generalizing x with
  | nil => simp at hi
  | post w a j hj ih =>
    rw [weightedValue_post]
    rw [mem_post] at hi
    rcases hi with hi | ⟨_, rfl⟩
    · by_cases h0 : (s a).taylor j x = 0
      · rw [h0, weightedValue_zero, WithBot.bot_add]
        exact bot_lt_iff_ne_bot.mpr (m.ne_bot hx)
      exact lt_of_lt_of_le (WithBot.add_lt_add_right WithBot.coe_ne_bot (ih hi h0)) (h a j x)
    · exact lt_of_le_of_lt (add_le_add (w.weightedValue_le_of_contracts h _) le_rfl) (hs j hj x hx)

end

end Word

end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Word


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Tensor
section
/-!
# Coefficients of motion words after scalar extension

The word `w` acts by its Taylor operator on the right factor of `K ⊗[k] A`.
Multiplying the factors gives a coefficient in `K`. Adding the cost of `w` to
the log valuation of that coefficient gives its weighted value.

A window is a list of letter slots. A slot contributes a Taylor coefficient
of any order, including zero, so a fitting word may skip slots. A window
maximum is a valuation on the tensor product attaining the supremum of the
weighted values of fitting words on each tensor.
-/

open OAI.RingTheory

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff

open FormalMotion

noncomputable section
universe u v

variable {k K ι : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

open TensorProduct

/-- On each mark, the weighted value of every word of degree at most `D`
is bounded by the value of the mark. -/
def RespectsMarks (σ : ι → FormalMotion A) (m : LogValuation K Γ) (c : ι → Γ) (M : Set K) (D : ℕ) :
    Prop :=
  ∀ f ∈ M, ∀ w : Word ι, w.degree ≤ D → w.weightedValue σ m c f ≤ m f

lemma RespectsMarks.mono {σ : ι → FormalMotion A} {m : LogValuation K Γ} {c : ι → Γ}
    {L M : Set K} {d D : ℕ}
    (h : RespectsMarks σ m c M D) (hsub : L ⊆ M) (hle : d ≤ D) : RespectsMarks σ m c L d :=
  fun _ hf w hw => h _ (hsub hf) w (hw.trans hle)

/-- Tensor product for testing independence over the coefficient field. -/
abbrev RelativeTensor (A : Subalgebra k K) := K ⊗[k] A

/-- Multiply the two tensor factors using the inclusion `A → K`. -/
def augmentation (A : Subalgebra k K) : RelativeTensor A →ₐ[K] K :=
  Algebra.TensorProduct.lift (AlgHom.id K K) A.val fun _ _ => .all _ _

lemma augmentation_tmul (a : K) (b : A) : augmentation A (a ⊗ₜ[k] b) = a * ↑b := by
  simp [augmentation, Algebra.TensorProduct.lift_tmul]

variable (σ : ι → FormalMotion A)

/-- Apply the Taylor operator to the right tensor factor. -/
def taylorRight (w : Word ι) : RelativeTensor A →ₗ[K] RelativeTensor A :=
  LinearMap.baseChange K ((w.taylor σ).restrict (p := A.toSubmodule) (q := A.toSubmodule)
    (fun _ hx => w.taylor_mem σ hx))

/-- The coefficient obtained by applying the word on the right and multiplying the factors. -/
def coeff (w : Word ι) : RelativeTensor A →ₗ[K] K :=
  (augmentation A).toLinearMap.comp (taylorRight σ w)

/-- Logarithmic value of the coefficient plus the cost of the word. -/
def weightedValue (m : LogValuation K Γ) (c : ι → Γ) (w : Word ι)
    (t : RelativeTensor A) : WithBot Γ :=
  m (coeff σ w t) + ↑(w.cost c)

lemma taylorRight_tmul (w : Word ι) (a : K) (b : A) :
    taylorRight σ w (a ⊗ₜ[k] b) = a ⊗ₜ[k] (⟨w.taylor σ b, w.taylor_mem σ b.property⟩ : A) := by
  simp only [taylorRight, LinearMap.baseChange_tmul]
  rfl

lemma taylorRight_tmul_single (i : ι) (j : ℕ) (a : K) (b : A) :
    taylorRight σ (.single i j) (a ⊗ₜ[k] b) =
      a ⊗ₜ[k] (⟨(σ i).taylor j b, (σ i).taylor_mem j b.property⟩ : A) := by
  simp [taylorRight_tmul]

lemma coeff_tmul (w : Word ι) (a : K) (b : A) :
    coeff σ w (a ⊗ₜ[k] b) = a * w.taylor σ b := by simp [coeff, taylorRight_tmul, augmentation_tmul]

lemma taylorRight_nil (t : RelativeTensor A) : taylorRight σ .nil t = t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [taylorRight_tmul]
  | add _ _ hx hy => rw [map_add, hx, hy]

lemma taylorRight_append (v w : Word ι) (t : RelativeTensor A) :
    taylorRight σ (v ++ w) t = taylorRight σ v (taylorRight σ w t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [taylorRight_tmul]
  | add _ _ hx hy => simp [hx, hy]

lemma coeff_nil (t : RelativeTensor A) : coeff σ .nil t = augmentation A t := by
  simp [coeff, taylorRight_nil]

lemma coeff_append (v w : Word ι) (t : RelativeTensor A) :
    coeff σ (v ++ w) t = coeff σ v (taylorRight σ w t) := by
  simp only [coeff, LinearMap.comp_apply, taylorRight_append]

open Finset in
lemma taylorRight_single_mul (i : ι) (j : ℕ) (s t : RelativeTensor A) :
    taylorRight σ (.single i j) (s * t) =
      ∑ p ∈ antidiagonal j, taylorRight σ (.single i p.1) s * taylorRight σ (.single i p.2) t := by
  induction s using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [add_mul, hx, hy, sum_add_distrib]
  | tmul a b =>
    induction t using TensorProduct.inductionOn with
    | add _ _ hx hy => simp [mul_add, hx, hy, sum_add_distrib]
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, taylorRight_tmul_single, ← tmul_sum]
      congr 1
      apply Subtype.ext
      simp [FormalMotion.taylor_mul]

variable (m : LogValuation K Γ) (c : ι → Γ)

lemma weightedValue_tmul (w : Word ι) (b : A) :
    weightedValue σ m c w ((1 : K) ⊗ₜ[k] b) = w.weightedValue σ m c b := by
  simp [weightedValue, Word.weightedValue, coeff_tmul]

lemma weightedValue_append (v w : Word ι) (t : RelativeTensor A) :
    weightedValue σ m c (v ++ w) t = weightedValue σ m c v (taylorRight σ w t) + ↑(w.cost c) := by
  simp [weightedValue, coeff_append, add_assoc]

lemma weightedValue_post (v : Word ι) (i : ι) (j : ℕ) (t : RelativeTensor A) :
    weightedValue σ m c (v.post i j) t =
      weightedValue σ m c v (taylorRight σ (.single i j) t) + ↑(j • c i) := by
  rw [Word.post, weightedValue_append, Word.cost_single]

lemma weightedValue_eq_bot_iff (w : Word ι) (t : RelativeTensor A) :
    weightedValue σ m c w t = ⊥ ↔ coeff σ w t = 0 := by
  simp [weightedValue]

/-- Words fitting a window (list in reverse reading order). The head is
the letter acting first on functions, i.e., evaluated last starting from the valuation. -/
inductive FitsWindow : List ι → Word ι → Prop
  | nil : FitsWindow [] .nil
  | post {W v} (h : FitsWindow W v) (i : ι) (j : ℕ) : FitsWindow (i :: W) (v.post i j)

lemma FitsWindow.cons {W : List ι} {w : Word ι} (h : FitsWindow W w) (i : ι) :
    FitsWindow (i :: W) w := by simpa using h.post i 0

lemma fitsWindow_nil (W : List ι) : FitsWindow W .nil := by
  induction W with
  | nil => exact .nil
  | cons i W ih => exact ih.cons i

/-- A window valuation exactly computes maxima on tensors. -/
structure IsWindowMaximum (W : List ι) (ν : LogValuation (RelativeTensor A) Γ) : Prop where
  weightedValue_le (t : RelativeTensor A) {w} : FitsWindow W w → weightedValue σ m c w t ≤ ν t
  attains (t : RelativeTensor A) : ∃ w, FitsWindow W w ∧ weightedValue σ m c w t = ν t

end

end OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Tensor


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Shortening
section
/-!
# A Leibniz shortening argument

For a sum of `n` simple tensors, words of length at most `n` dominate
all weighted word coefficients. This holds whenever the motions contract.
If the contraction inequalities hold eventually along a filter for each
Taylor coefficient, domination holds eventually for each word.

Apply the Taylor operator of a letter at order `j > 0` to the coefficient
of a word `w`. In the Leibniz expansion, the term of left order zero
prepends the letter to `w`. The term of left order `j` differentiates the
left factor and keeps `w` unchanged. Once the intermediate terms satisfy
a bound, bounding either extreme is equivalent to bounding the other
(`Gauge.exchange`).

Scale the tensor so one left factor is one. A positive-order coefficient
on the left kills this summand. Induction on the number of summands then
bounds the longer word. The argument needs no bound on Taylor orders.
-/

open OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff

open FormalMotion

noncomputable section

open TensorProduct Finset Filter

universe u v

variable {k K ι X : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

section Left

variable (σ : ι → FormalMotion A)

/-- Taylor coefficient operator on the left tensor factor. -/
def taylorLeft (i : ι) (j : ℕ) : RelativeTensor A →ₗ[k] RelativeTensor A :=
  ((σ i).taylor j).rTensor A

lemma taylorLeft_tmul (i : ι) (j : ℕ) (a : K) (b : A) :
    taylorLeft σ i j (a ⊗ₜ[k] b) = (σ i).taylor j a ⊗ₜ[k] b :=
  LinearMap.rTensor_tmul ..

lemma taylorLeft_zero (i : ι) (t : RelativeTensor A) : taylorLeft σ i 0 t = t := by
  induction t using TensorProduct.inductionOn <;> simp [taylorLeft_tmul, *]

lemma taylor_coeff (i : ι) (j : ℕ) (w : Word ι) (t : RelativeTensor A) :
    (σ i).taylor j (coeff σ w t) =
      ∑ p ∈ antidiagonal j, coeff σ (w.pre i p.2) (taylorLeft σ i p.1 t) := by
  induction t using TensorProduct.inductionOn with
  | tmul => simp [taylorLeft_tmul, coeff_tmul, FormalMotion.taylor_mul]
  | add _ _ ha hb => simp [ha, hb, sum_add_distrib]

end Left

lemma mem_iff_mem_of_sum_mem {R I : Type*} [AddCommGroup R] {B : AddSubgroup R} {s : Finset I}
    {f : I → R} (h : ∑ a ∈ s, f a ∈ B) (x y : I) (hx : x ∈ s) (hy : y ∈ s)
    (hrest : ∀ a ∈ s, a ≠ x → a ≠ y → f a ∈ B) :
    f x ∈ B ↔ f y ∈ B := by
  classical
  by_cases e : y = x
  · rw [e]
  have hm : f x + f y ∈ B := by
    rw [← add_sum_erase _ _ hx, ← add_sum_erase _ _ (mem_erase.mpr ⟨e, hy⟩),
      ← add_assoc] at h
    refine (B.add_mem_cancel_right (B.sum_mem ?_)).mp h
    intro a ha
    simp only [mem_erase] at ha
    exact hrest _ ha.2.2 ha.2.1 ha.1
  exact ⟨fun h => (B.add_mem_cancel_left h).mp hm, fun h => (B.add_mem_cancel_right h).mp hm⟩

/-- Abstracting the estimates: additive balls containing coefficients
that meet a bound when charged a given cost. -/
structure Gauge (σ : ι → FormalMotion A) (Δ : Type*) [AddCommMonoid Δ] where
  ball : Δ → AddSubgroup K
  cost : ι → Δ
  contracts : ∀ i j q f, f ∈ ball q → (σ i).taylor j f ∈ ball (q + j • cost i)
  scaled : ∀ a, ∃ r : Δ, ∀ q f, (a * f ∈ ball q ↔ f ∈ ball (r + q))

namespace Gauge

variable {σ : ι → FormalMotion A} {Δ : Type*} [AddCommMonoid Δ] (g : Gauge σ Δ)

/-- Estimate for a word coefficient, charging some offset plus word cost. -/
def CoeffBound (q : Δ) (t : RelativeTensor A) (w : Word ι) : Prop :=
  coeff σ w t ∈ g.ball (q + w.cost g.cost)

/-- Length ≤ `n` detects whether every word satisfies the coefficient bound. -/
def Detects (n : ℕ) (t : RelativeTensor A) : Prop :=
  ∀ q : Δ, (∀ w : Word ι, w.length ≤ n → g.CoeffBound q t w) → ∀ w, g.CoeffBound q t w

variable {n : ℕ} {t : RelativeTensor A}

lemma detects_smul (h : g.Detects n t) (a : K) : g.Detects n (a • t) := by
  obtain ⟨r, hr⟩ := g.scaled a
  intro q
  simp only [CoeffBound, map_smul, smul_eq_mul, hr, ← add_assoc]
  exact h _

lemma exchange (i : ι) (j : ℕ) {q : Δ} {w : Word ι} (h : g.CoeffBound q t w)
    (lower : ∀ e : ℕ, 0 < e → e < j → ∀ v, g.CoeffBound (q + e • g.cost i) (taylorLeft σ i e t) v) :
    g.CoeffBound q t (w.pre i j) ↔ g.CoeffBound (q + j • g.cost i) (taylorLeft σ i j t) w := by
  have ht := g.contracts i j _ _ h
  rw [taylor_coeff, add_right_comm] at ht
  suffices hrest : ∀ p ∈ antidiagonal j, p ≠ (0, j) → p ≠ (j, 0) →
      coeff σ (w.pre i p.2) (taylorLeft σ i p.1 t) ∈ g.ball (q + j • g.cost i + w.cost g.cost) by
    simpa only [CoeffBound, taylorLeft_zero, Word.pre_zero, Word.cost_pre, add_assoc] using
      mem_iff_mem_of_sum_mem ht (0, j) (j, 0) (by simp) (by simp) hrest
  rintro ⟨e, d⟩ hed h₁ h₂
  simp only [mem_antidiagonal, ne_eq, Prod.mk.injEq] at hed h₁ h₂
  have he : 0 < e := by omega
  have he' : e < j := by omega
  simpa only [CoeffBound, Word.cost_pre, ← hed, add_smul, add_assoc] using lower e he he' (w.pre i d)

lemma detects_succ
    (hd : ∀ i j, 0 < j → g.Detects n (taylorLeft σ i j t)) : g.Detects (n + 1) t := by
  intro q short
  have aux (i : ι) (j : ℕ) (hj : 0 < j) :
      ∀ v, g.CoeffBound (q + j • g.cost i) (taylorLeft σ i j t) v := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      apply hd i j hj
      -- Need only words of length ≤ n, where exchange goes to length ≤ n + 1.
      intro w hw
      have h := short w (hw.trans (Nat.le_succ _))
      refine (g.exchange i j h (fun e he he' => ih e he' he)).mp ?_
      exact short _ (by rw [Word.length_pre i w hj]; omega)
  -- Exchange in the other direction now propagates goodness to long words.
  intro w
  induction w using Word.recPre with
  | nil => exact short _ (by simp)
  | pre i j w hj ih =>
    exact (g.exchange i j ih (fun e he _ => aux i e he)).mpr (aux i j hj w)

lemma detects_sum (n : ℕ) (a : Fin n → K) (b : Fin n → A) :
    g.Detects n (∑ i, a i ⊗ₜ[k] b i) := by
  induction n with
  | zero =>
    intro _ _ _
    simp [CoeffBound]
  | succ n ih =>
    -- Scale by r so all positive derivatives will drop the first summand.
    obtain ⟨r, hr, ha⟩ : ∃ r : K, r ≠ 0 ∧ (r * a 0 = 0 ∨ r * a 0 = 1) := by
      by_cases h : a 0 = 0
      · exact ⟨1, by simp [h]⟩
      · exact ⟨(a 0)⁻¹, by simp [h]⟩
    suffices hs : g.Detects (n + 1) (r • (∑ i, a i ⊗ₜ[k] b i)) by
      simpa only [inv_smul_smul₀ hr] using g.detects_smul hs r⁻¹
    apply g.detects_succ
    intro i j hj
    have hd : (σ i).taylor j (r * a 0) = 0 := by
      rcases ha with ha | ha
      · rw [ha, map_zero]
      · rw [ha, FormalMotion.taylor_one, ite_eq_right hj.ne']
    rw [smul_sum, map_sum, Fin.sum_univ_succ]
    simp only [smul_tmul', smul_eq_mul, taylorLeft_tmul, hd, zero_tmul, zero_add]
    exact ih _ _

end Gauge

section Estimate

variable (l : Filter X) (σ : ι → FormalMotion A) (m : X → LogValuation K Γ) (c : X → ι → Γ)
  (t : RelativeTensor A) (N : ℕ)

/-- UnitBall for comparison to terms up to length `N`. -/
def shortBall (q : X → WithBot Γ) : AddSubgroup K := {
  carrier := {f | ∀ᶠ x in l, ∃ w : Word ι,
    w.length ≤ N ∧ m x f + q x ≤ weightedValue σ (m x) (c x) w t}
  zero_mem' := Eventually.of_forall fun _ => ⟨.nil, by simp⟩
  neg_mem' := by simp
, add_mem' := by
    intro f g hf hg
    refine (hf.and hg).mono ?_
    rintro x ⟨⟨w, hw, h₁⟩, ⟨v, hv, h₂⟩⟩
    rcases le_max_iff.mp ((m x).map_add f g) with h | h
    · exact ⟨w, hw, (add_le_add h le_rfl).trans h₁⟩
    · exact ⟨v, hv, (add_le_add h le_rfl).trans h₂⟩
}

lemma mem_shortBall (q : X → WithBot Γ) (f : K) :
    f ∈ shortBall l σ m c t N q ↔
      ∀ᶠ x in l, ∃ w : Word ι, w.length ≤ N ∧ m x f + q x ≤ weightedValue σ (m x) (c x) w t :=
  Iff.rfl

def shortGauge (hc : ∀ i j f, ∀ᶠ x in l, m x ((σ i).taylor j f) + ↑(j • c x i) ≤ m x f) :
    Gauge σ (X → WithBot Γ) where
  ball := shortBall l σ m c t N
  cost i x := c x i
  contracts := by
    intro i j q f
    simp only [mem_shortBall]
    intro hf
    refine (hf.and (hc i j f)).mono ?_
    rintro x ⟨⟨w, hw, h⟩, h'⟩
    refine ⟨w, hw, ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, ← WithBot.coe_nsmul, add_comm (q x), ← add_assoc]
    exact (add_le_add h' le_rfl).trans h
  scaled := by
    intro a
    use fun x => m x a
    intro q f
    simp [mem_shortBall, add_assoc, add_left_comm]

end Estimate

/-- If every Taylor coefficient eventually contracts, then for any fixed tensor
each word is eventually dominated by a word of uniformly bounded length. -/
theorem exists_length_bound [Finite ι] (l : Filter X)
    (σ : ι → FormalMotion A) (m : X → LogValuation K Γ) (c : X → ι → Γ)
    (hc : ∀ i j f, ∀ᶠ x in l, m x ((σ i).taylor j f) + ↑(j • c x i) ≤ m x f)
    (t : RelativeTensor A) :
    ∃ N : ℕ, ∀ w : Word ι, ∀ᶠ x in l, ∃ w' : Word ι,
      w'.length ≤ N ∧ weightedValue σ (m x) (c x) w t ≤ weightedValue σ (m x) (c x) w' t := by
  obtain ⟨n, a, b, ht⟩ := exists_sum_tmul_eq t
  let g := shortGauge l σ m c t n hc
  have hcost (x : X) (w : Word ι) : w.cost g.cost x = ↑(w.cost (c x)) := by
    induction w using Word.recPre with
    | nil => simp
    | pre i j w _ ih =>
      rw [Word.cost_pre, Word.cost_pre, Pi.add_apply, Pi.smul_apply, ih,
        WithBot.coe_add, WithBot.coe_nsmul]
      rfl
  have coeffBound (w : Word ι) : g.CoeffBound 0 t w ↔ ∀ᶠ x in l, ∃ v : Word ι, v.length ≤ n ∧
      weightedValue σ (m x) (c x) w t ≤ weightedValue σ (m x) (c x) v t := by
    rw [Gauge.CoeffBound, zero_add]
    change _ ∈ shortBall l σ m c t n (w.cost g.cost) ↔ _
    simp only [mem_shortBall, hcost, weightedValue]
  have short (w : Word ι) (hw : w.length ≤ n) : g.CoeffBound 0 t w :=
    (coeffBound w).mpr (Eventually.of_forall fun _ => ⟨w, hw, le_rfl⟩)
  have detects : g.Detects n t := by rw [ht]; exact g.detects_sum n a b
  exact ⟨n, fun w => (coeffBound w).mp (detects _ short w)⟩

end

end OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Shortening

