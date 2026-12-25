import Mathlib
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.AdelicN
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1.M03ApproxInterfaces

/-!
Port of OAI `ShaAV/Seed/{Sec,SecBasic,SecRound,SecCRT}` (the parts not depending on
`Trace` or twists), for the platform abelian-variety type
`Conjectures.Bsd.ShaAvCoarseV1.SAV.AV` and the platform definitions
`Conjectures.Bsd.ShaAvApproxBaseV1.{geo, geoLM, sec, meter, fee, SmallSec, winf}`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Adelic.AV

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvApproxBaseV1 Conjectures.Bsd.ShaAvCoarseShiftLaw
open Real Module

/-! ## A crude dimension bound for forms (Polar.Size) -/

section Size

open MvPolynomial

/-- The box bound in the ambient number of coordinates. -/
theorem finrank_forms_le (X : SAV.PV) (d : ℕ) :
    finrank ℂ (X.forms d) ≤ (d + 1) ^ Fintype.card X.ι := by
  haveI : Infinite ℂ := Infinite.of_injective _ CharZero.cast_injective
  obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq ℂ (d + 1)
  let W := homogeneousSubmodule X.ι ℂ d
  let f : W →ₗ[ℂ] (X.ι → t) → ℂ := LinearMap.pi fun x =>
    (aeval (fun i => (x i).val)).toLinearMap.comp W.subtype
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun p hp => Subtype.ext ?_
    apply eq_zero_of_eval_zero_at_prod_finset p.val (fun _ => t)
    · intro i
      rw [ht, Nat.lt_succ_iff]
      exact (degreeOf_le_totalDegree _ _).trans (IsHomogeneous.totalDegree_le p.property)
    · intro x hx
      rw [← aeval_eq_eval]
      exact congrFun hp (fun i => ⟨x i, hx i⟩)
  haveI : Module.Finite ℂ W := Module.Finite.of_injective f hf
  refine (Submodule.finrank_map_le _ W).trans ?_
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans (by simp [ht])

end Size

/-! ## Sections (Seed.Sec) -/

section Sec

variable (X : SAV.AV)

theorem geoLM_apply (n l : ℕ) (f : X.pts → ℂ) : geoLM X n l f = geo X n l f := rfl

theorem mem_sec {n l : ℕ} {f : X.pts → ℂ} :
    f ∈ sec X n l ↔ geo X n l f ∈ X.toPV.forms (n ^ 2 * l) := Iff.rfl

@[simp] theorem meter_one (l : ℕ) (w : World) (x : X.pts) :
    meter X 1 l w x = X.weight w x ^ l := by
  show X.weight w ((1 : ℕ) • x) ^ l = _
  rw [one_smul]

@[simp] theorem geo_one [X.Standard] (l : ℕ) (f : X.pts → ℂ) : geo X 1 l f = f := by
  funext x
  have h : X.normer 1 x = X.normer 1 x * X.normer 1 x := by
    simpa only [mul_one, one_smul, Int.natAbs_one, one_pow, pow_one] using AVX.normer_mul X 1 1 x
  have e := mul_left_cancel₀ (AVX.normer_ne_zero X 1 x) (h.symm.trans (mul_one _).symm)
  rw [geo, Nat.cast_one, e, one_pow, one_mul]

@[simp] theorem sec_one [X.Standard] (l : ℕ) : sec X 1 l = X.toPV.forms l := by
  ext f
  rw [mem_sec, geo_one, one_pow, one_mul]

variable [MetricKit] [X.Standard] [X.Algebraic]

theorem meter_pos (n l : ℕ) (w : World) (x : X.pts) : 0 < meter X n l w x :=
  pow_pos (Met.weight_pos X w _) _

theorem fee_nonneg (n l : ℕ) (w : World) (f : X.pts → ℂ) (x : X.pts) :
    0 ≤ fee X n l w f x :=
  mul_nonneg (w.v.nonneg _) (meter_pos X _ _ _ _).le

theorem fee_geo (n l : ℕ) (w : World) (f : X.pts → ℂ) (x : X.pts) :
    fee X 1 (n ^ 2 * l) w (geo X n l f) x = fee X n l w f x := by
  rw [fee, geo, fee, meter_one, map_mul, map_pow, pow_mul]
  show _ = _ * X.weight w (n • x) ^ l
  rw [← Met.weight_normer_nat X w n x, mul_pow]
  ring

end Sec

/-! ## Basic section and fee lemmas (Seed.SecBasic) -/

section SecBasic

variable (X : SAV.AV)

/-- Linear equivalence converting functions to geometric coordinates. -/
def geoEquiv [X.Standard] (n l : ℕ) : (X.pts → ℂ) ≃ₗ[ℂ] (X.pts → ℂ) where
  __ := geoLM X n l
  invFun f x := f x / X.normer n x ^ l
  left_inv _ := funext fun _ =>
    mul_div_cancel_left₀ _ (pow_ne_zero _ (AVX.normer_ne_zero X _ _))
  right_inv _ := funext fun _ =>
    mul_div_cancel₀ _ (pow_ne_zero _ (AVX.normer_ne_zero X _ _))

theorem geoEquiv_apply [X.Standard] (n l : ℕ) (f : X.pts → ℂ) :
    geoEquiv X n l f = geo X n l f := rfl

/-- Section space equivalence with forms. -/
def secEquiv [X.Standard] (n l : ℕ) : sec X n l ≃ₗ[ℂ] X.toPV.forms (n ^ 2 * l) :=
  (geoEquiv X n l).ofSubmodule' _

instance sec_finite [X.Standard] (n l : ℕ) : FiniteDimensional ℂ (sec X n l) :=
  Module.Finite.equiv (secEquiv X n l).symm

theorem finrank_sec [X.Standard] (n l : ℕ) :
    Module.finrank ℂ (sec X n l) = Module.finrank ℂ (X.toPV.forms (n ^ 2 * l)) :=
  (secEquiv X n l).finrank_eq

@[simp] theorem fee_zero (n l : ℕ) (w : World) (x : X.pts) :
    fee X n l w 0 x = 0 := by
  rw [fee, Pi.zero_apply, map_zero, zero_mul]

theorem fee_smul (n l : ℕ) (w : World) (c : ℂ) (f : X.pts → ℂ) (x : X.pts) :
    fee X n l w (c • f) x = w.v c * fee X n l w f x := by
  rw [fee, fee, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

theorem fee_add_le [MetricKit] [X.Standard] [X.Algebraic] (n l : ℕ) {p : Nat.Primes}
    (e : Pad p) (f g : X.pts → ℂ) (x : X.pts) :
    fee X n l (.fin e) (f + g) x ≤ max (fee X n l (.fin e) f x) (fee X n l (.fin e) g x) := by
  have hm := (meter_pos X n l (.fin e) x).le
  rw [fee, fee, fee, ← max_mul_of_nonneg _ _ hm, Pi.add_apply]
  refine mul_le_mul_of_nonneg_right ?_ hm
  letI : Fact p.val.Prime := ⟨p.property⟩
  show ‖e (f x + g x)‖ ≤ max ‖e (f x)‖ ‖e (g x)‖
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem winf_le {B C : ℝ} (hb : B ≤ C) (w : World) : winf B w ≤ winf C w := by
  cases w
  · exact hb
  · exact le_rfl

theorem winf_add (B C : ℝ) (w : World) : winf (B + C) w = winf B w + winf C w := by
  cases w
  · rfl
  · exact (zero_add 0).symm

end SecBasic

/-! ## Small sections -/

namespace SmallSec

variable {X : SAV.AV} {n l : ℕ} {act : AutC → X.pts → X.pts} {K L : Amb} {B C : ℝ}
  {f : X.pts → ℂ}

theorem mono (h : SmallSec X n l act K B f) (hb : B ≤ C) : SmallSec X n l act K C f :=
  ⟨h.mem, h.cov, fun w x => (h.bound w x).trans (exp_le_exp.mpr (winf_le hb w))⟩

theorem mono_field (h : SmallSec X n l act K B f) (hkl : K ≤ L) :
    SmallSec X n l act L B f :=
  ⟨h.mem, fun g hg => h.cov g (fun z hz => hg z (hkl hz)), h.bound⟩

theorem fin (h : SmallSec X n l act K B f) {p : Nat.Primes} (e : Pad p) (x : X.pts) :
    fee X n l (.fin e) f x ≤ 1 :=
  (h.bound _ x).trans_eq exp_zero

theorem arch (h : SmallSec X n l act K B f) (e : AutC) (x : X.pts) :
    fee X n l (.inf e) f x ≤ exp B :=
  h.bound _ x

theorem smul (h : SmallSec X n l act K B f)
    {c : ℂ} (hc : c ∈ K) (hv : ∀ w : World, w.v c ≤ exp (winf C w)) :
    SmallSec X n l act K (C + B) (c • f) := by
  refine ⟨(sec X n l).smul_mem _ h.mem, fun σ hσ x => ?_, fun w x => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, map_mul, hσ _ hc, h.cov _ hσ x]
  · rw [fee_smul, winf_add, exp_add]
    exact (mul_le_mul_of_nonneg_left (h.bound w x) (w.v.nonneg c)).trans
      (mul_le_mul_of_nonneg_right (hv w) (exp_pos _).le)

end SmallSec

/-! ## Rounding sections with pointwise error control (Seed.SecRound) -/

section SecRound

variable {X : SAV.AV} [MetricKit] [X.Standard] [X.Algebraic]
variable {act : AutC → X.pts → X.pts} {K : Amb} [NumberField K] {B : ℝ} {n l : ℕ}

/-- Combine local targets at places over S. The error at a point is bounded
by the precision times a bound at that point for all the generators. -/
theorem round
    (hm : ∀ g, Fixes g K → ∀ w v : World, (∀ z, v.v (g z) = w.v z) →
      ∀ x, meter X n l v (act g x) = meter X n l w x)
    (s : Set (X.pts → ℂ)) (hs : sec X n l ≤ Submodule.span ℂ s)
    (hb : ∀ b ∈ s, SmallSec X n l act K B b)
    (S : Finset Nat.Primes) (prec : Nat.Primes → ℕ)
    (t : ∀ p : Nat.Primes, Pad p → X.pts → ℂ)
    (ht : ∀ p ∈ S, ∀ e, IsRep K e → t p e ∈ sec X n l ∧
      Covariant act (K ⊔ padQ e) (t p e) ∧ ∀ x, fee X n l (.fin e) (t p e) x ≤ 1) :
    ∃ f, SmallSec X n l act K
      (B + log (finrank ℂ (sec X n l)) + adelicCost K + ∑ p ∈ S, prec p * log p.val) f ∧
      ∀ p ∈ S, ∀ e, IsRep K e → ∀ x {r : ℝ}, 0 ≤ r →
        (∀ b ∈ s, fee X n l (.fin e) b x ≤ r) →
        fee X n l (.fin e) (f - t p e) x ≤ (p.val : ℝ)⁻¹ ^ prec p * r := by
  have sp := hs.antisymm (Submodule.span_le.mpr (fun b h => (hb b h).mem))
  obtain ⟨f, hf, cov, err, out, arch⟩ := section_target act (sec X n l) K s sp.symm
    (fun b h => (hb b h).cov) S prec t
    (fun p hp e he => ⟨(ht p hp e he).1, (ht p hp e he).2.1⟩)
  refine ⟨f, ⟨hf, cov, ?_⟩, fun p hp e he x r hr h =>
    err p hp e he x (w := meter X n l (.fin e) x) (B := r) (meter_pos X ..).le hr h⟩
  intro w x
  cases w with
  | inf e =>
    refine (arch e x (w := meter X n l (.inf e) x) (B := exp B) (meter_pos X ..).le
      (exp_pos B).le (fun b h => SmallSec.arch (hb b h) e x)).trans ?_
    rw [← exp_add, add_comm _ B, ← add_assoc, ← add_assoc]
    exact le_rfl
  | @fin p e =>
    change _ ≤ exp 0
    rw [exp_zero]
    by_cases hp : p ∈ S
    swap
    · exact out p hp e x (w := meter X n l (.fin e) x) (B := 1) (meter_pos X ..).le
        zero_le_one (fun b h => SmallSec.fin (hb b h) e x)
    obtain ⟨d, hd, g, hg, he⟩ := toRep K e
    have move : fee X n l (.fin d) f (act g x) = fee X n l (.fin e) f x := by
      rw [fee, fee, hm g hg (.fin e) (.fin d) he, cov g hg]
      exact congrArg (· * _) (he _)
    rw [← move, ← sub_add_cancel f (t p d)]
    refine (fee_add_le X ..).trans <| max_le ?_ ((ht p hp d hd).2.2 _)
    refine (err p hp d hd _ (w := meter X n l (.fin d) (act g x)) (B := 1) (meter_pos X ..).le
      zero_le_one (fun b h => SmallSec.fin (hb b h) d _)).trans ?_
    rw [mul_one]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast p.prop.one_le))

/-- Local target in the unit ball. -/
def Target {p : Nat.Primes} (X : SAV.AV) (n l : ℕ) (act : AutC → X.pts → X.pts) (K : Amb)
    (e : Pad p) (a : X.pts → ℂ) : Prop :=
  a ∈ sec X n l ∧ Covariant act (K ⊔ padQ e) a ∧ ∀ x, fee X n l (.fin e) a x ≤ 1

/-- Approximation error is small relative to generating sections. -/
def Near {p : Nat.Primes} (X : SAV.AV) (n l : ℕ) (s : Set (X.pts → ℂ)) (e : Pad p)
    (f a : X.pts → ℂ) : Prop :=
  ∀ x {r : ℝ}, 0 ≤ r → (∀ b ∈ s, fee X n l (.fin e) b x ≤ r) →
    fee X n l (.fin e) (f - a) x ≤ (p.val : ℝ)⁻¹ ^ 2 * r

omit [MetricKit] in
theorem Near.uniform {Y : SAV.AV} {m k : ℕ} {act' : AutC → Y.pts → Y.pts} {K' : Amb} {B' : ℝ}
    {p : Nat.Primes} {s : Set (Y.pts → ℂ)} {e : Pad p} {f a : Y.pts → ℂ}
    (h : Near Y m k s e f a) (hb : ∀ b ∈ s, SmallSec Y m k act' K' B' b) (x : Y.pts) :
    fee Y m k (.fin e) (f - a) x ≤ (p.val : ℝ)⁻¹ ^ 2 := by
  rw [← mul_one ((p.val : ℝ)⁻¹ ^ 2)]
  exact h x zero_le_one (fun b hm => SmallSec.fin (hb b hm) e x)

theorem round_pair
    (hm : ∀ g, Fixes g K → ∀ w v : World, (∀ z, v.v (g z) = w.v z) →
      ∀ x, meter X n l v (act g x) = meter X n l w x)
    (s : Set (X.pts → ℂ)) (hs : sec X n l ≤ Submodule.span ℂ s)
    (hb : ∀ b ∈ s, SmallSec X n l act K B b)
    {p q : Nat.Primes} (hpq : p ≠ q)
    (a : Pad p → X.pts → ℂ) (b : Pad q → X.pts → ℂ)
    (ha : ∀ e, Target X n l act K e (a e)) (hc : ∀ e, Target X n l act K e (b e)) :
    ∃ f, SmallSec X n l act K
      (B + log (finrank ℂ (sec X n l)) + adelicCost K + (2 * log p.val + 2 * log q.val)) f ∧
      (∀ e, IsRep K e → Near X n l s e f (a e)) ∧
      (∀ e, IsRep K e → Near X n l s e f (b e)) := by
  classical
  let t := Function.update (Function.update (fun r (_ : Pad r) (_ : X.pts) => (0 : ℂ)) p a) q b
  have tp : t p = a := by simp [t, hpq]
  have tq : t q = b := by simp [t]
  obtain ⟨f, hf, h⟩ := round hm s hs hb {p,q} (fun _ => 2) t <| by
    intro r hr e _
    rcases Finset.mem_insert.mp hr with h|h
    · subst r
      rw [tp]
      exact ha e
    · obtain rfl := Finset.mem_singleton.mp h
      rw [tq]
      exact hc e
  refine ⟨f, ?_, ?_, ?_⟩
  · simpa only [Finset.sum_pair hpq, Nat.cast_ofNat] using hf
  · rw [← tp]
    exact h p (by simp)
  · rw [← tq]
    exact h q (by simp)

end SecRound

/-! ## Rounding on a twist (Seed.SecCRT, twist-free part) -/

theorem log_finrank_sec_le (X : SAV.AV) [X.Standard] (n l : ℕ) :
    log (finrank ℂ (sec X n l)) ≤ Fintype.card X.ι * log ((n : ℝ) ^ 2 * l + 1) := by
  rw [finrank_sec X]
  rcases Nat.eq_zero_or_pos (finrank ℂ (X.toPV.forms (n ^ 2 * l))) with hz|hp
  · rw [hz, Nat.cast_zero, log_zero]
    exact mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_left (by positivity)))
  · rw [← log_pow]
    apply log_le_log (by exact_mod_cast hp)
    exact_mod_cast finrank_forms_le X.toPV (n ^ 2 * l)

theorem Stable.meter_transport {X : SAV.AV} [X.Standard] [X.Algebraic] [MetricKit]
    {g : AutC} (hg : X.Stable g) {w v : World}
    (h : ∀ z, w.v (g z) = v.v z) (n l : ℕ) (x : X.pts) :
    meter X n l w (X.toPV.act g x) = meter X n l v x := by
  show X.weight w (n • X.toPV.act g x) ^ l = X.weight v (n • x) ^ l
  rw [← Met.St.act_nsmul hg, Met.Stable.weight_transport hg h]

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Adelic.AV
