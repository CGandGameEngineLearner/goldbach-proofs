import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U02Base
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U08MxRiCoreA2
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U13MxEvalB

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvMxU

local instance instCoeFunSlack_U14 : CoeFun Slack (fun _ => World → ℝ) := ⟨Slack.toFun⟩
local instance instOneSlack_U14 : One Slack := ⟨Sl.one⟩
local instance instMulSlack_U14 : Mul Slack := ⟨Sl.mul⟩
local instance instMaxSlack_U14 : Max Slack := ⟨Sl.sup⟩
local instance instPowSlack_U14 : Pow Slack ℕ := ⟨Sl.pow⟩
local instance instLESlack_U14 : LE Slack := ⟨fun a b => ∀ w, a w ≤ b w⟩
private lemma mul_apply' (c d : Slack) (w : World) : (c * d) w = c w * d w := rfl
private lemma sup_apply' (c d : Slack) (w : World) : (c ⊔ d) w = max (c w) (d w) := rfl
private lemma arch_apply' (r : ℝ) (w : World) : (Sl.arch r) w = max 1 (w.loss r) := rfl
private lemma le_alg (K : Amb) [NumberField K] : K ≤ alg := fun c hc => by
  obtain ⟨Q, hQ0, hQx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨c, hc⟩ : K)
  exact mem_algebraicClosure_iff.mpr ⟨Q, hQ0, by have := congrArg K.val hQx; simpa [Polynomial.aeval_def] using this⟩

/-!
# M13MxGridRI — Slx.bound, Eval.Short, and MX.GridRI.{Tests,Identities,Lift,Proof}
Proves `theorem gridRIKit` (parameterized cleanly over `hfin2 : ∀ X : AV, Finite (X.torsion 2)`
supplied by `BG2`'s `TorusKit`).
-/

section
noncomputable section

open OAI.NumberTheory.RankCircuits  Filter


namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

open OAI.NumberTheory.ShaFiniteness
open MvPowerSeries hiding X

lemma cofinite_v_le_one {x : ℂ} (hx : x ∈ alg) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, ∀ e : ℂ ≃+* Cp p, (World.fin e).v x ≤ 1 := by
  obtain ⟨c, hc⟩ := Sl.exists_majorant_v hx
  filter_upwards [Sl.cofinite c] with p hp e
  exact (hc (.fin e)).trans_eq (hp e)

/-! ### Eval/Short -/

private lemma le_exp_bound (s : Slack) (w : World) : s w ≤ Real.exp (Slx.bound s) :=
  (Slx.le_bound s w).trans (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))

private lemma pow_le_exp (s : Slack) (w : World) (i j : ℕ) :
    (s w ^ i) ^ j ≤ Real.exp ((Slx.bound s) * i * j) := by
  rw [mul_comm _ (j : ℝ), mul_comm _ (i : ℝ), Real.exp_nat_mul, Real.exp_nat_mul]
  rw [← pow_mul, ← pow_mul]
  exact pow_le_pow_left₀ (Sl.nonneg s w) (le_exp_bound s w) _

section ShortSec

variable [NNData] [EvalKit]
variable {X : AV} [X.Standard] [X.Algebraic] [NeZero X.g]
variable {K : Amb} {b : X.ι → ℂ} {l m n : ℕ}

lemma Conjectures.Bsd.ShaAvArenaV2.MX.Pole.packet_bound (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b) {x : X} {w : World} {D : ℝ}
    (hb : Budget X b ((2 ^ l : ℕ) • x) w D)
    (a : Atom X l m n) (d : Fin X.g →₀ ℕ) :
    w.v (MvPowerSeries.coeff d (packet X b l (m + n) x (atom X l m n a))) ≤
      evalRate (evalSlack X) l w D ^ (4 ^ l * m + n + d.degree) := by
  have he := (growthProps X).atom (.inl rfl) h hb a d 0
  simpa [pathPacket_lift] using he

lemma Conjectures.Bsd.ShaAvArenaV2.MX.Pole.integral_packet (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b) {x : X} {w : World}
    (hs : (evalSlack X) w = 1)
    (hb : X.size w ((2 ^ l : ℕ) • x) ≤ w.v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x)))
    (a : Atom X l m n) (d : Fin X.g →₀ ℕ) :
    w.v (MvPowerSeries.coeff d
      (packet X b l (m + n) x (atom X l m n a))) ≤ 1 := by
  simpa [evalRate, hs] using Conjectures.Bsd.ShaAvArenaV2.MX.Pole.packet_bound h (budget_one hb) a d

lemma Conjectures.Bsd.ShaAvArenaV2.MX.Pole.integral_atomEval (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b) {x : X} {w : World}
    (hs : (evalSlack X) w = 1)
    (hb : X.size w ((2 ^ l : ℕ) • x) ≤ w.v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x)))
    {ι : Type} {g : ι → X} (hg : ∀ i, (2 ^ l : ℕ) • g i = 0)
    (N : ℕ) (i) (a : Atom X l m n) :
    w.v (atomEval X b l m n N g x i a) ≤ 1 := by
  rw [atomEval_apply]
  apply Conjectures.Bsd.ShaAvArenaV2.MX.Pole.integral_packet h hs
  rwa [smul_add, hg, zero_add]

variable [MetricKit] {S : Set Nat.Primes}

lemma Conjectures.Bsd.ShaAvArenaV2.MX.Pole.short (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b)
    (hS : ∀ p ∉ S, ∀ e : ℂ ≃+* Cp p, evalSlack X (.fin e) = 1) (i) :
    Short K S (Slx.bound (evalSlack X)) (b i) :=
  { mem := h.mem i
    integral := fun e hp => (Conjectures.Bsd.ShaAvArenaV2.MX.Pole.bound' h _ i).trans_eq (hS _ hp e)
    bound := fun w => (Conjectures.Bsd.ShaAvArenaV2.MX.Pole.bound' h w i).trans (le_exp_bound _ w) }

lemma Conjectures.Bsd.ShaAvArenaV2.MX.Pole.short_packet [NNTheory] [PathKit] (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b)
    [NumberField K] (hX : X.Defined K)
    (hS : ∀ p ∉ S, ∀ e : ℂ ≃+* Cp p, evalSlack X (.fin e) = 1)
    {x : X} (hx : X.Rat K x) (he : (2 ^ l : ℕ) • x = 0)
    (a : Atom X l m n) (d : Fin X.g →₀ ℕ) :
    Short K S ((Slx.bound (evalSlack X)) * (l + 1) * (4 ^ l * m + n + d.degree))
      (MvPowerSeries.coeff d (packet X b l (m + n) x (atom X l m n a))) := by
  have hb (w : World) : Budget X b ((2 ^ l : ℕ) • x) w 1 := he.symm ▸ ⟨(pole_budget_zero h w).1, (pole_budget_zero h w).2⟩
  refine ⟨Conjectures.Bsd.ShaAvArenaV2.MX.Pole.packet_mem h hX hx a d, fun e hp => ?_, fun w => ?_⟩
  · simpa [evalRate, hS _ hp e] using Conjectures.Bsd.ShaAvArenaV2.MX.Pole.packet_bound h (hb (.fin e)) a d
  · refine (Conjectures.Bsd.ShaAvArenaV2.MX.Pole.packet_bound h (hb w) a d).trans ?_
    simpa [evalRate] using pow_le_exp (evalSlack X) w (l + 1) (4 ^ l * m + n + d.degree)

end ShortSec

/-! ### GridRI/Tests -/

namespace GridRI

abbrev Tests (X : AV) (K : Amb) :=
  {τ : X // τ ≠ 0 ∧ (2 : ℕ) • τ = 0 ∧ X.Rat K τ}

lemma finite_tests (hfin2 : ∀ X : AV, Finite {τ : X // (2 : ℕ) • τ = 0}) (X : AV) (K : Amb) :
    Finite (Tests X K) :=
  haveI := hfin2 X
  Finite.of_injective (fun t => (⟨t.val, t.property.2.1⟩ : {τ : X // (2 : ℕ) • τ = 0}))
    (fun _ _ h => Subtype.ext (congrArg (fun x : {τ : X // (2 : ℕ) • τ = 0} => x.val) h))

private def integers (K : Amb) (S : Set Nat.Primes) : Subring ℂ :=
  { carrier := {x | ∃ c, Short K S c x}, zero_mem' := ⟨0, .zero⟩, one_mem' := ⟨0, .one⟩,
    neg_mem' := by rintro _ ⟨_, h⟩; exact ⟨_, h.neg⟩,
    mul_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, h'⟩; exact ⟨_, h.mul h'⟩, add_mem' := by
      rintro _ _ ⟨_, h⟩ ⟨_, h'⟩
      exact ⟨_, (h.mono (le_max_left ..)).add (h'.mono (le_max_right ..))⟩ }

private lemma integers_mem {K : Amb} [NumberField K] {S : Set Nat.Primes}
    {x : ℂ} (hx : x ∈ K)
    (h : ∀ p ∉ S, ∀ e : ℂ ≃+* Cp p, (World.fin e).v x ≤ 1) :
    x ∈ integers K S := by
  obtain ⟨c, hc⟩ := Sl.exists_majorant_v (le_alg K hx)
  refine ⟨Real.log (Slx.bound c), hx, fun e hp => h _ hp e, fun w => ?_⟩
  rw [Real.exp_log (Slx.bound_pos c)]
  exact (hc w).trans (Slx.le_bound c w)

private lemma integers_uniform {K : Amb} {S : Set Nat.Primes}
    {ι : Type*} [Finite ι] {f : ι → ℂ} (h : ∀ i, f i ∈ integers K S) :
    ∃ c, ∀ i, Short K S c (f i) := by
  change ∀ i, ∃ c, Short K S c (f i) at h
  choose d hd using h
  obtain ⟨c, hc⟩ := (Set.finite_range d).bddAbove
  exact ⟨c, fun i => (hd i).mono (hc ⟨i, rfl⟩)⟩

variable (X : AV)

private lemma linear (x : X) (hx : x ≠ 0) :
    ∃ L : X.ι → ℂ, L ⬝ᵥ X.coord 0 = 1 ∧ L ⬝ᵥ X.coord x = 0 ∧
      ∀ K, X.Defined K → X.Rat K x → ∀ i, L i ∈ K := by
  have h : ∃ i j, X.coord 0 i * X.coord x j ≠ X.coord 0 j * X.coord x i := by
    by_contra! e
    have h0 : X.coord 0 (X.toPV.lead 0) = 1 := X.toPV.coord_lead 0
    have hcc : X.coord x = X.coord x (X.toPV.lead 0) • X.coord 0 := funext fun k => by
      have hk := e (X.toPV.lead 0) k; rw [h0, one_mul] at hk; rw [Pi.smul_apply, smul_eq_mul, mul_comm]; exact hk
    have hlt : ¬ X.toPV.lead x < X.toPV.lead 0 := fun h => by
      have := X.toPV.coord_lead x; rw [hcc, Pi.smul_apply, smul_eq_mul, PVX.coord_before X.toPV 0 h, mul_zero] at this
      exact zero_ne_one this
    have hgt : ¬ X.toPV.lead 0 < X.toPV.lead x := fun h => by
      have h1 : X.coord x (X.toPV.lead 0) = 0 := PVX.coord_before X.toPV x h
      have := X.toPV.coord_lead x; rw [hcc, Pi.smul_apply, smul_eq_mul, h1, zero_mul] at this
      exact zero_ne_one this
    have hl : X.toPV.lead x = X.toPV.lead 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
    have h1 : X.coord x (X.toPV.lead 0) = 1 := hl ▸ X.toPV.coord_lead x
    exact hx.symm (X.toPV.coord_injective (by rw [hcc, h1, one_smul]))
  obtain ⟨i, j, hij⟩ := h
  let d := X.coord x j * X.coord 0 i - X.coord x i * X.coord 0 j
  have hd : d ≠ 0 := by
    unfold d
    rw [sub_ne_zero, mul_comm, mul_comm (X.coord x i)]
    exact hij
  refine ⟨d⁻¹ • (Pi.single i (X.coord x j) - Pi.single j (X.coord x i)), ?_, ?_, ?_⟩
  · simpa [smul_dotProduct, sub_dotProduct] using inv_mul_cancel₀ hd
  · simp [smul_dotProduct, sub_dotProduct, mul_comm]
  · intro K hX hx k
    refine K.mul_mem (K.inv_mem (K.sub_mem (K.mul_mem (hx j) ((fun i => Gal.mem_iff_fixed.mpr fun g hg => by
    have hz : X.toPV.act g 0 = 0 := by have e := (hX hg).act_add 0 0; rw [add_zero] at e; exact add_left_cancel (e.symm.trans (add_zero _).symm)
    rw [← (hX hg).toStable.coord_act, hz]) i))
      (K.mul_mem (hx i) ((fun i => Gal.mem_iff_fixed.mpr fun g hg => by
    have hz : X.toPV.act g 0 = 0 := by have e := (hX hg).act_add 0 0; rw [add_zero] at e; exact add_left_cancel (e.symm.trans (add_zero _).symm)
    rw [← (hX hg).toStable.coord_act, hz]) j)))) (K.sub_mem ?_ ?_)
    · rw [Pi.single_apply]; split; exact hx _; exact K.zero_mem
    · rw [Pi.single_apply]; split; exact hx _; exact K.zero_mem

theorem expansion_short (hfin2 : ∀ X : AV, Finite {τ : X // (2 : ℕ) • τ = 0})
    [MetricKit] [X.Standard] [X.Algebraic]
    (R : Type*) [CommRing R] [Algebra ℂ R] :
    ∃ S : Set Nat.Primes, S.Finite ∧
      ∀ (K : Amb) [NumberField K] [Fintype (Tests X K)] (b : X.ι → ℂ),
      X.Defined K → Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b →
      ∀ l m : ℕ, m = Fintype.card (Fin l × Tests X K) →
      ∃ L : Tests X K → X.ι → ℂ,
        (∀ t, L t ⬝ᵥ X.coord 0 = 1) ∧
        (∀ t, L t ⬝ᵥ X.coord t.val = 0) ∧
        ∃ c, Expansion X R l m b L c ∧
          ∃ d, ∀ a t, Short K S d (c a t) := by
  have hX : X.Defined alg := by
    obtain ⟨F, _, hF⟩ := AV.Algebraic.exists_defined (X := X)
    exact fun g hg => hF (fun z hz => hg z (le_alg F hz))
  choose L L0 Lt Lmem using fun t : Tests X alg => linear X t.val t.property.1
  let good (p : Nat.Primes) :=
    (∀ e : ℂ ≃+* Cp p, X.slack (.fin e) = 1) ∧
      ∀ t i (e : ℂ ≃+* Cp p), (World.fin e).v (L t i) ≤ 1
  let S := {p | ¬good p}
  refine ⟨S, eventually_cofinite.mp ?_, ?_⟩
  · haveI := finite_tests hfin2 X alg
    refine (Sl.cofinite X.slack).and (eventually_all.mpr fun t => eventually_all.mpr fun i => ?_)
    exact cofinite_v_le_one (Lmem t alg hX t.property.2.2 i)
  intro K _ _ b hK hb l m hm
  let atAlg (t : Tests X K) : Tests X alg :=
    ⟨t.val, t.property.1, t.property.2.1, fun i => le_alg K (t.property.2.2 i)⟩
  refine ⟨fun t => L (atAlg t), fun _ => L0 _, fun t => Lt (atAlg t), ?_⟩
  have gp (p) (hp : p ∉ S) : good p := not_not.mp hp
  obtain ⟨c, he, hc⟩ := expansion X R (integers K S) l m hm b (fun t => L (atAlg t))
    (fun i d => integers_mem ((Gal.mem_iff_fixed.mpr fun g hg => by have hm := congrArg (fun p : MvPolynomial X.ι ℂ => p.coeff d) ((AVX.law_spec X).mulPoly_map g (hK hg) 2 i); simpa [MvPolynomial.coeff_map, AV.dup, AV.mulPoly, AV.addPoly] using hm)) (fun p hp e =>
      (av_dup_coeff_le X _ i d).trans_eq ((gp p hp).1 e)))
    (fun i j d => integers_mem ((Gal.mem_iff_fixed.mpr fun g hg => by have hm := congrArg (fun p : MvPolynomial (X.toPV.prod X.toPV).ι ℂ => p.coeff d) ((AVX.law_spec X).addPoly_map g (hK hg) i j); simpa [MvPolynomial.coeff_map, AV.dup, AV.mulPoly, AV.addPoly] using hm)) (fun p hp e =>
      (av_addPoly_coeff_le X _ i j d).trans_eq ((gp p hp).1 e)))
    (fun i => integers_mem (hb.mem i) (fun p hp e => by
      refine (hb.bound _ _).trans ?_
      simpa [World.loss, (gp p hp).1 e, av_weight_zero X] using av_weight_upper X (.fin e) 0))
    (fun t i => integers_mem (Lmem (atAlg t) K hK t.property.2.2 i)
      (fun p hp e => (gp p hp).2 _ _ e))
  obtain ⟨d, hd⟩ := integers_uniform (f := Function.uncurry c) (fun _ => hc ..)
  exact ⟨c, he, d, fun a t => hd (a, t)⟩

/-! ### GridRI/Identities -/

section Identities

open Cone

variable [X.Standard] {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]

lemma contract_coord (L : X.ι → ℂ) (p q : X.Inf R) (r s : R) (i : X.ι) :
    contract X L (r • p.coord) (s • q.coord) i =
      (r * s) ^ 2 * (p.para q * (p + q).coord i) * dot X L (p - q).coord := by
  rw [← dot_smul, contract]
  congr 1
  funext j
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, pair_smul, pair_coord]

lemma contract_diag {L : X.ι → ℂ} (h : L ⬝ᵥ X.coord 0 = 1)
    (p : X.Inf R) (r : R) :
    contract X L (r • p.coord) (r • p.coord) = step X (r • p.coord) := by
  funext i
  rw [contract_coord, sub_self, ← PV.Inf.lift_zero, dot_lift, h, map_one, mul_one,
    p.para_self, ← pow_two, ← pow_mul, step_smul, step_coord, two_smul]
  rfl

variable (l : ℕ) (b : X.ι → ℂ)

lemma factor_diag {L : X.ι → ℂ} (h : L ⬝ᵥ X.coord 0 = 1)
    (k : Fin l) (p : X.Inf R) :
    factor X b L k p.coord p.coord = dot X b (iter X l p.coord) ^ 2 := by
  rw [factor, iter_coord, contract_diag X h, ← iter_coord, ← iter_succ,
    ← iter_add, Nat.sub_add_cancel k.isLt]

lemma factor_zero {L : X.ι → ℂ} {t : X} (h : L ⬝ᵥ X.coord t = 0)
    (k : Fin l) (p q : X.Inf R) (hit : (2 ^ k.val : ℕ) • (p - q) = X.lift t) :
    factor X b L k p.coord q.coord = 0 := by
  have : contract X L (iter X k.val p.coord) (iter X k.val q.coord) = 0 := by
    funext i
    rw [iter_coord, iter_coord, contract_coord, ← smul_sub, hit, dot_lift,
      h, map_zero, mul_zero, Pi.zero_apply]
  rw [factor, this, iter_all_zero, dot_zero, zero_pow (by decide : 2 ≠ 0)]

variable {K : Amb}

omit [X.Standard] in
private lemma hit (hX : X.Defined K)
    {x : X} (hx : x ≠ 0) (hr : X.Rat K x) (hz : (2 ^ l : ℕ) • x = 0) :
    ∃ (k : Fin l) (t : Tests X K), (2 ^ k.val : ℕ) • x = t.val := by
  induction l with
  | zero => exact (hx (by simpa using hz)).elim
  | succ l ih =>
    by_cases h : (2 ^ l : ℕ) • x = 0
    · obtain ⟨k, t, e⟩ := ih h
      exact ⟨k.castSucc, t, e⟩
    · rw [pow_succ', mul_smul] at hz
      exact ⟨Fin.last _, ⟨_, h, hz, (fun j => Gal.mem_iff_fixed.mpr fun g' hg' => by
        have hx : X.toPV.act g' x = x := X.toPV.coord_injective (funext fun k => by rw [(hX hg').toStable.coord_act, hg' _ (hr k)])
        have hz : X.toPV.act g' 0 = 0 := by have e0 := (hX hg').act_add 0 0; rw [add_zero] at e0; exact add_left_cancel (e0.symm.trans (add_zero _).symm)
        have hns : ∀ m : ℕ, X.toPV.act g' (m • _) = m • _ := fun m => by
          induction m with
          | zero => simpa using hz
          | succ m ih => rw [succ_nsmul, (hX hg').act_add, ih, hx, ← succ_nsmul]
        rw [← (hX hg').toStable.coord_act, hns])⟩, rfl⟩

variable [Fintype (Tests X K)] {L : Tests X K → X.ι → ℂ}

lemma separator_diag (hL : ∀ t, L t ⬝ᵥ X.coord 0 = 1) (p : X.Inf R) :
    separator X l b L p.coord p.coord =
      (dot X b (iter X l p.coord) ^ 2) ^ Fintype.card (Fin l × Tests X K) := by
  simp only [separator, factor_diag X l b (hL _), Finset.prod_const, Finset.card_univ]

lemma separator_zero (hX : X.Defined K)
    (hL : ∀ t, L t ⬝ᵥ X.coord t.val = 0)
    {x : X} (hx : x ≠ 0) (hr : X.Rat K x) (hz : (2 ^ l : ℕ) • x = 0)
    (p q : X.Inf R) (hpq : p - q = X.lift x) :
    separator X l b L p.coord q.coord = 0 := by
  obtain ⟨k, t, e⟩ := hit X l hX hx hr hz
  refine Finset.prod_eq_zero (Finset.mem_univ (k, t)) (factor_zero X l b (hL t) k p q ?_)
  rw [hpq, ← PV.Inf.lift_nsmul, e]

end Identities

/-! ### GridRI/Lift -/

section Lift

variable {σ I U V : Type} [Fintype U] [Fintype V]
variable {w : σ → ℕ} {N : ℕ}
variable (A : I → U → MvPowerSeries σ ℂ) (B : V → MvPowerSeries σ ℂ)

def down (w : σ → ℕ) (N : ℕ) (B : V → MvPowerSeries σ ℂ) : Matrix (Taylor.idx w N) V ℂ :=
  Matrix.of fun d b => coeff d.val (B b)

def up (w : σ → ℕ) (N : ℕ) (A : I → U → MvPowerSeries σ ℂ) (B : V → MvPowerSeries σ ℂ) :
    Matrix (I × Taylor.idx w N) (U × V) ℂ :=
  Matrix.of fun row col => coeff row.2.val (A row.1 col.1 * B col.2)

variable [Fintype (Taylor.idx w N)] [DecidableEq σ]

private theorem solve (D : Matrix V (Taylor.idx w N) ℂ) (h : down w N B * D = 1)
    (p : MvPowerSeries σ ℂ) :
    Taylor.cut w N (∑ b, B b * C (∑ d, D b d * coeff d.val p)) = Taylor.cut w N p := by
  refine (Taylor.cut_eq_cut_iff ..).2 fun d hd => ?_
  simp only [map_sum, coeff_mul_C, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  let r : Taylor.idx w N := ⟨d, hd⟩
  calc
    _ = ∑ t, (down w N B * D) r t * coeff t.val p := by
      simp only [Matrix.mul_apply, down, Matrix.of_apply, r, Finset.sum_mul]
    _ = _ := by simp [h, Matrix.one_apply, r]

variable [DecidableEq I] (c : U → U → ℂ)

def Separates : Prop :=
  ∀ i j, (∑ a, A i a * ∑ t, C (c a t) * A j t) = if i = j then 1 else 0

private def target (j : I) (s : Taylor.idx w N) (a : U) : MvPowerSeries σ ℂ :=
  (∑ t, C (c a t) * A j t) * monomial s.val 1

private def solution (D : Matrix V (Taylor.idx w N) ℂ) (j : I) (s : Taylor.idx w N) (a : U) (b : V) : ℂ :=
  ∑ d, D b d * coeff d.val (target A c j s a)

private theorem lift (hsep : Separates A c)
    (D : Matrix V (Taylor.idx w N) ℂ) (hD : down w N B * D = 1)
    (P : ℂ → Prop) (hP : ∀ j s a b, P (solution A c D j s a b)) :
    HasRI P (up w N A B) := by
  refine HasRI.of_columns fun ⟨j, s⟩ =>
    ⟨fun k => solution A c D j s k.1 k.2, fun _ => hP .., ?_⟩
  rintro ⟨i, r⟩
  have hc :
      Taylor.cut w N (∑ a, A i a * ∑ b, B b * C (solution A c D j s a b)) =
        Taylor.cut w N (if i = j then monomial s.val 1 else 0) := by
    calc
      _ = Taylor.cut w N (∑ a, A i a * target A c j s a) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold solution
        rw [map_mul, map_mul, solve B D hD]
      _ = _ := by
        simp only [target, ← mul_assoc, ← Finset.sum_mul, hsep i j]
        split <;> simp
  have he := (Taylor.cut_eq_cut_iff ..).1 hc r.val r.property
  simp only [Finset.mul_sum, ← mul_assoc, map_sum, coeff_mul_C] at he
  rw [Fintype.sum_prod_type]
  refine he.trans ?_
  by_cases h : i = j
  · simp [h, coeff_monomial]
  · simp [h]

omit [Fintype (Taylor.idx w N)] [DecidableEq σ] [DecidableEq I] in
private theorem coeff_target (j : I) (s d : Taylor.idx w N) (a : U) :
    coeff d.val (target A c j s a) = 0 ∨
    ∃ t : Taylor.idx w N, coeff d.val (target A c j s a) =
      ∑ u, c a u * coeff t.val (A j u) := by
  unfold target
  rw [coeff_mul_monomial]
  split
  case isFalse => exact Or.inl rfl
  case isTrue h =>
    have hd : (d.val - s.val).weight w ≤ N := by
      apply le_trans _ d.property
      have := congrArg (Finsupp.weight w) (tsub_add_cancel_of_le h)
      rw [map_add] at this
      exact Nat.le.intro this
    right
    exact ⟨⟨_, hd⟩, by simp only [mul_one, map_sum, coeff_C_mul]⟩

theorem lift_integral (hsep : Separates A c) (R : Subring ℂ)
    (hc : ∀ a t, c a t ∈ R)
    (hA : ∀ i a (d : Taylor.idx w N), coeff d.val (A i a) ∈ R)
    (hB : HasRI (· ∈ R) (down w N B)) :
    HasRI (· ∈ R) (up w N A B) := by
  obtain ⟨D, hD, h⟩ := hB
  refine lift A B c hsep D hD _ fun j s a b => ?_
  refine R.sum_mem fun d _ => R.mul_mem (h b d) ?_
  rcases coeff_target A c j s d a with e | ⟨t, e⟩
  · exact e ▸ R.zero_mem
  · rw [e]
    exact R.sum_mem fun u _ => R.mul_mem (hc ..) (hA j u t)

theorem lift_short (hsep : Separates A c)
    {K : Amb} {S : Set Nat.Primes}
    {ca cb cc cu cj : ℝ}
    (hu : (Fintype.card U : ℝ) ≤ Real.exp cu)
    (hj : (Fintype.card (Taylor.idx w N) : ℝ) ≤ Real.exp cj)
    (hc : ∀ a t, Short K S cc (c a t))
    (hA : ∀ i a (d : Taylor.idx w N), Short K S ca (coeff d.val (A i a)))
    (hB : HasRI (Short K S cb) (down w N B)) :
    HasRI (Short K S (cb + (cc + ca + cu) + cj)) (up w N A B) := by
  obtain ⟨D, hD, h⟩ := hB
  refine lift A B c hsep D hD _ fun j s a b => ?_
  refine Short.sum_univ hj fun d => (h b d).mul ?_
  rcases coeff_target A c j s d a with e | ⟨t, e⟩
  · exact e ▸ Short.zero
  · rw [e]
    exact Short.sum_univ hu fun u => (hc ..).mul (hA j u t)

end Lift

/-! ### GridRI/Proof -/

section Proof

variable [NNData] (X : AV) (b : X.ι → ℂ) (l m : ℕ) {I : Type} (g : I → X)

private def words (x : X) (i : I) (a : Upstairs X l m) : MvPowerSeries (Fin X.g) ℂ :=
  packet X b l (m + 0) (g i + x) (atom X l m 0 (a, Fin.elim0))

variable [X.Standard]

private lemma words_eq (x : X) (i : I) (a : Upstairs X l m) :
    let p := packetPoint X l (g i + x)
    words X b l m g x i a =
      (∏ j, p.coord (a j)) * (p.form (4 ^ l) (frame X b l))⁻¹ ^ m := by
  rw [words, packet, frameEval_atom]
  simp

private lemma split_eval [PathKit]
    (hg : ∀ i, (2 ^ l : ℕ) • g i = 0) (x : X) (n N : ℕ) :
    atomEval X b l m n N g x =
      up X.wt N (words X b l m g x)
        (wordSeries X b (X.lift ((2 ^ l : ℕ) • x) + X.param.arc 0)) := by
  ext i a
  rw [atomEval_apply, up, Matrix.of_apply, words_eq, wordSeries, packet,
    frameEval_atom, nsmul_packetPoint, smul_add, hg, zero_add]

omit [NNData] in
private lemma dot_eq (p : X.Arc (Fin X.g)) :
    Cone.dot X b (Cone.iter X l p.coord) = p.form (4 ^ l) (frame X b l) := by
  rw [Cone.iter_coord, Cone.dot_smul, form_frame]
  rfl

private lemma separates [DecidableEq I] {K : Amb} [Fintype (Tests X K)]
    (hX : X.Defined K)
    (hm : m = Fintype.card (Fin l × Tests X K))
    (hi : Function.Injective g) (hg : ∀ i, (2 ^ l : ℕ) • g i = 0)
    (hr : ∀ i, X.Rat K (g i))
    {L : Tests X K → X.ι → ℂ} (h0 : ∀ t, L t ⬝ᵥ X.coord 0 = 1)
    (ht : ∀ t, L t ⬝ᵥ X.coord t.val = 0)
    {c} (hc : Expansion X (MvPowerSeries (Fin X.g) ℂ) l m b L c)
    (x : X) (hx : b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x) ≠ 0) :
    Separates (words X b l m g x) c := by
  let p (i) := packetPoint X l (g i + x)
  let f (i) := (p i).form (4 ^ l) (frame X b l)
  have hu (i) : IsUnit (f i) := by
    refine form_frame_unit X b l _ ?_
    simpa [p, smul_add, hg] using hx
  intro i j
  trans separator X l b L (p i).coord (p j).coord * ((f i)⁻¹ * (f j)⁻¹) ^ m
  · rw [hc, mul_pow]
    simp only [words_eq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    dsimp [f, p]
    ring
  split_ifs with hij
  · subst j
    rw [separator_diag X l b h0, ← hm, dot_eq, ← mul_pow, pow_two,
      mul_mul_mul_comm, series_cancel (hu i), one_mul, one_pow]
  · rw [separator_zero X l b hX ht (sub_ne_zero.mpr (hi.ne hij)) ((fun k => Gal.mem_iff_fixed.mpr fun g' hg' => by
      have hi' : X.toPV.act g' (g i) = g i := X.toPV.coord_injective (funext fun q => by rw [(hX hg').toStable.coord_act, hg' _ (hr i q)])
      have hj' : X.toPV.act g' (g j) = g j := X.toPV.coord_injective (funext fun q => by rw [(hX hg').toStable.coord_act, hg' _ (hr j q)])
      have hz : X.toPV.act g' 0 = 0 := by have e0 := (hX hg').act_add 0 0; rw [add_zero] at e0; exact add_left_cancel (e0.symm.trans (add_zero _).symm)
      have hn : X.toPV.act g' (-(g j)) = -(g j) := by
        have e := (hX hg').act_add (g j) (-(g j))
        rw [add_neg_cancel, hz, hj'] at e
        exact eq_neg_of_add_eq_zero_right e.symm
      rw [← (hX hg').toStable.coord_act, sub_eq_add_neg, (hX hg').act_add, hi', hn]))
      (by rw [smul_sub, hg, hg, sub_self]), zero_mul]
    dsimp [p]
    rw [packetPoint, packetPoint, add_sub_add_right_eq_sub,
      ← PV.Inf.lift_sub, add_sub_add_right_eq_sub]

private lemma tighten (m T e r : ℕ) (hT : 0 < T) :
    ∀ᶠ n : ℕ in atTop,
      ∀ N, T * N ≤ (T - 1) * e * (m + n) → N + r * e ≤ n * e := by
  filter_upwards [eventually_ge_atTop ((T - 1) * m + T * r)] with n hn N hN
  suffices T * (N + r * e) ≤ T * (n * e) from Nat.le_of_mul_le_mul_left this hT
  have h1 : (T - 1) * e * (m + n) + T * r * e ≤ T * n * e := by
    have : (T - 1) * (m + n) + T * r ≤ T * n := by
      have hTn : (T - 1) * n + n = T * n := by
        calc (T - 1) * n + n = (T - 1 + 1) * n := by ring
          _ = T * n := by rw [Nat.sub_add_cancel hT]
      nlinarith
    calc (T - 1) * e * (m + n) + T * r * e
        = ((T - 1) * (m + n) + T * r) * e := by ring
      _ ≤ (T * n) * e := Nat.mul_le_mul_right e this
      _ = T * n * e := rfl
  calc T * (N + r * e) = T * N + T * r * e := by ring
    _ ≤ (T - 1) * e * (m + n) + T * r * e := Nat.add_le_add_right hN _
    _ ≤ T * n * e := h1
    _ = T * (n * e) := by ring

private lemma card_bound [NNData] (X : AV) (N : ℕ) :
    (Fintype.card (Taylor.idx X.wt N) : ℝ) ≤ Real.exp (X.g * (N : ℝ)) := by
  let f : Taylor.idx X.wt N → Fin X.g → Fin (N + 1) :=
    fun d i => ⟨d.val i, Nat.lt_succ_of_le (d.val.le_degree i |>.trans
      ((Taylor.degree_le_weight X.wt_pos d.val).trans d.property))⟩
  have hf : Function.Injective f := fun _ _ h =>
    Taylor.idx.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  calc
    _ ≤ ((N : ℝ) + 1) ^ X.g := by
      have h := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fun, Fintype.card_fin] at h
      exact_mod_cast h
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

private lemma cost_bound {b s e g l T n N r d u : ℝ}
    (hb : 0 ≤ b) (hs : 0 ≤ s) (he : 0 ≤ e) (hg : 0 ≤ g)
    (hl : 0 ≤ l) (hn : 0 ≤ n) (hN : N ≤ n * e)
    (hr : d + s * (l + 1) * r + u ≤ n) :
    b * T ^ 4 * n + (d + s * (l + 1) * (r + N) + u) + g * N ≤
      (1 + b + s * e + g * e) * (T ^ 4 + l + 1) * n := by
  calc
    _ = d + s * (l + 1) * r + u + b * T ^ 4 * n + s * (l + 1) * N + g * N := by ring
    _ ≤ n + b * T ^ 4 * n + s * (l + 1) * (n * e) + g * (n * e) := by gcongr
    _ ≤ _ := by rw [← sub_nonneg]; ring_nf; positivity

private lemma exceptional {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p)
    {A B : Set Nat.Primes} (ha : A.Finite) (hb : B.Finite) :
    ∃ S : Set Nat.Primes, S.Finite ∧ A ⊆ S ∧ B ⊆ S ∧ ∀ p ∉ S, P p :=
  ⟨(A ∪ B) ∪ {p | ¬P p}, (ha.union hb).union (eventually_cofinite.mp h),
    fun _ hp => .inl (.inl hp), fun _ hp => .inl (.inr hp),
    fun _ hp => not_not.mp fun e => hp (.inr e)⟩

end Proof

end GridRI

open GridRI in
/-- Global short and local integral right inverses on a grid. -/
theorem gridRIKit
    (hfin2 : ∀ X : AV, Finite {τ : X // (2 : ℕ) • τ = 0})
    [NNData] [NNTheory] [MetricKit] [PathKit] [EvalKit]
    [WordKit] [WordLocalKit] :
    GridRIKit where
  exists_ri X _ _ _ F _ hF := by
    obtain ⟨_, h₁, c, hc, origin⟩ := WordKit.origin X F hF
    obtain ⟨_, h₂, expansion⟩ := expansion_short X hfin2 (MvPowerSeries (Fin X.g) ℂ)
    obtain ⟨S, hS, s₁, s₂, good⟩ := exceptional
      ((Sl.cofinite (evalSlack X)).and (WordLocalKit.translated X)) h₁ h₂
    let s := (Slx.bound (evalSlack X))
    have hs : 0 ≤ s := (Slx.bound_pos (evalSlack X)).le
    refine ⟨S, hS, 1 + c + s * X.e + X.g * X.e, by positivity, ?_⟩
    intro K _ b hK hb l I _ g hi hg hr
    have hX : X.Defined K := fun _ hg' => hF (fun _ hz => hg' _ (hK hz))
    haveI := finite_tests hfin2 X K
    letI := Fintype.ofFinite (Tests X K)
    let m := Fintype.card (Fin l × Tests X K)
    obtain ⟨L, h0, ht, D, hD, d, hd⟩ := expansion K b hX hb l m rfl
    have sep := separates X b l m g hX rfl hi hg hr h0 ht hD
    have hshort (a t) : Short K S d (D a t) := (hd a t).scale le_rfl s₂
    let u : ℝ := Fintype.card (Upstairs X l m)
    have hu : (Fintype.card (Upstairs X l m) : ℝ) ≤ Real.exp u :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
    refine ⟨m, fun T hT => ?_⟩
    filter_upwards [origin K b hK hb m T hT, tighten m T X.e (X.jetSlack + 2) hT,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop
        (d + s * (l + 1) * (4 ^ l * m) + u)] with n ho ht' hcost N hN
    constructor
    · rw [split_eval X b l m g hg, smul_zero, PV.Inf.lift_zero, zero_add]
      have hn : (N : ℝ) ≤ n * (X.e : ℝ) := by
        exact_mod_cast Nat.le_of_add_right_le (ht' N hN)
      refine (lift_short _ _ _ (sep 0 (by rw [smul_zero, hb.zero]; exact one_ne_zero))
        hu (card_bound X N) hshort ?_
        ((ho N hN).mono (fun _ h => h.scale le_rfl s₁))).mono
        (fun _ h => h.mono (cost_bound hc hs (by positivity) (by positivity) (by positivity)
          (by positivity) hn hcost))
      intro i a t
      rw [words, add_zero (g i)]
      refine (Conjectures.Bsd.ShaAvArenaV2.MX.Pole.short_packet hb hX (fun p hp => (good p hp).1) (hr i) (hg i) _ _).mono ?_
      rw [Nat.cast_zero, add_zero]
      change s * _ * _ ≤ _
      gcongr
      exact (Taylor.degree_le_weight X.wt_pos _).trans t.property
    · intro p hp e x hx
      obtain ⟨unit, transl⟩ := good p hp
      have hint (i) := (Conjectures.Bsd.ShaAvArenaV2.MX.Pole.bound' hb (.fin e) i).trans_eq (unit e)
      rw [split_eval X b l m g hg]
      refine lift_integral _ _ _ (sep x (budget_one hx).ne)
        ({ carrier := {z : ℂ | ‖e z‖ ≤ 1}, zero_mem' := by simp, one_mem' := by simp,
           neg_mem' := fun hz => by simpa using hz,
           mul_mem' := fun hz hw => by simpa [map_mul, norm_mul] using mul_le_one₀ hz (norm_nonneg _) hw, add_mem' := fun hz hw => by change ‖e (_ + _)‖ ≤ 1; rw [map_add]; exact (PadicComplex.isNonarchimedean ..).trans (max_le hz hw) } : Subring ℂ)
        (fun a t => (hshort a t).integral e hp) ?_
        ((transl e b _ hint hx n N).2 (ht' N hN))
      intro i a t
      exact Conjectures.Bsd.ShaAvArenaV2.MX.Pole.integral_atomEval hb (unit e) hx hg N (i, t) (a, Fin.elim0)

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
