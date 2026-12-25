import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M07CI
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M18MarkLinear
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M19aArcUniq
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M19bGalois

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Layer 5/5 (part 2): Inf.Action/ActEval, Params.rat_arc_zero, Good, Robust, Setup, PacketArith.

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open Filter MvPowerSeries

namespace MarkSetup

/-! ### Conjugation on arcs and evaluations (`Inf.Action`, `Inf.ActEval`) -/

def arcRat {X : SAV.PV} {σ : Type*} (p : Arc X σ) (K : Amb) : Prop :=
  ∀ i d, coeff d (p.coord i) ∈ K

def arcAct {X : SAV.PV} {σ : Type*} (p : Arc X σ) (g : AutC) : Arc X σ :=
  open Classical in
  if h : ∃ q : Arc X σ, ∀ i, q.coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i)
  then h.choose else p

lemma arcAct_eq {X : SAV.PV} {σ : Type*} {p q : Arc X σ} {g : AutC}
    (h : ∀ i, q.coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i)) :
    arcAct p g = q := by
  unfold arcAct
  split_ifs with he
  · exact MarkGal.inf_ext (fun i => (he.choose_spec i).trans (h i).symm)
  · exact (he ⟨q, h⟩).elim

lemma map_series_algebraMap {σ : Type*} (g : AutC) (c : ℂ) :
    MvPowerSeries.map (g : ℂ →+* ℂ) (algebraMap ℂ (MvPowerSeries σ ℂ) c) =
      algebraMap ℂ (MvPowerSeries σ ℂ) (g c) := by
  simp [MvPowerSeries.algebraMap_apply]

lemma map_aeval_inv {ι R : Type*} [CommRing R] [Algebra ℂ R] (g : AutC)
    (f : R →+* R) (hf : ∀ c, f (algebraMap ℂ R c) = algebraMap ℂ R (g c))
    (v : ι → R) (P : MvPolynomial ι ℂ) :
    MvPolynomial.aeval (fun i => f (v i)) P =
      f (MvPolynomial.aeval v (MvPolynomial.map (g.symm : ℂ →+* ℂ) P)) := by
  rw [MvPolynomial.map_aeval, MvPolynomial.eval₂Hom_map_hom,
    show (f.comp (algebraMap ℂ R)).comp (g.symm : ℂ →+* ℂ) = algebraMap ℂ R from
      RingHom.ext fun c => by
        change f (algebraMap ℂ R (g.symm c)) = _
        rw [hf, g.apply_symm_apply]]
  rfl

lemma act_lead {X : SAV.PV} {g : AutC} (hg : X.Stable g) (x : X.pts) :
    X.lead (X.act g x) = X.lead x := by
  letI := X.ord
  have norm_uniq {u : X.ι → ℂ} {i j : X.ι}
      (h : u i = 1 ∧ ∀ k < i, u k = 0) (k : u j = 1 ∧ ∀ l < j, u l = 0) : i = j := by
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (one_ne_zero (h.1.symm.trans (k.2 _ h'))).elim
    · exact h'
    · exact (one_ne_zero (k.1.symm.trans (h.2 _ h'))).elim
  refine norm_uniq (X.normalized (X.act g x)).choose_spec ⟨?_, ?_⟩
  · rw [hg.coord_act, SAV.PV.coord_lead, map_one]
  · intro j hj
    rw [hg.coord_act, SAV.PV.coord_before X x hj, map_zero]

lemma act_ev {X : SAV.PV} {g : AutC} (hg : X.Stable g) (P : MvPolynomial X.ι ℂ) (x : X.pts) :
    X.ev P (X.act g x) = g (X.ev (MvPolynomial.map (g.symm : ℂ →+* ℂ) P) x) := by
  change MvPolynomial.aeval (X.coord (X.act g x)) P = _
  rw [show X.coord (X.act g x) = fun i => g (X.coord x i) from funext (hg.coord_act x)]
  exact map_aeval_inv g (g : ℂ →+* ℂ) (fun _ => rfl) (X.coord x) P

private lemma arcAct_spec {X : SAV.PV} {σ : Type*} (p : Arc X σ) {g : AutC} (hg : X.Stable g) :
    (arcAct p g).base = X.act g p.base ∧
    ∀ i, (arcAct p g).coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i) := by
  let q : Arc X σ :=
    { base := X.act g p.base
      coord := fun i => MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i)
      reduce := fun i => by
        change constantCoeff (MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i)) = X.coord (X.act g p.base) i
        rw [constantCoeff_map, show constantCoeff (p.coord i) = X.coord p.base i from p.reduce i,
            hg.coord_act]; rfl
      norm := by rw [act_lead hg, p.norm, map_one]
      vanish := by
        intro d P hp h
        rw [map_aeval_inv g _ (map_series_algebraMap g), p.vanish (hp.map _) _, map_zero]
        intro x
        have e : X.ev P (X.act g x) = 0 := by
          change MvPolynomial.aeval _ P = _; simpa using h (X.act g x)
        rw [act_ev hg, RingEquiv.map_eq_zero_iff] at e
        change MvPolynomial.aeval _ _ = _ at e
        simpa using e }
  rw [show arcAct p g = q from arcAct_eq fun _ => rfl]
  exact ⟨rfl, fun _ => rfl⟩

lemma arcAct_base {X : SAV.PV} {σ : Type*} (p : Arc X σ) {g : AutC} (hg : X.Stable g) :
    (arcAct p g).base = X.act g p.base := (arcAct_spec p hg).1

lemma arcAct_coord {X : SAV.PV} {σ : Type*} (p : Arc X σ) {g : AutC} (hg : X.Stable g) (i : X.ι) :
    (arcAct p g).coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i) := (arcAct_spec p hg).2 i

lemma arcAct_aeval {X : SAV.PV} {σ : Type*} (p : Arc X σ) {g : AutC} (hg : X.Stable g)
    (P : MvPolynomial X.ι ℂ) :
    MvPolynomial.aeval (arcAct p g).coord P =
      MvPowerSeries.map (g : ℂ →+* ℂ) (MvPolynomial.aeval p.coord (MvPolynomial.map (g.symm : ℂ →+* ℂ) P)) := by
  rw [show (arcAct p g).coord = fun i => _ from funext (arcAct_coord p hg)]
  exact map_aeval_inv g _ (map_series_algebraMap g) _ _

lemma map_series_inverse {σ : Type*} (g : AutC) (r : MvPowerSeries σ ℂ) :
    MvPowerSeries.map (g : ℂ →+* ℂ) (Ring.inverse r) =
      Ring.inverse (MvPowerSeries.map (g : ℂ →+* ℂ) r) := by
  by_cases hu : IsUnit r
  · obtain ⟨u, rfl⟩ := hu
    rw [Ring.inverse_unit]
    exact (Ring.inverse_unit (u.map (MvPowerSeries.map (σ := σ) (g : ℂ →+* ℂ)).toMonoidHom)).symm
  · have hmu : ¬ IsUnit (MvPowerSeries.map (g : ℂ →+* ℂ) r) := by
      intro h
      apply hu
      rw [Aug.isUnit_iff] at h ⊢
      change constantCoeff r ≠ 0
      change constantCoeff (MvPowerSeries.map (g : ℂ →+* ℂ) r) ≠ 0 at h
      rw [constantCoeff_map] at h
      exact fun h0 => h (by rw [h0, map_zero])
    rw [Ring.inverse_non_unit _ hu, map_zero, Ring.inverse_non_unit _ hmu]

lemma arcAct_aff {X : SAV.PV} {σ : Type*} (p : Arc X σ) {g : AutC} (hg : X.Stable g) (i j : X.ι) :
    (arcAct p g).aff i j = MvPowerSeries.map (g : ℂ →+* ℂ) (p.aff i j) := by
  rw [Inf.aff, Inf.aff, arcAct_coord p hg, arcAct_coord p hg, map_mul, map_series_inverse]

lemma arcRat_act {X : SAV.PV} {σ : Type*} {p : Arc X σ} {K : Amb} (h : arcRat p K)
    {g : AutC} (hg : Fixes g K) : arcAct p g = p :=
  arcAct_eq fun i => MvPowerSeries.ext fun d => by rw [coeff_map]; exact (hg _ (h i d)).symm

lemma coeff_mem_iff_fixed {σ : Type*} {K : Amb} {r : MvPowerSeries σ ℂ} :
    (∀ d, coeff d r ∈ K) ↔ ∀ g : AutC, Fixes g K → MvPowerSeries.map (g : ℂ →+* ℂ) r = r := by
  constructor
  · exact fun h g hg => MvPowerSeries.ext fun d => by rw [coeff_map]; exact hg _ (h d)
  · exact fun h d => MarkGal.mem_iff_fixed.mpr fun g hg => by
      have e := congrArg (coeff d) (h g hg); rw [coeff_map] at e; exact e

lemma arcRat_iff {X : SAV.PV} {σ : Type*} {p : Arc X σ} {K : Amb} (h : X.Defined K) :
    arcRat p K ↔ ∀ g, Fixes g K → arcAct p g = p := by
  constructor
  · exact fun hp g hg => arcRat_act hp hg
  · exact fun hp i => coeff_mem_iff_fixed.mpr fun g hg => by
      rw [← arcAct_coord p (h hg), hp g hg]

private lemma transferFraction {X : SAV.PV} {g : AutC} (hg : X.Stable g)
    {f f' : X.pts → ℂ} (h : ∀ x, f' (X.act g x) = g (f x)) {x : X.pts}
    {P Q : MvPolynomial X.ι ℂ} (h' : Inf.IsFraction X (X.act g x) f' (P, Q)) :
    Inf.IsFraction X x f (MvPolynomial.map (g.symm : ℂ →+* ℂ) P,
      MvPolynomial.map (g.symm : ℂ →+* ℂ) Q) := by
  obtain ⟨⟨d, hp, hq⟩, hx, he⟩ := h'
  refine ⟨⟨d, hp.map _, hq.map _⟩, ?_, ?_⟩
  · simpa only [act_ev hg, ne_eq, RingEquiv.map_eq_zero_iff] using hx
  · funext y
    apply g.injective
    rw [Pi.mul_apply, map_mul, ← act_ev hg, ← h, ← act_ev hg]
    exact congrFun he _

private lemma regAt_iff_frac' {X : SAV.PV} {x : X.pts} {f : X.pts → ℂ} :
    X.RegAt x f ↔ ∃ pq, Inf.IsFraction X x f pq := by
  constructor
  · rintro ⟨d, _, ⟨Q, hq, rfl⟩, hx, P, hp, he⟩
    exact ⟨(P, Q), ⟨d, hp, hq⟩, hx, he.symm⟩
  · rintro ⟨⟨P, Q⟩, ⟨d, hp, hq⟩, hx, he⟩
    exact ⟨d, _, ⟨Q, hq, rfl⟩, hx, P, hp, he.symm⟩

private lemma eval_eq' {X : SAV.PV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    (p : Inf X R) {d : ℕ} {P Q : MvPolynomial X.ι ℂ} {f : X.pts → ℂ}
    (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (hx : X.ev Q p.base ≠ 0) (h : X.ev Q * f = X.ev P) :
    p.eval f = MvPolynomial.aeval p.coord P * Ring.inverse (MvPolynomial.aeval p.coord Q) := by
  classical
  have hf : X.RegAt p.base f := regAt_iff_frac'.mpr ⟨(P, Q), ⟨d, hp, hq⟩, hx, h⟩
  have hresQ : Aug.res (MvPolynomial.aeval p.coord Q) = X.ev Q p.base := by
    change (Aug.res.comp (MvPolynomial.aeval p.coord)) Q = _
    have hc : Aug.res.comp (MvPolynomial.aeval p.coord) = MvPolynomial.aeval (X.coord p.base) := by
      apply MvPolynomial.algHom_ext; intro i; simp [p.reduce i]
    rw [hc]; rfl
  have huQ : IsUnit (MvPolynomial.aeval p.coord Q) := Aug.unit (by rwa [hresQ])
  have hmul : MvPolynomial.aeval p.coord Q * p.eval f = MvPolynomial.aeval p.coord P := by
    rw [Inf.eval, dif_pos (regAt_iff_frac'.mp hf)]
    generalize he : (regAt_iff_frac'.mp hf).choose = r
    rcases r with ⟨A, B⟩
    have h' := (regAt_iff_frac'.mp hf).choose_spec
    rw [he] at h'
    rcases h' with ⟨⟨e, ha, hb⟩, hxB, h'⟩
    have hresB : Aug.res (MvPolynomial.aeval p.coord B) = X.ev B p.base := by
      change (Aug.res.comp (MvPolynomial.aeval p.coord)) B = _
      have hc : Aug.res.comp (MvPolynomial.aeval p.coord) = MvPolynomial.aeval (X.coord p.base) := by
        apply MvPolynomial.algHom_ext; intro i; simp [p.reduce i]
      rw [hc]; rfl
    have huB : IsUnit (MvPolynomial.aeval p.coord B) := Aug.unit (by rwa [hresB])
    have hab : MvPolynomial.aeval p.coord (Q * A) = MvPolynomial.aeval p.coord (P * B) := by
      apply sub_eq_zero.mp; rw [← map_sub]
      refine p.vanish (hq.mul ha |>.sub (hp.mul hb)) fun y => ?_
      change MvPolynomial.eval (X.coord y) (Q * A - P * B) = 0
      rw [map_sub, map_mul, map_mul]
      have h1 := congrFun h y; have h2 := congrFun h' y
      change X.ev Q y * f y = X.ev P y at h1
      change X.ev B y * f y = X.ev A y at h2
      change X.ev Q y * X.ev A y - X.ev P y * X.ev B y = 0
      rw [← h1, ← h2]; ring
    rw [map_mul, map_mul] at hab
    rw [← mul_assoc, hab, Ring.mul_inverse_cancel_right _ _ huB]
  rw [← hmul, mul_comm _ (p.eval f), Ring.mul_inverse_cancel_right _ _ huQ]

private lemma eval_of_not_regAt' {X : SAV.PV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    (p : Inf X R) {f : X.pts → ℂ} (hf : ¬ X.RegAt p.base f) :
    p.eval f = algebraMap ℂ R (f p.base) := by
  classical
  rw [Inf.eval, dif_neg (mt regAt_iff_frac'.mpr hf)]

private lemma transferFraction_exists {X : SAV.PV} {g : AutC} (hg : X.Stable g)
    {f f' : X.pts → ℂ} (h : ∀ x, f' (X.act g x) = g (f x)) {x : X.pts}
    (h' : X.RegAt (X.act g x) f') : X.RegAt x f := by
  rw [regAt_iff_frac'] at h' ⊢
  obtain ⟨⟨P, Q⟩, h'⟩ := h'
  exact ⟨_, transferFraction hg h h'⟩

lemma act_eval {X : SAV.PV} {σ : Type*} (p : Arc X σ) {g : AutC} (hg : X.Stable g)
    {f f' : X.pts → ℂ} (h : ∀ x, f' (X.act g x) = g (f x)) :
    (arcAct p g).eval f' = MvPowerSeries.map (g : ℂ →+* ℂ) (p.eval f) := by
  by_cases h' : X.RegAt (arcAct p g).base f'
  · obtain ⟨⟨P, Q⟩, ⟨d, hp, hq⟩, hx, he⟩ := regAt_iff_frac'.mp h'
    rw [eval_eq' (arcAct p g) hp hq hx he, arcAct_aeval p hg, arcAct_aeval p hg]
    rw [arcAct_base p hg] at hx
    have h'' := transferFraction hg h (x := p.base) (P := P) (Q := Q) ⟨⟨d, hp, hq⟩, hx, he⟩
    obtain ⟨⟨_, hp', hq'⟩, hx', he'⟩ := h''
    rw [eval_eq' p hp' hq' hx' he', map_mul, map_series_inverse]
  · rw [eval_of_not_regAt' (arcAct p g) h', eval_of_not_regAt' p,
        arcAct_base p hg, map_series_algebraMap, h]
    intro he
    apply h'
    apply transferFraction_exists (f' := f) (MarkGal.stable_inv hg)
    · intro x; apply g.injective; rw [← h, MarkGal.act_act_inv hg]; exact (g.apply_symm_apply _).symm
    · rwa [arcAct_base p hg, MarkGal.act_inv_act hg]

/-! ### Conjugation of parameter arcs (`Smooth.Arith`) -/

lemma param_reg_zero {X : SAV.AV} (p : Params X) :
    letI := X.add; p.Reg 0 :=
  letI := X.add
  ⟨fun h0 => one_ne_zero ((SAV.PV.coord_lead X.toPV (0 : X.pts)).symm.trans h0), p.sep⟩

lemma param_eval_zero {X : SAV.AV} (p : Params X) :
    letI := X.add; p.eval 0 = 0 := by
  letI := X.add; funext a
  change (∑ j, p.mat a j * (X.coord 0 j / X.coord 0 (SAV.AV.den X))) = 0
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, p.center a, zero_mul]

lemma param_isArc_arc {X : SAV.AV} [SmoothKit] (p : Params X) {x : X.pts} (hx : p.Reg x) :
    p.IsArc x (p.arc x) := by
  have h := SmoothKit.exists_arc p x hx
  rw [Params.arc, dif_pos h]; exact h.choose_spec

lemma param_evalInf_act {X : SAV.AV} {σ : Type*} {p : Params X} {g : AutC}
    (hp : ∀ a j, g (p.mat a j) = p.mat a j) (hX : X.toPV.Stable g)
    (ξ : Arc X.toPV σ) (a : Fin (SAV.AV.g X)) :
    p.evalInf (arcAct ξ g) a = MvPowerSeries.map (g : ℂ →+* ℂ) (p.evalInf ξ a) := by
  letI := X.fin
  simp only [Params.evalInf, map_sum, map_mul, map_series_algebraMap, hp, arcAct_aff ξ hX]

lemma param_rat_arc_zero {X : SAV.AV} [SmoothKit] {p : Params X} {K : Amb}
    (hp : p.Defined K) (hX : X.Defined K) : arcRat (p.arc 0) K := by
  letI := X.add
  letI := X.fin
  have h0 : p.Reg 0 := param_reg_zero p
  have his : p.IsArc 0 (p.arc 0) := param_isArc_arc p h0
  rw [arcRat_iff (fun _ hg => (hX hg).toStable)]
  intro g hg
  have hst := hX hg
  have hps (a : Fin (SAV.AV.g X)) (j : X.ι) : g (p.mat a j) = p.mat a j := hg _ (hp a j)
  have hact : p.IsArc 0 (arcAct (p.arc 0) g) := by
    refine ⟨by rw [arcAct_base _ hst.toStable, his.1, MarkGal.act_zero hst], fun a => ?_⟩
    rw [param_evalInf_act hps hst.toStable, his.2 a, param_eval_zero p]
    simp [map_series_algebraMap]
  exact ArcUniq.ext_inf p h0 hact.1 his.1 (fun a => (hact.2 a).trans (his.2 a).symm)

/-! ### `Good`, `Robust`, `marking_constants` (`Mark.Good`, `Mark.Generic`, `Mark.Constants`) -/

variable [NNData]

structure Good (X : SAV.AV) {p : Nat.Primes} (e : Pad p) : Prop where
  disc : (avParam X).Disc (.fin e) 1
  slack : X.slack.toFun (.fin e) = 1
  jet : GoodJet X p

lemma eventually_good [DiscKit] [NNTheory] (X : SAV.AV) [X.Algebraic] :
    ∀ᶠ p in cofinite, ∀ e : Pad p, Good X e := by
  obtain ⟨K, _, hK⟩ := SAV.AV.Algebraic.exists_defined (X := X)
  have hp := NNTheory.param_defined X (fun _ hg => hK fun z hz => hg z (MarkGal.le_alg K hz))
  filter_upwards [(avParam X).discSlack.cofinite', X.slack.cofinite', NNTheory.eventually_goodJet X]
    with p hd hs hj e
  exact ⟨by simpa only [hd e, inv_one] using DiscKit.global_disc hp (.fin e), hs e, hj⟩

def Robust (X : SAV.AV) (L : ℕ) {p : Nat.Primes} (e : Pad p) : Prop :=
  ∀ (r : Fin (SAV.AV.g X) → MarkLin.Row X L) (T : MarkLin.Row X L →ₗ[ℂ] MarkLin.Row X L),
  Function.Surjective T →
    ∃ c : Fin (SAV.AV.g X) → MarkLin.Row X L,
      (∀ i j, (World.fin e).v (c i j) ≤ 1) ∧
      (∀ σ : AutC, ∀ i, σ ∘ c i = c i) ∧
      ∀ b : Fin (SAV.AV.g X) → MarkLin.Row X L,
        (∀ i j, (World.fin e).v (b i j - c i j) < 1) →
        Transverse X.toPV L (fun i => (MarkLin.rowForm X L (r i + T (b i))).val)

private lemma residue_grid {p : Nat.Primes} (e : Pad p) :
    ∃ s : Finset ℂ, s.card = p.val ∧ (∀ x ∈ s, (World.fin e).v x ≤ 1) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ (World.fin e).v (x - y)) ∧
      (∀ σ : AutC, ∀ x ∈ s, σ x = x) := by
  classical
  let s := (Finset.range p.val).image (fun n : ℕ => (n : ℂ))
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · simp [s, Finset.card_image_of_injective _ Nat.cast_injective]
  · simp only [s, Finset.mem_image, Finset.mem_range]
    rintro _ ⟨n, -, rfl⟩
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one]
      exact (PktWorld.ultra_add _ _).trans (max_le ih (by simp))
  · have aux (m n : ℕ) (hm : m < p.val) (h : n < m) : (World.fin e).v ((m : ℂ) - n) = 1 := by
      rw [← Nat.cast_sub h.le, PktWorld.v_nat_unit e]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    simp only [s, Finset.mem_image, Finset.mem_range]
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩ hne
    rcases lt_trichotomy n m with h | rfl | h
    · exact (aux m n hm h).ge
    · exact (hne rfl).elim
    · rw [(World.fin e).v.map_sub]; exact (aux n m hn h).ge
  · simp [s]

lemma robust [BertiniTheory] (X : SAV.AV) :
    ∃ C : ℕ, ∀ L (p : Nat.Primes), (L + 2) ^ C < p.val → ∀ e : Pad p, Robust X L e := by
  classical
  obtain ⟨C, hC⟩ := BertiniTheory.bertini X
  refine ⟨C, ?_⟩
  intro L p hp e r T hT
  obtain ⟨s, hcard, hbound, hsep, hfixed⟩ := residue_grid e
  let U := (X.toPV.forms L).subtype.comp ((MarkLin.rowForm X L).comp T)
  let u := fun j => U (Pi.single j 1)
  have hmap (a : MarkLin.Row X L) : U a = ∑ j, a j • u j := by
    have dec : a = ∑ j, a j • Pi.single j (1 : ℂ) := by funext j; simp [Pi.single_apply]
    simpa [u] using congrArg U dec
  have basepoint (x : X.pts) : ∃ j, u j x ≠ 0 := by
    obtain ⟨a, ha⟩ := MarkLin.rowForm_word X L x
    obtain ⟨b, rfl⟩ := hT a
    change U b x ≠ 0 at ha
    by_contra! h
    simp [hmap, h] at ha
  obtain ⟨c, hc, hgen⟩ := hC (fun i => (MarkLin.rowForm X L (r i)).val) u
    (fun i => (MarkLin.rowForm X L (r i)).property)
    (fun j => (MarkLin.rowForm X L (T (Pi.single j 1))).property)
    basepoint (World.fin e).v (fun a b => PktWorld.ultra_add a b) s hbound hsep (hcard.symm ▸ hp)
  refine ⟨c, fun i j => hbound _ (hc i j), fun σ i => funext fun j => hfixed σ _ (hc i j), ?_⟩
  intro b hb
  have h (i : Fin (SAV.AV.g X)) : (MarkLin.rowForm X L (r i + T (b i))).val =
      (MarkLin.rowForm X L (r i)).val + ∑ j, b i j • u j := by
    rw [← hmap, map_add]; rfl
  simp only [h]
  exact hgen b hb

lemma marking_constants [DiscKit] [NNTheory] [BertiniTheory] (X : SAV.AV) [X.Algebraic] :
    ∃ C : ℕ, ∀ (m L n : ℕ),
      ((n ≤ 1 ∧ m + C ≤ L) ∨ (n ≤ 2 ∧ (m + 1) * C ≤ L)) →
      ∀ (p : Nat.Primes), (L + 2) ^ C ≤ p.val →
      ∀ (e : Pad p),
        Good X e ∧ Robust X L e ∧ m * avE X < p.val ∧
        m + avJetSlack X + 2 + (n - 1) * (m * avE X + 1) + (avE X + 1) ≤ L := by
  have h : {p : Nat.Primes | ¬ ∀ e : Pad p, Good X e}.Finite := eventually_good X
  obtain ⟨B, hB⟩ := (h.image Subtype.val).bddAbove
  obtain ⟨D, hD⟩ := robust X
  let C := avJetSlack X + avE X + 4 + B + D
  refine ⟨C, ?_⟩
  intro m L n hL p hp e
  have degree : m + avJetSlack X + 2 + (n - 1) * (m * avE X + 1) + (avE X + 1) ≤ L := by
    rcases hL with ⟨hn, hL⟩ | ⟨hn, hL⟩
    · rw [Nat.sub_eq_zero_of_le hn, zero_mul]; omega
    · have h1 := Nat.mul_le_mul_right (m * avE X + 1) (show n - 1 ≤ 1 by omega)
      rw [one_mul] at h1
      have h2 := Nat.mul_le_mul_left m (show avE X + 1 ≤ C by omega)
      rw [mul_add, mul_one] at h2
      rw [add_mul, one_mul] at hL
      omega
  refine ⟨?_, hD L p ?_ e, ?_, degree⟩
  · by_contra hg
    have hb : p.val ≤ B := hB ⟨p, fun g => hg (g e), rfl⟩
    have h2 := (Nat.lt_two_pow_self (n := C)).trans_le (Nat.pow_le_pow_left (show 2 ≤ L + 2 by omega) _)
    omega
  · exact (pow_lt_pow_right₀ (by omega) (show D < C by omega)).trans_le hp
  · refine lt_of_lt_of_le ?_ (hp.trans' (Nat.pow_le_pow_right (by omega) (show 2 ≤ C by omega)))
    rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)

/-! ### Packet setup and Galois action (`Mark.Packet`, `Mark.PacketArith`) -/

structure Setup (X : SAV.AV) {p : Nat.Primes} (e : Pad p) (K : Amb)
    (m L : ℕ) {ι : Type} [Fintype ι] (z : ι → X.pts) (i : ι → X.ι) : Prop where
  good : Good X e
  defined : X.Defined K
  rat : ∀ a, X.toPV.Rat K (z a)
  peak : ∀ a, X.toPV.Peak (.fin e) (z a) (i a)
  sep : Pairwise fun a b => 1 ≤ X.toPV.chord (.fin e) (z a) (z b)
  degree : m + avJetSlack X + 2 + (Fintype.card ι - 1) * (m * avE X + 1) + (avE X + 1) ≤ L

def packet [NNData] (X : SAV.AV) (m : ℕ) {ι : Type} (b : ι → MvPowerSeries (Fin (SAV.AV.g X)) ℂ) :
    ι → {d : Fin (SAV.AV.g X) →₀ ℕ // Finsupp.weight (avWt X) d ≤ m * avE X} → ℂ :=
  fun a d => coeff d.val (b a)

def Setup.system {X : SAV.AV} {p : Nat.Primes} {e : Pad p} {K : Amb} {m L : ℕ}
    {ι : Type} [Fintype ι] {z : ι → X.pts} {i : ι → X.ι} (S : Setup X e K m L z i) :
    MarkLin.Row X L →ₗ[ℂ]
      ι → {d : Fin (SAV.AV.g X) →₀ ℕ // Finsupp.weight (avWt X) d ≤ m * avE X} → ℂ :=
  LinearMap.pi fun a => LinearMap.pi fun d =>
    (coeff d.val).comp ((MarkH.jetLM (PktWorld.peak_ne X.toPV (.fin e) (z a) (i a) (S.peak a)) L).comp
      (MarkLin.rowForm X L))

lemma Setup.system_eq {X : SAV.AV} {p : Nat.Primes} {e : Pad p} {K : Amb} {m L : ℕ}
    {ι : Type} [Fintype ι] {z : ι → X.pts} {i : ι → X.ι} (S : Setup X e K m L z i)
    {r : MarkLin.Row X L} {b : ι → MvPowerSeries (Fin (SAV.AV.g X)) ℂ} :
    S.system r = packet X m b ↔
      ∀ a d, Finsupp.weight (avWt X) d ≤ m * avE X →
        coeff d (markJet X (z a) (i a) L (MarkLin.rowForm X L r).val) = coeff d (b a) :=
  ⟨fun h a d hd => congrFun (congrFun h a) ⟨d, hd⟩,
   fun h => funext fun a => funext fun d => h a d.val d.property⟩

lemma Setup.solve [PacketKit] {X : SAV.AV} [X.Standard] [X.Algebraic]
    {p : Nat.Primes} {e : Pad p} {K : Amb} {m L : ℕ}
    {ι : Type} [Fintype ι] {z : ι → X.pts} {i : ι → X.ι} (S : Setup X e K m L z i)
    {b : ι → MvPowerSeries (Fin (SAV.AV.g X)) ℂ}
    (hb : ∀ a d, (World.fin e).v (coeff d (b a)) ≤ 1) :
    ∃ r, S.system r = packet X m b ∧ ∀ k, (World.fin e).v (r k) ≤ 1 := by
  obtain ⟨f, hf, hi, hm⟩ := PacketKit.interpolate X e S.good.slack S.good.disc S.good.jet
    z i S.peak S.sep m (le_trans (Nat.le_add_right ..) S.degree) b hb
  obtain ⟨r, hr, he⟩ := MarkLin.rowForm_ev hf hi
  refine ⟨r, S.system_eq.mpr fun a d hd => ?_, hr⟩
  rw [he, MarkH.jet_ev (PktWorld.peak_ne X.toPV (.fin e) (z a) (i a) (S.peak a)) hf]
  exact hm a d hd

lemma Setup.controls [PacketKit] {X : SAV.AV} [X.Standard] [X.Algebraic]
    {p : Nat.Primes} {e : Pad p} {K : Amb} {m L : ℕ}
    {ι : Type} [Fintype ι] {z : ι → X.pts} {i : ι → X.ι} (S : Setup X e K m L z i)
    {x : X.pts} (hx : ∀ a, 1 ≤ X.toPV.chord (.fin e) (z a) x)
    {j : X.ι} (hj : X.toPV.Peak (.fin e) x j) {h : Fin (SAV.AV.g X) → ℂ} (hh : (World.fin e).sup h = 1)
    {u v : ℂ} (hu : (World.fin e).v u ≤ 1) (hv : (World.fin e).v v ≤ 1) :
    ∃ r, (∀ k, (World.fin e).v (r k) ≤ 1) ∧ S.system r = 0 ∧
      constantCoeff (markJet X x j L (MarkLin.rowForm X L r).val) = u ∧
      MarkH.slope h (markJet X x j L (MarkLin.rowForm X L r).val) = v := by
  obtain ⟨A, hA, rfl, rfl⟩ := MarkH.slope_realize (.fin e) hh hu hv
  obtain ⟨f, hf, hi, hm, hx'⟩ := PacketKit.mix X e S.good.slack S.good.disc S.good.jet
    z i S.peak S.sep x j hj hx m S.degree 0 (by simp) A hA
  obtain ⟨r, hr, he⟩ := MarkLin.rowForm_ev hf hi
  refine ⟨r, hr, ?_, ?_⟩
  · rw [show (0 : _) = packet X m (0 : ι → _) by funext; simp [packet], S.system_eq]
    intro a d hd
    rw [he, MarkH.jet_ev (PktWorld.peak_ne X.toPV (.fin e) (z a) (i a) (S.peak a)) hf]
    exact hm a d hd
  rw [he, MarkH.jet_ev (PktWorld.peak_ne X.toPV (.fin e) x j hj) hf]
  constructor
  · change constantCoeff (MvPolynomial.aeval ((Inf.add X (Inf.lift X.toPV x) ((avParam X).arc 0)).aff j) f) = constantCoeff A
    simpa using hx' 0 (by simp)
  rw [MarkH.slope_apply, MarkH.slope_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change h k * coeff (Finsupp.single k 1)
    (MvPolynomial.aeval ((Inf.add X (Inf.lift X.toPV x) ((avParam X).arc 0)).aff j) f) = _
  rw [hx' _ (by
    rw [Finsupp.weight_single, one_smul]
    unfold avWt; split_ifs; exact (NNData.data X).e_pos; exact le_rfl)]

lemma jet_act {X : SAV.AV} {K : Amb} {L : ℕ} (hK : X.Defined K)
    (hArc : arcRat ((avParam X).arc 0) K) {z : X.pts} (hz : X.toPV.Rat K z) (i : X.ι)
    {g : AutC} (hg : Fixes g K) {f f' : X.pts → ℂ} (h : ∀ x, f' (X.toPV.act g x) = g (f x)) :
    markJet X z i L f' = MvPowerSeries.map (g : ℂ →+* ℂ) (markJet X z i L f) := by
  letI := X.add
  change ((avParam X).arc 0).eval (fun y => f' (z + y) / X.coord (z + y) i ^ L) =
    MvPowerSeries.map (g : ℂ →+* ℂ) (((avParam X).arc 0).eval (fun y => f (z + y) / X.coord (z + y) i ^ L))
  nth_rw 1 [← arcRat_act hArc hg]
  apply act_eval _ (hK hg).toStable
  intro y
  have heq : z + X.toPV.act g y = X.toPV.act g (z + y) := by rw [(hK hg).act_add, MarkGal.rat_act hz (hK hg).toStable hg]
  rw [heq, h, (hK hg).toStable.coord_act, map_div₀, map_pow]

lemma jet_mem {X : SAV.AV} {K : Amb} {L : ℕ} (hK : X.Defined K)
    (hArc : arcRat ((avParam X).arc 0) K) {z : X.pts} (hz : X.toPV.Rat K z) (i : X.ι)
    {f : X.pts → ℂ} (hf : Covariant X.toPV.act K f) :
    ∀ d, coeff d (markJet X z i L f) ∈ K :=
  coeff_mem_iff_fixed.mpr fun g hg => (jet_act hK hArc hz i hg (hf g hg)).symm

lemma Setup.galois {X : SAV.AV} {p : Nat.Primes} {e : Pad p} {K : Amb} {m L : ℕ}
    {ι : Type} [Fintype ι] {z : ι → X.pts} {i : ι → X.ι} (S : Setup X e K m L z i)
    (hArc : arcRat ((avParam X).arc 0) K) {b : ι → MvPowerSeries (Fin (SAV.AV.g X)) ℂ}
    (hb : ∀ a d, coeff d (b a) ∈ K) {g : AutC} (hg : Fixes g K)
    {r : MarkLin.Row X L} (hr : S.system r = packet X m b) :
    S.system (g ∘ r) = packet X m b := by
  rw [S.system_eq] at hr ⊢
  intro a d hd
  rw [jet_act S.defined hArc (S.rat a) _ hg (MarkLin.rowForm_act X L (S.defined hg).toStable r),
      coeff_map, hr a d hd]
  exact hg _ (hb a d)

end MarkSetup
end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
