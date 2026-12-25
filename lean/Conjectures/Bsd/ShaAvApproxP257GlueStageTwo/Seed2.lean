import Mathlib
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Seed1

/-!
Port of OAI `ShaAV/Seed/{Harvest, GlobalTuple, Roots}.lean` over the platform
definitions, with every `money` call replaced by a lemma of `SeedMoney`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Approx

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Asym
open Real Module Filter

/-! ## Harvest -/

/-- Fee budget after rounding. -/
def limit (u : ParamV) (R : ℝ) : ℝ := 2 * u.X * R * ell u

set_option maxRecDepth 100000 in
theorem one_le_limit (u : ParamV) {R : ℝ} (hr : 1 ≤ R) : 1 ≤ limit u R := by
  unfold limit
  have hX := V.one_le_X u
  have hE := one_le_ell u
  have h1 : 1 ≤ u.X * R := by nlinarith
  have h2 : 1 ≤ u.X * R * ell u := by nlinarith
  linarith

set_option maxRecDepth 100000 in
theorem le_limit (u : ParamV) {R : ℝ} (hr : 1 ≤ R) : u.X * R * ell u ≤ limit u R := by
  unfold limit
  have hX := V.X_pos u
  have : 0 ≤ u.X * R * ell u :=
    mul_nonneg (mul_nonneg hX.le (by linarith)) (Nat.cast_nonneg _)
  linarith

theorem adelicCost_nonneg (K : Amb) [NumberField K] : 0 ≤ adelicCost K := by
  exact add_nonneg (by positivity) (rdLog_nonneg K)

section Harvest

variable [NNData] {X : AV} {F K : Amb} {d : X.Defined F} [NumberField K]
variable {u : ParamV} {R C : ℝ} {f : Fin X.g → X.pts → ℂ} {x : X.pts}

abbrev Report (d : X.Defined F) (K : Amb) [NumberField K] (u : ParamV) (C R : ℝ)
    (f : Fin X.g → X.pts → ℂ) :=
  Volume.Report X C (X.auto d).toAction K (ell u) (ell u) (limit u R) f

/-- All but a tiny fraction of the roots are in the orbit of x over K. -/
def Majority (d : X.Defined F) (K : Amb) (u : ParamV)
    (f : Fin X.g → X.pts → ℂ) (x : X.pts) : Prop :=
  (1 - loss u) * (zeros f).ncard ≤ (ActionH.orbit (X.auto d).toAction K x).ncard

set_option maxRecDepth 100000 in
theorem majority_of_degree [NumberField F]
    (hFK : F ≤ K) (hd : u.dim = X.g)
    (rep : Report d K u C R f) (hx : x ∈ zeros f)
    {c : ℕ} (hc : c ≤ u.Y)
    (hdeg : ∀ (L : Amb) [NumberField L], K ≤ L → X.Rat L x →
      avE X * (ell u - c) ^ X.g * finrank ℚ K ≤ finrank ℚ L) :
    Majority d K u f x := by
  let L := ActionH.field (X.auto d).toAction K x
  have : NumberField L := Tr.Action.Smooth.numberField_field (rep.smooth hx) K
  have hle : K ≤ L := Tr.Action.le_field _ _ _
  have hr : X.Rat L x := (Tr.AV.auto_defined_of_le X d (hFK.trans hle)).mp
    (Tr.Action.Smooth.defined_field (rep.smooth hx) K)
  have hn : avE X * (ell u - c) ^ X.g ≤ (ActionH.orbit (X.auto d).toAction K x).ncard :=
    Nat.le_of_mul_le_mul_right
      ((hdeg L hle hr).trans_eq (Tr.Action.Smooth.finrank_field (rep.smooth hx) hFK))
      finrank_pos
  unfold Majority
  refine le_trans ?_ (Nat.cast_le.mpr hn)
  rw [rep.card, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    mul_left_comm, ← hd]
  exact mul_le_mul_of_nonneg_left (major_fraction u hc) (by positivity)

set_option maxRecDepth 100000 in
theorem Majority.height [X.Standard] [X.Algebraic] [MetricKit]
    (maj : Majority d K u f x)
    (rep : Report d K u C R f) (hx : x ∈ zeros f)
    (hc : 1 ≤ C) (hc' : C ≤ u.Y) (hr : 1 ≤ R) :
    X.height x ≤ u.X ^ 2 * R := by
  have ho := rep.finite.subset (rep.orbit hx)
  have hav : ((ActionH.orbit (X.auto d).toAction K x).ncard : ℝ) * (ell u * X.height x) ≤
      (zeros f).ncard * (C * (limit u R + ell u + log (ell u))) := by
    refine le_trans ?_ rep.height
    calc
      _ = ∑ y ∈ ho.toFinset, (ell u : ℝ) * X.height y := by
        rw [Set.ncard_eq_toFinset_card _ ho, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun y hy => ?_
        obtain ⟨g, -, rfl⟩ := ho.mem_toFinset.mp hy
        exact congrArg ((ell u : ℝ) * ·)
          (Met.Stable.height_act (d g.property) (rep.rat hx)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hy => rep.finite.mem_toFinset.mpr (rep.orbit hx (ho.mem_toFinset.mp hy)))
        (fun _ hy _ => mul_nonneg (Nat.cast_nonneg _)
          (Met.height_nonneg X (rep.rat (rep.finite.mem_toFinset.mp hy))))
  have hz := (Set.ncard_pos rep.finite).mpr rep.nonempty
  unfold Majority at maj
  have h0 := Met.height_nonneg X (rep.rat hx)
  have he : (1 - loss u) * (ell u * X.height x) ≤
      C * (limit u R + ell u + log (ell u)) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hz : (0 : ℝ) < (zeros f).ncard)
    rw [← mul_assoc, mul_comm _ (1 - loss u)]
    exact (mul_le_mul_of_nonneg_right maj (mul_nonneg (Nat.cast_nonneg _) h0)).trans hav
  have hl := half_le_one_sub_loss u
  have hpos : 0 < (1 - loss u) * ell u := mul_pos (by linarith) (by linarith [one_le_ell u])
  rw [← mul_assoc] at he
  apply le_of_mul_le_mul_left (he.trans ?_) hpos
  have hsum : limit u R + ell u + log (ell u) ≤ 4 * u.X * R * ell u := by
    unfold limit
    have hlog := log_ell_le_ell u
    have h4 := four_ell_le u hr
    have hE := one_le_ell u
    linarith
  refine (mul_le_mul_of_nonneg_left hsum (by linarith)).trans ?_
  exact harvest_final u hc' hr

set_option maxRecDepth 100000 in
theorem root_budget [Pads] [MetricKit] [X.Standard] [X.Algebraic] [NumberField F]
    {S : Finset Nat.Primes} {p : Nat.Primes}
    (hFK : F ≤ K) (hd : u.dim = X.g) (he : avE X ≤ u.Y)
    (hs : SmallPrimes u S) (hb : StartBudget S u p K)
    (rep : Report d K u C R f) (hx : x ∈ zeros f)
    (hc : 1 ≤ C) (hc' : C ≤ u.Y) (hr : 1 ≤ R) (hr' : R ≤ u.P)
    (hh : X.height x ≤ u.X ^ 2 * R)
    [NumberField (ActionH.field (X.auto d).toAction K x)]
    (hun : Unram (ActionH.field (X.auto d).toAction K x) p) :
    RootBudget S u p (ActionH.field (X.auto d).toAction K x) := by
  have hdg := Set.ncard_le_ncard (rep.orbit hx) rep.finite
  rw [rep.card] at hdg
  refine to_root hb hs (Tr.Action.le_field _ _ _)
    ((Tr.Action.Smooth.finrank_field (rep.smooth hx) hFK).trans_le
      (Nat.mul_le_mul_right _ hdg)) ?_ hun ((rep.cost hx).trans ?_)
  · rw [Nat.cast_mul, Nat.cast_pow, ← hd]
    exact root_logdeg u (NNData.data X).e_pos he
  · exact root_cost u hc hc' hr hr' (adelicCost_nonneg K) (start_cost hb)
      (Met.height_nonneg X (rep.rat hx)) hh

set_option maxRecDepth 100000 in
theorem Majority.mark (maj : Majority d K u f x)
    (rep : Report d K u C R f) (hx : x ∈ zeros f)
    (P : X.pts → Prop) {m : ℕ} {r : ℝ}
    (hP : avE X * m ^ X.g ≤ {y ∈ zeros f | P y}.ncard)
    (hr : 0 ≤ r)
    (hb : (r + loss u) * (ell u : ℝ) ^ X.g ≤ (m : ℝ) ^ X.g) :
    r * (ActionH.orbit (X.auto d).toAction K x).ncard ≤
      {y ∈ ActionH.orbit (X.auto d).toAction K x | P y}.ncard := by
  let A := ActionH.orbit (X.auto d).toAction K x
  let B := {y ∈ zeros f | P y}
  have sub : B ⊆ zeros f := fun _ hy => hy.1
  have eq : {y ∈ A | P y} = A ∩ B := Set.ext fun y =>
    ⟨fun h => ⟨h.1, rep.orbit hx h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [eq]
  refine fraction_inter rep.finite (rep.orbit hx) sub hr maj ?_
  refine le_trans ?_ (Nat.cast_le.mpr hP)
  rw [rep.card, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end Harvest

/-! ## GlobalTuple -/

section GlobalTuple

variable {X : AV} [X.Standard] {K : Amb} [NumberField K]
variable {u : ParamV} {R : ℝ} {p q : Nat.Primes}

set_option maxRecDepth 100000 in
theorem round_bound
    (hi : Fintype.card X.ι ≤ u.Y) (hp : log p.val ≤ 2 * u.P) (hq : log q.val ≤ u.Y)
    (hk : adelicCost K ≤ ell u) (hr : 1 ≤ R) :
    u.X * R * ell u + log (finrank ℂ (sec X 1 (ell u))) + adelicCost K +
      (2 * log p.val + 2 * log q.val) ≤ limit u R := by
  have hdim : log (finrank ℂ (sec X 1 (ell u))) ≤ ell u := by
    refine (Adelic.AV.log_finrank_sec_le X 1 (ell u)).trans ?_
    have := round_dim u hi
    simpa using this
  have hcost : (4 : ℝ) * ell u ≤ u.X * R * ell u := four_ell_le u hr
  have hpl : 2 * log p.val ≤ ell u := two_logp_le u hp
  have hql : 2 * log q.val ≤ ell u := two_logq_le u hq
  unfold limit
  linarith

variable [NNData] {m : ℕ} {ι : Type} {z : Pad p → ι → X.pts}

set_option maxRecDepth 100000 in
theorem global_tuple [MetricKit] [X.Algebraic]
    (hd : X.Defined K)
    (hi : Fintype.card X.ι ≤ u.Y) (hp : log p.val ≤ 2 * u.P) (hq : log q.val ≤ u.Y)
    (hk : adelicCost K ≤ ell u) (hr : 1 ≤ R)
    (hs : sec X 1 (ell u) ≤ Submodule.span ℂ (family u K m z R))
    (hpq : p ≠ q)
    {a : Pad p → Fin X.g → X.pts → ℂ}
    (ha : ∀ e i, Adelic.AV.Target X 1 (ell u) X.toPV.act K e (a e i))
    {b : Pad q → Fin X.g → X.pts → ℂ}
    (hb : ∀ e i, Adelic.AV.Target X 1 (ell u) X.toPV.act K e (b e i)) :
    ∃ f : Fin X.g → X.pts → ℂ,
      (∀ i, SmallSec X 1 (ell u) X.toPV.act K (limit u R) (f i)) ∧
      (∀ e, Adelic.IsRep K e → ∀ i x,
        fee X 1 (ell u) (.fin e) (f i - a e i) x ≤ (p.val : ℝ)⁻¹) ∧
      (∀ e, Adelic.IsRep K e → ∀ i x j, X.chord (.fin e) x (z e j) ≤ (p.val : ℝ)⁻¹ →
        fee X 1 (ell u) (.fin e) (f i - a e i) x ≤ (p.val : ℝ)⁻¹ ^ (m * avE X + 1)) ∧
      (∀ e, Adelic.IsRep K e → ∀ i x,
        fee X 1 (ell u) (.fin e) (f i - b e i) x ≤ (q.val : ℝ)⁻¹ ^ 2) := by
  have sm : ∀ f ∈ family u K m z R,
      SmallSec X 1 (ell u) X.toPV.act K (u.X * R * ell u) f :=
    fun _ h => h.1
  choose f hf ha' hb' using fun i =>
    Adelic.AV.round_pair (fun _ hg _ _ h => Adelic.AV.Stable.meter_transport (hd hg) h _ _)
      _ hs sm hpq (fun e => a e i) (fun e => b e i) (fun e => ha e i) (fun e => hb e i)
  have hp2 : (p.val : ℝ)⁻¹ ^ 2 ≤ (p.val : ℝ)⁻¹ := by
    have h1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
    have h0 : (0 : ℝ) ≤ (p.val : ℝ)⁻¹ := by positivity
    have h2 : (p.val : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    nlinarith
  refine ⟨f, fun i => Adelic.AV.SmallSec.mono (hf i) (round_bound hi hp hq hk hr),
    fun e he i x => ((ha' i e he).uniform sm x).trans hp2, ?_,
    fun e he i x => (hb' i e he).uniform sm x⟩
  intro e he i x j hx
  rw [pow_succ']
  refine le_trans (ha' i e he x (r := (p.val : ℝ)⁻¹ ^ (m * avE X)) (by positivity)
    (fun _ hg => hg.2 e j x hx)) ?_
  exact mul_le_mul_of_nonneg_right hp2 (by positivity)

set_option maxRecDepth 100000 in
theorem to_report {F : Amb} [NumberField F] (d : X.Defined F)
    (hle : F ≤ K) {C : ℝ} (hc : Volume.Bound X C)
    (hr : 1 ≤ R) (hs : sec X 1 (ell u) ≤ Submodule.span ℂ (family u K m z R))
    {f : Fin X.g → X.pts → ℂ}
    (hf : ∀ i, SmallSec X 1 (ell u) X.toPV.act K (limit u R) (f i))
    (tr : Transverse X.toPV (ell u) f) : Report d K u C R f := by
  refine Tr.Volume.Bound.plain hc d hle (ell_pos u) (one_le_limit u hr) (hs.trans ?_) hf tr
  exact Submodule.span_mono fun _ h => Adelic.AV.SmallSec.mono h.1 (le_limit u hr)

end GlobalTuple

/-! ## Roots -/

section Roots

variable {X : AV} {u : ParamV} {p : Nat.Primes} {m : ℕ} {ι : Type}
variable {F K : Amb} {d : X.Defined F} {z : Pad p → ι → X.pts}

theorem Marks.size' [Fintype ι] (hz : Marks u K m z) {c : ℕ} (hc : c ≤ u.Y) :
    (Fintype.card ι ≤ 1 ∧ m + c ≤ ell u) ∨ (Fintype.card ι ≤ 2 ∧ (m + 1) * c ≤ ell u) := by
  rcases hz.size with h|h
  · exact .inl ⟨h.1, (Nat.add_le_add_left hc m).trans h.2⟩
  · right
    rw [Nat.mul_comm]
    exact ⟨h.1, (Nat.mul_le_mul_right _ hc).trans h.2⟩

variable [NNData] [NumberField F] [NumberField K]
variable {C R : ℝ} {f : Fin X.g → X.pts → ℂ} {x : X.pts}

set_option maxRecDepth 100000 in
theorem unram [Pads] (hFK : F ≤ K) (hun : Unram K p)
    (rep : Report d K u C R f)
    (s : ∀ e, Adelic.IsRep K e → Mark.Success X e (K ⊔ padQ e) m (ell u) (z e) f)
    (hx : x ∈ zeros f) [NumberField (ActionH.field (X.auto d).toAction K x)] :
    Unram (ActionH.field (X.auto d).toAction K x) p := by
  apply Tr.Action.unram_of_rep hFK (rep.smooth hx) hun
  intro e he y hy g hg
  have hym := rep.orbit hx hy
  have hf := Pads.unram_iff_inertia.mp hun e g.val hg
  have hgy : (X.auto d).toAction.act g y ∈ zeros f := rep.orbit hym ⟨g, hf, rfl⟩
  exact (s e he).fixed (sup_le ((Tr.le_alg K).trans (Tr.alg_le_padAlg e)) (Tr.padQ_le e)) y hym
    (Met.Rat.mono (rep.rat hym) (Tr.alg_le_padAlg e)) _ hg
    (Tr.Fixes.sup hf (Tr.fixes_padQ_of_inertia hg)) hgy

set_option maxRecDepth 100000 in
theorem Majority.often [Fintype ι] (maj : Majority d K u f x)
    (hFK : F ≤ K) (hz : Marks u K m z)
    (rep : Report d K u C R f)
    (s : ∀ e, Adelic.IsRep K e → Mark.Success X e (K ⊔ padQ e) m (ell u) (z e) f)
    (hx : x ∈ zeros f) [NumberField (ActionH.field (X.auto d).toAction K x)]
    {r : ℝ} (hr : 0 ≤ r)
    (hb : (r + loss u) * (ell u : ℝ) ^ X.g ≤ (m : ℝ) ^ X.g) (i : ι) :
    Often (ActionH.field (X.auto d).toAction K x) r
      (fun e : Pad p => X.chord (.fin e) x (z e i) < 1) := by
  apply Tr.Action.often hFK (rep.smooth hx) (fun e y => X.chord (.fin e) y (z e i) < 1)
  · intro e e' g hf he y hy
    have top (x : X.pts) : X.Rat ⊤ x := fun _ => trivial
    change X.chord _ (X.toPV.act g.val y) _ < 1
    rw [← hz.cov _ hf e e' he i, Met.Stable.chord_act (d g.property).toStable]
    refine lt_of_eq_of_lt ?_ hy
    refine Met.Rat.chord_eq (top y) (top _) (fun a _ => ?_)
    rw [Met.v_wact, Conjectures.Bsd.ShaAvCoarseShiftLaw.W.v_fin,
      Conjectures.Bsd.ShaAvCoarseShiftLaw.W.v_fin]
    exact he a
  · intro e he
    exact Majority.mark maj rep hx _ ((s e he).count i).symm.le hr hb

variable [Pads] [Inner.MajorityKit] [Mark.Target] [Volume.Theory]
variable [MetricKit] [X.Algebraic] [X.Standard]

set_option maxRecDepth 100000 in
theorem roots (hg : 0 < X.g) (d : X.Defined F) (S : Finset Nat.Primes) :
    ∀ᶠ u in largeV X.g, Roots d S u := by
  obtain ⟨q, c, -, majority⟩ := (Inner.MajorityKit.often X hg).exists
  obtain ⟨c', mark⟩ := Mark.Target.target X hg
  obtain ⟨C, lo, bound⟩ := Volume.Theory.exists_bound X
  filter_upwards [V.eventual_real (g₀ := X.g) (log q.val), V.eventual_nat (g₀ := X.g) c,
    V.eventual_nat (g₀ := X.g) c', V.eventual_real (g₀ := X.g) C,
    V.eventual_nat (g₀ := X.g) (avE X), V.eventual_nat (g₀ := X.g) (Fintype.card X.ι),
    eventually_small_primes X.g S, V.eventually_dim (g₀ := X.g)]
    with u hq hc hc' hi he size hs hd
  intro p hp hp' K nK hFK budget m ι fin non z hz R hR hR' span r hr hb
  have defn := defMono d hFK
  have pq : p ≠ q := by
    rintro rfl
    exact (hp.trans hq).not_gt (V.Y_lt_P u)
  -- Local targets.
  choose a am ac ab ha using fun e => mark m (ell u) hz.pos ι (hz.size' hc') p
    (p_larger hp hc').le e (K ⊔ padQ e) (defMono defn le_sup_left) (z e) (hz.rat e) (hz.sep e)
  choose b bm bc bb maj using fun e =>
    majority K defn e (ell u) (hc.trans (Y_le_ell_nat u))
  have ta (e : Pad p) (i : Fin X.g) : Adelic.AV.Target X 1 (ell u) X.toPV.act K e (a e i) :=
    ⟨by rw [Adelic.AV.sec_one X]; exact am e i, ac e i, ab e i⟩
  have tb (e : Pad q) (i : Fin X.g) : Adelic.AV.Target X 1 (ell u) X.toPV.act K e (b e i) :=
    ⟨bm e i, fun g h => bc e i g (Tr.Fixes.mono h le_sup_left), bb e i⟩
  -- Global tuple with the resulting properties.
  obtain ⟨f, hf, fa, fa', fb⟩ :=
    global_tuple defn size hp' hq (start_cost budget) hR span pq ta tb
  have s (e : Pad p) (h : Adelic.IsRep K e) :
      Mark.Success X e (K ⊔ padQ e) m (ell u) (z e) f :=
    ha e f (fun i => by rw [← Adelic.AV.sec_one X]; exact (hf i).mem) (fa e h)
      (fun i j x => fa' e h i x j)
  obtain ⟨v, hv, -⟩ := Adelic.exists_rep K (Classical.ofNonempty : Pad q)
  obtain ⟨x, hx, deg⟩ := maj v f (fun i => (hf i).mem) (fb v hv)
  -- Harvest arithmetic and sampling estimates.
  obtain ⟨w, hw, -⟩ := Adelic.exists_rep K (Classical.ofNonempty : Pad p)
  have rep := to_report d hFK bound hR span hf (s w hw).transverse
  have majx := majority_of_degree hFK hd rep hx hc deg
  have ht := Majority.height majx rep hx lo hi hR
  have nf := Tr.Action.Smooth.numberField_field (rep.smooth hx) K
  have le := Tr.Action.le_field (X.auto d).toAction K x
  exact ⟨_, nf, x, le,
    (Tr.AV.auto_defined_of_le X d (hFK.trans le)).mp
      (Tr.Action.Smooth.defined_field (rep.smooth hx) _),
    root_budget hFK hd he hs budget rep hx lo hi hR hR' ht
      (unram hFK budget.unram rep s hx),
    ht, Majority.often majx hFK hz rep s hx hr hb⟩

end Roots

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Approx
