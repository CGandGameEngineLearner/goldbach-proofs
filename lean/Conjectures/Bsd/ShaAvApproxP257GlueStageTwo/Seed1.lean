import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.SeedMoney
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr2
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr3

/-!
Port of OAI `ShaAV/Seed/{Prelim (rest), Stages, Center, Pay, Extract}.lean` over the
platform definitions, with every `money` call replaced by a lemma of `SeedMoney`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Approx

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Asym
open Real Module Filter

theorem defMono {X : AV} {F K : Amb} (d : X.Defined F) (h : F ≤ K) : X.Defined K :=
  fun _ hg => d (Tr.Fixes.mono hg h)

/-! ## Prelim -/

section Prelim

variable {X : AV} {F : Amb} {d : X.Defined F} {S : Finset Nat.Primes}
variable {u : ParamV} {p : Nat.Primes} {M : ℕ} {T : @Twist F X.pts X.add (X.auto d)}

set_option maxRecDepth 100000 in
theorem Input.money {C : ℝ} (h : SAV.Approx.Input S u p M T) (hc : C ≤ u.Y) :
    C * (1 + log M) ^ 2 ≤ u.P ^ 207 :=
  input_money u hc h.logM (p.prop.one_le.trans h.ple)

set_option maxRecDepth 100000 in
theorem Input.height {r : ℝ} (h : SAV.Approx.Input S u p M T)
    (hr : (M : ℝ) ^ 2 * r ≤ u.P ^ 207) : r ≤ ((u.D : ℝ) ^ 2)⁻¹ :=
  input_height_aux u hr h.low h.ple p.prop.pos

set_option maxRecDepth 100000 in
theorem p_larger (hp : u.P ≤ log p.val) {c : ℕ} (hc : c ≤ u.Y) :
    (ell u + 2) ^ c < p.val := by
  refine lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.le_mul_of_pos_right _ (V.D_pos u)) _) _) ?_
  by_contra! hn
  have hp0 : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have h1 : Real.log (p.val : ℝ) ≤ Real.log ((((ell u * u.D + 2) ^ c : ℕ)) : ℝ) :=
    Real.log_le_log hp0 (by exact_mod_cast hn)
  rw [Nat.cast_pow, Real.log_pow] at h1
  push_cast at h1
  linarith [log_size u hc]

set_option maxRecDepth 100000 in
theorem Input.for_span (h : SAV.Approx.Input S u p M T) {c : ℕ} (hc : c ≤ u.Y) :
    T.Hard (((ell u : ℝ) * u.D + 2) ^ c) := by
  intro x s hs
  refine le_trans ?_ (h.hard x s hs)
  have lo := log_size u hc
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  have : u.P ≤ u.P ^ 101 := le_self_pow₀ (V.one_le_P u) (by norm_num)
  linarith

set_option maxRecDepth 100000 in
theorem cost_bound (hp : log p.val ≤ 2 * u.P) :
    log p.val * ((ordSw u : ℝ) / ell u) ^ (u.dim + 1) ≤ 2 := by
  have h0 : 0 ≤ ((ordSw u : ℝ) / ell u) ^ (u.dim + 1) := by positivity
  calc _ ≤ 2 * u.P * ((ordSw u : ℝ) / ell u) ^ (u.dim + 1) := mul_le_mul_of_nonneg_right hp h0
    _ = 2 := by rw [mul_assoc, cost_identity, mul_one]

end Prelim

/-! ## Stages -/

section Stages

variable {X : AV} {F : Amb} {d : X.Defined F}

structure Origin (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes)
    (T : @Twist F X.pts X.add (X.auto d)) (K : Amb) [NumberField K] (a : X.pts) : Prop where
  le : F ≤ K
  grid : ∀ τ : X.pts, u.D • τ = 0 → X.Rat K τ
  defined : T.Defined K a
  ralg : X.Rat alg a
  height : X.height a ≤ ((u.D : ℝ) ^ 2)⁻¹
  budget : StartBudget S u p K

def Origins (d : X.Defined F) (S : Finset Nat.Primes) (u : ParamV) : Prop :=
  ∀ p M (T : @Twist F X.pts X.add (X.auto d)), SAV.Approx.Input S u p M T →
    ∃ (K : Amb) (_ : NumberField K) (a : X.pts), Origin S u p T K a

/-- Admissible order and marks for the root stage. -/
structure Marks (u : ParamV) (K : Amb) (m : ℕ) {p : Nat.Primes}
    {ι : Type} [Fintype ι] (z : Pad p → ι → X.pts) : Prop where
  pos : 0 < m
  size : (Fintype.card ι ≤ 1 ∧ m + u.Y ≤ ell u) ∨
    (Fintype.card ι ≤ 2 ∧ u.Y * (m + 1) ≤ ell u)
  rat : ∀ e i, X.Rat (K ⊔ padQ e) (z e i)
  sep : ∀ e i j, i ≠ j → X.chord (.fin e) (z e i) (z e j) = 1
  cov : ∀ g, Fixes g K → ∀ e e', Adelic.PadIso e e' g → ∀ i, X.toPV.act g (z e i) = z e' i

/-- Sections small globally at the indicated budget, and particularly small
in radius-1/p disks at marks. -/
def family [NNData] (u : ParamV) (K : Amb) (m : ℕ) {p : Nat.Primes} {ι : Type}
    (z : Pad p → ι → X.pts) (R : ℝ) : Set (X.pts → ℂ) :=
  {f | SmallSec X 1 (ell u) X.toPV.act K (u.X * R * ell u) f ∧
    ∀ e i x, X.chord (.fin e) x (z e i) ≤ (p.val : ℝ)⁻¹ →
      fee X 1 (ell u) (.fin e) f x ≤ (p.val : ℝ)⁻¹ ^ (m * avE X)}

def Roots [NNData] (_ : X.Defined F) (S : Finset Nat.Primes) (u : ParamV) : Prop :=
  ∀ (p : Nat.Primes), u.P ≤ log p.val → log p.val ≤ 2 * u.P →
    ∀ (K : Amb) [NumberField K], F ≤ K → StartBudget S u p K →
      ∀ (m : ℕ) {ι : Type} [Fintype ι] [Nonempty ι] (z : Pad p → ι → X.pts), Marks u K m z →
        ∀ R : ℝ, 1 ≤ R → R ≤ u.P →
          sec X 1 (ell u) ≤ Submodule.span ℂ (family u K m z R) →
          ∀ r : ℝ, 0 ≤ r → (r + loss u) * (ell u : ℝ) ^ X.g ≤ (m : ℝ) ^ X.g →
          ∃ (L : Amb) (_ : NumberField L) (b : X.pts),
            K ≤ L ∧ X.Rat L b ∧ RootBudget S u p L ∧ X.height b ≤ u.X ^ 2 * R ∧
              ∀ i, Often L r (fun e : Pad p => X.chord (.fin e) b (z e i) < 1)

/-- The division operation allowed for ordinary requests. -/
def CanDivide (_ : X.Defined F) (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes) :
    Prop :=
  ∀ (L : Amb) [NumberField L], F ≤ L → RootBudget S u p L →
    ∀ b : X.pts, X.Rat L b →
    ∃ (H : Amb) (_ : NumberField H) (b' : X.pts), L ≤ H ∧ EndBudget S u p H ∧
      X.Rat H b' ∧ u.D • b' = b

end Stages

/-! ## Center -/

section Center

variable {X : AV} {F : Amb} {d : X.Defined F}

def anchor (T : @Twist F X.pts X.add (X.auto d)) (a : X.pts) {p : Nat.Primes} (e : Pad p) :
    X.pts :=
  T.ctr e - a

variable {T : @Twist F X.pts X.add (X.auto d)} {S : Finset Nat.Primes} {u : ParamV}
  {p : Nat.Primes} {K : Amb} [NumberField K] {a : X.pts}

theorem Origin.rat_anchor (h : Origin S u p T K a) (e : Pad p) :
    X.Rat (K ⊔ padQ e) (anchor T a e) :=
  (Tr.AV.auto_defined_of_le X d (h.le.trans le_sup_left)).mp
    (Tr.Twist.Defined.sub_twist (Tr.Action.Defined.mono (T.defined_ctr e) le_sup_right)
      (Tr.Action.Defined.mono h.defined le_sup_left))

theorem Origin.cov_anchor (h : Origin S u p T K a)
    {g : AutC} (hg : Fixes g K) {e e' : Pad p} (he : Adelic.PadIso e e' g) :
    X.toPV.act g (anchor T a e) = anchor T a e' := by
  let i : fixer F := ⟨g, Tr.Fixes.mono hg h.le⟩
  change (X.auto d).act i (T.ctr e - a) = T.ctr e' - a
  rw [← Tr.Twist.sub_act T i, T.cov e e' i he, h.defined i hg]

set_option maxRecDepth 100000 in
theorem Origin.marks_one (h : Origin S u p T K a) :
    Marks u K (ell u - u.Y) (fun e : Pad p => fun _ : Unit => u.D • anchor T a e) where
  pos := ell_sub_Y_pos u
  size := .inl ⟨by simp, (Nat.sub_add_cancel (Y_le_ell_nat u)).le⟩
  rat e _ := Met.Defined.rat_nsmul (defMono d (h.le.trans le_sup_left)) _ (h.rat_anchor e)
  sep _ i j hij := (hij (Subsingleton.elim _ _)).elim
  cov g hg e e' he _ := by
    rw [Met.St.act_nsmul (d (Tr.Fixes.mono hg h.le)), h.cov_anchor hg he]

open Classical in
def pair {X : AV} (τ : X.pts) : Finset X.pts := {0, τ}

theorem mem_pair {X : AV} {τ i : X.pts} : i ∈ pair τ ↔ i = 0 ∨ i = τ := by simp [pair]

theorem pair_tors {τ : X.pts} (ht : u.D • τ = 0) (i : pair τ) : u.D • i.val = 0 := by
  rcases mem_pair.mp i.property with h|h
  · rw [h, smul_zero]
  · rw [h, ht]

theorem pair_nonempty {X : AV} (τ : X.pts) : Nonempty (pair τ) := ⟨⟨0, mem_pair.mpr (.inl rfl)⟩⟩

set_option maxRecDepth 100000 in
theorem Origin.marks_pair (h : Origin S u p T K a) {τ : X.pts} (ht : u.D • τ = 0)
    (hsep : ∀ e : Pad p, ∀ x y : X.pts, u.D • x = u.D • y → x ≠ y →
      X.chord (.fin e) x y = 1) :
    Marks u K (ordSw u) (fun e : Pad p => fun i : pair τ => anchor T a e + i.val) where
  pos := ordSw_pos u
  size := .inr ⟨by classical rw [Fintype.card_coe]; exact Finset.card_le_two, Y_ordSw_le u⟩
  rat e i := Met.Defined.rat_add (defMono d (h.le.trans le_sup_left)) (h.rat_anchor e)
    (Met.Rat.mono (h.grid _ (pair_tors ht i)) le_sup_left)
  sep e i j hij := by
    apply hsep
    · rw [smul_add, smul_add, pair_tors ht i, pair_tors ht j]
    · exact fun he => hij (Subtype.ext (add_left_cancel he))
  cov g hg e e' he i := by
    rw [Met.St.act_add (d (Tr.Fixes.mono hg h.le)), h.cov_anchor hg he,
      Met.Rat.act (h.grid _ (pair_tors ht i)) hg]

end Center

/-! ## Pay -/

section Pay

theorem v_p {p : Nat.Primes} (e : Pad p) : (World.fin e).v (p.val : ℂ) = (p.val : ℝ)⁻¹ := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  rw [Conjectures.Bsd.ShaAvCoarseShiftLaw.W.v_nat_fin]
  exact Padic.norm_p

variable [NNData] {X : AV} {u : ParamV} {K : Amb} {p : Nat.Primes} {ι : Type} {m : ℕ} {C : ℝ}

set_option maxRecDepth 100000 in
theorem span_paid
    (z : Pad p → ι → X.pts)
    (hs : sec X 1 (ell u) ≤ Submodule.span ℂ
      {f | SmallSec X 1 (ell u) X.toPV.act K (C * ell u) f})
    (hc : C ≤ u.Y) (he : avE X ≤ u.Y)
    (hp : log p.val ≤ 2 * u.P) (hm : m ≤ ell u) :
    sec X 1 (ell u) ≤ Submodule.span ℂ (family u K m z u.P) := by
  have hpn := p.prop.pos
  let c : ℂ := (p.val : ℂ) ^ (m * avE X)
  have cn : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpn.ne')
  let cost := ((m * avE X : ℕ) : ℝ) * log p.val
  have hv (w : World) : w.v c ≤ exp (winf cost w) := by
    simp only [c, map_pow]
    cases w with
    | inf g =>
      rw [Conjectures.Bsd.ShaAvCoarseShiftLaw.W.inf_nat]
      change _ ≤ exp cost
      simp only [cost]
      rw [exp_nat_mul, exp_log (by exact_mod_cast hpn)]
    | fin e =>
      change _ ≤ exp 0
      rw [exp_zero]
      exact pow_le_one₀ ((World.fin e).v.nonneg _)
        (Conjectures.Bsd.ShaAvCoarseShiftLaw.W.ultra_nat _ _)
  refine hs.trans (Submodule.span_le.mpr fun f hf => ?_)
  change SmallSec X 1 (ell u) X.toPV.act K (C * ell u) f at hf
  rw [← inv_smul_smul₀ cn f]
  apply Submodule.smul_mem
  refine Submodule.subset_span
    ⟨Adelic.AV.SmallSec.mono (Adelic.AV.SmallSec.smul hf (pow_mem (natCast_mem K _) _) hv) ?_, ?_⟩
  · exact pay_bound u hc he hp (log_nonneg (by exact_mod_cast p.prop.one_le)) hm
  · intro e i x _
    rw [Adelic.AV.fee_smul]
    have t : (World.fin e).v c = (p.val : ℝ)⁻¹ ^ (m * avE X) := by
      simp only [c]
      rw [map_pow, v_p]
    rw [t]
    exact mul_le_of_le_one_right (by positivity) (Adelic.AV.SmallSec.fin hf _ _)

end Pay

/-! ## Extract -/

section Extract

variable {X : AV} {F K : Amb} [NumberField K] {d : X.Defined F}
variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes}
  {T : @Twist F X.pts X.add (X.auto d)} {a : X.pts}

theorem Origin.fine (h : Origin S u p T K a)
    {L : Amb} [NumberField L] (hkl : K ≤ L) {b : X.pts} (hb : X.Rat L b)
    (bud : EndBudget S u p L) : SAV.Approx.Fine S u p T L (a + b) :=
  ⟨h.le.trans hkl, fun _ ht => Met.Rat.mono (h.grid _ ht) hkl,
    Tr.Twist.Defined.add_auto (Tr.Action.Defined.mono h.defined hkl)
      ((Tr.AV.auto_defined_of_le X d (h.le.trans hkl)).mpr hb),
    Met.Defined.rat_add (defMono d (h.le.trans (Tr.le_alg K))) h.ralg
      (Met.Rat.mono hb (Tr.le_alg L)),
    bud.unram, bud.logdeg, bud.disc, bud.exc⟩

variable [MetricKit] [X.Algebraic] [X.Standard]

set_option maxRecDepth 100000 in
theorem ordinary_offset {b : X.pts} {e : Pad p} (hs : X.slack.toFun (.fin e) = 1)
    (hu : (World.fin e).v (u.D : ℂ) = 1)
    (hb : X.chord (.fin e) (u.D • b) (u.D • anchor T a e) < 1) :
    ∃ τ, u.D • τ = 0 ∧ X.chord (.fin e) (a + b) (T.ctr e + τ) < 1 := by
  have eq : a + b - T.ctr e = b - anchor T a e := by unfold anchor; abel
  have hc : X.chord (.fin e) (u.D • (a + b - T.ctr e)) 0 < 1 := by
    rwa [eq, smul_sub, Met.chord_sub_zero X hs]
  obtain ⟨τ, ht, h⟩ := Met.exists_torsion_near X hs hu hc
  refine ⟨τ, ht, ?_⟩
  rw [show a + b = T.ctr e + (a + b - T.ctr e) by abel, Met.chord_add_left X hs, h]
  exact hc

set_option maxRecDepth 100000 in
theorem ordinary_height (h : Origin S u p T K a)
    {b : X.pts} (hb : X.Rat alg b)
    (ht : X.height (u.D • b) ≤ u.X ^ 2 * u.P) :
    X.height (a + b) ≤ u.P ^ 2 / (u.D : ℝ) ^ 2 := by
  rw [Met.height_nsmul X _ hb] at ht
  exact (Met.height_add_le X h.ralg hb).trans (ord_height u h.height ht)

variable [NNData]

set_option maxRecDepth 100000 in
theorem Origin.output
    (h : Origin S u p T K a)
    (roots : Roots d S u) (div : CanDivide d S u p)
    (hd : u.dim = X.g) (hp : u.P ≤ log p.val) (hp' : log p.val ≤ 2 * u.P)
    (hs : ∀ e : Pad p, X.slack.toFun (.fin e) = 1) (hu : ¬ p.val ∣ u.D)
    (ordinary : sec X 1 (ell u) ≤ Submodule.span ℂ
      (family u K (ell u - u.Y) (fun e : Pad p => fun _ : Unit => u.D • anchor T a e) u.P))
    (switches : ∀ τ : X.pts, u.D • τ = 0 →
      sec X 1 (ell u) ≤ Submodule.span ℂ
        (family u K (ordSw u) (fun e : Pad p => fun i : pair τ => anchor T a e + i.val) 1)) :
    SAV.Approx.Output S u p T := by
  have unit (e : Pad p) : (World.fin e).v (u.D : ℂ) = 1 :=
    (Conjectures.Bsd.ShaAvCoarseShiftLaw.W.v_nat_unit e _).mpr hu
  have lo : 1 ≤ u.P := V.one_le_P u
  constructor
  · obtain ⟨L, nL, b, hkl, hb, bud, ht, ho⟩ :=
      roots p hp hp' K h.le h.budget _ _ h.marks_one _ lo le_rfl ordinary
        (1 - (u.P ^ 200)⁻¹) (one_sub_P200_nonneg u)
        (by rw [← hd]; exact ordinary_fraction u le_rfl)
    obtain ⟨H, nH, b', hl, bud', hb', rfl⟩ := div L (h.le.trans hkl) bud b hb
    exact ⟨H, nH, a + b', h.fine (hkl.trans hl) hb' bud',
      ordinary_height h (Met.Rat.mono hb' (Tr.le_alg H)) ht,
      Adelic.Often.imp (Adelic.Often.mono (ho ()) hl) le_rfl
        (fun e => ordinary_offset (hs e) (unit e))⟩
  · intro τ ht
    have sep : ∀ e : Pad p, ∀ x y : X.pts,
        u.D • x = u.D • y → x ≠ y → X.chord (.fin e) x y = 1 :=
      fun e _ _ he hne => Met.torsion_sep X (hs e) (unit e) hne he
    have := pair_nonempty τ
    have hf0 : 0 ≤ u.f := by
      rw [V.f_def]; exact div_nonneg (pow_nonneg (V.X_pos u).le _) (V.P_pos u).le
    obtain ⟨L, nL, b, hkl, hb, bud, htb, ho⟩ :=
      roots p hp hp' K h.le h.budget _ _ (h.marks_pair ht sep) _ le_rfl lo (switches τ ht)
        _ hf0 (by rw [← hd]; exact switch_fraction u)
    have freq (t : X.pts) (hm : t ∈ pair τ) : Often L u.f
        (fun e : Pad p => X.chord (.fin e) (a + b) (T.ctr e + t) < 1) := by
      refine Adelic.Often.imp (ho ⟨t, hm⟩) le_rfl (fun e he => ?_)
      rw [show T.ctr e + t = a + (anchor T a e + t) by unfold anchor; abel,
        Met.chord_add_left X (hs e)]
      exact he
    refine ⟨L, nL, a + b, h.fine hkl hb (after_root bud), ?_, ?_,
      freq τ (mem_pair.mpr (.inr rfl))⟩
    · exact (Met.height_add_le X h.ralg (Met.Rat.mono hb (Tr.le_alg L))).trans
        (sw_height u h.height htb)
    · simpa using freq 0 (mem_pair.mpr (.inl rfl))

end Extract

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Approx
