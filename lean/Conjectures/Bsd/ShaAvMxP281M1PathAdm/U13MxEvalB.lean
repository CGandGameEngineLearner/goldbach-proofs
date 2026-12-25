import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U12MxPathCoreB
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U13MxEvalA

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvMxU

local instance instCoeFunSlack_U13B : CoeFun Slack (fun _ => World → ℝ) := ⟨Slack.toFun⟩
local instance instOneSlack_U13B : One Slack := ⟨Sl.one⟩
local instance instMulSlack_U13B : Mul Slack := ⟨Sl.mul⟩
local instance instMaxSlack_U13B : Max Slack := ⟨Sl.sup⟩
local instance instPowSlack_U13B : Pow Slack ℕ := ⟨Sl.pow⟩
local instance instLESlack_U13B : LE Slack := ⟨fun a b => ∀ w, a w ≤ b w⟩
private lemma mul_apply' (c d : Slack) (w : World) : (c * d) w = c w * d w := rfl
private lemma sup_apply' (c d : Slack) (w : World) : (c ⊔ d) w = max (c w) (d w) := rfl
private lemma arch_apply' (r : ℝ) (w : World) : (Sl.arch r) w = max 1 (w.loss r) := rfl
private lemma le_alg (K : Amb) [NumberField K] : K ≤ alg := fun c hc => by
  obtain ⟨Q, hQ0, hQx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨c, hc⟩ : K)
  exact mem_algebraicClosure_iff.mpr ⟨Q, hQ0, by have := congrArg K.val hQx; simpa [Polynomial.aeval_def] using this⟩

/-!
# M12MxEvalB — MX.Eval.{Kit, Arithmetic, Proof}
Proves `theorem evalKit [NNTheory] [MetricKit] [PathKit] : EvalKit`.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

open OAI.NumberTheory.RankCircuits
open MvPowerSeries hiding X

/-! ### Eval/Kit -/

section

variable [NNData] (X : AV)

/-- Coefficient bounds, uniform in the center given only the budget. -/
def AtomBound (s : Slack) (t : X.Arc Unit) : Prop :=
  ∀ {K : OAI.NumberTheory.ShaFiniteness.Amb} {b}, Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b →
    ∀ {l m n} {x : X} {w : World} {D}, Budget X b ((2 ^ l : ℕ) • x) w D →
    ∀ (a : Atom X l m n) d k,
      w.v (coeff k (coeff d
        (pathPacket X b l (m + n) (X.lift x + t) (atom X l m n a)))) ≤
        evalRate s l w D ^ (4 ^ l * m + n + d.degree + k.degree)

/-- Sufficient growth estimates at all levels. -/
structure GrowthProps (s : Slack) : Prop where
  le : baseSlack X ≤ s
  atom : ∀ {t : X.Arc Unit}, (t = 0 ∨ ∃ a, t = X.param.axis a) → AtomBound X s t
  adm : ∀ {t : X.Arc Unit} {K : OAI.NumberTheory.ShaFiniteness.Amb}, t.base = 0 → t.Adm K →
    ∃ s', s ≤ s' ∧ AtomBound X s' t
  packet : ∀ (l : ℕ) (x : X) (w : World) {i}, X.Peak w x i → ∀ j,
    w.Gauss (fun _ => (s w ^ (l + 1))⁻¹)
      ((packetPoint X l x).aff i j) (w.loss 2)
  path : ∀ (l : ℕ) (x : X) (w : World) {t : X.Arc Unit},
    (t = 0 ∨ ∃ a, t = X.param.axis a) → ∀ {i}, X.Peak w x i → ∀ j,
    w.Gauss (fun _ => (s w ^ (l + 1))⁻¹)
      ((pathPoint X l (X.lift x + t)).aff i j) (w.loss 2)

/-- Single slack for all axis paths and ordinary points. -/
def evalSlack : Slack := Classical.epsilon (GrowthProps X)

end

class EvalKit [NNData] : Prop where
  growth (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g] : ∃ s, GrowthProps X s

section
variable [NNData] [EvalKit] (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g]

lemma growthProps : GrowthProps X (evalSlack X) :=
  Classical.epsilon_spec (EvalKit.growth X)

lemma packetPoint_gauss (l : ℕ) (x : X) (w : World) {i} (hi : X.Peak w x i) (j) :
    w.Gauss (fun _ => ((evalSlack X) w ^ (l + 1))⁻¹)
      ((packetPoint X l x).aff i j) (w.loss 2) :=
  (growthProps X).packet l x w hi j

lemma pathPoint_gauss (l : ℕ) (x : X) (w : World)
    {t : X.Arc Unit} (ht : t = 0 ∨ ∃ a, t = X.param.axis a)
    {i} (hi : X.Peak w x i) (j) :
    w.Gauss (fun _ => ((evalSlack X) w ^ (l + 1))⁻¹)
      ((pathPoint X l (X.lift x + t)).aff i j) (w.loss 2) :=
  (growthProps X).path l x w ht hi j

variable [MetricKit]

lemma size_zero_eval (w : World) : X.toPV.size w 0 ≤ (evalSlack X) w :=
  (size_zero_le X w).trans ((slack_le_base X w).trans ((growthProps X).le w))

variable {X} {K : OAI.NumberTheory.ShaFiniteness.Amb} {b : X.ι → ℂ}

lemma Conjectures.Bsd.ShaAvArenaV2.MX.Pole.size_zero (_h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b) (w : World) :
    X.toPV.size w 0 ≤ (evalSlack X) w := size_zero_eval X w

lemma Conjectures.Bsd.ShaAvArenaV2.MX.Pole.bound' (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b) (w : World) (i) :
    w.v (b i) ≤ (evalSlack X) w :=
  (pole_bound_base h w i).trans ((growthProps X).le w)

end

/-! ### Eval/Arithmetic -/

section

open OAI.NumberTheory.ShaFiniteness

variable {X : AV} {b : X.ι → ℂ} {l m n : ℕ} {K : Amb}
variable {σ : Type*} {ι κ : Type}

section

variable [X.Standard] {g : AutC}

lemma frame_act (hg : X.Stable g) (hb : ∀ i, g (b i) = b i)
    (l : ℕ) (x : X) :
    frame X b l (X.act g x) = g (frame X b l x) := by
  simp only [frame, dotProduct, ← AVX.stable_act_nsmul X hg, hg.coord_act, map_mul, map_sum, hb]
  exact congrArg (· * _) ((AVX.law_spec X).normer_act g hg (2 ^ l) x)

lemma atom_act (hg : X.Stable g) (a : Atom X l m n) (x : X) :
    atom X l m n a (X.act g x) = g (atom X l m n a x) := by
  have hn : X.normer (2 ^ l) (X.toPV.act g x) = g (X.normer (2 ^ l) x) := (AVX.law_spec X).normer_act g hg (2 ^ l) x
  simp only [atom, ← AVX.stable_act_nsmul X hg, hg.coord_act, map_mul, map_prod, hn]

lemma columns_act (hg : X.Stable g) {A : Matrix (Atom X l m n) κ ℂ}
    (hA : ∀ a c, g (A a c) = A a c) (c : κ) (x : X) :
    columns X A c (X.act g x) = g (columns X A c x) := by
  simp only [columns, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
    map_mul, atom_act hg, hA]

lemma frameEval_act (hg : X.Stable g) (hb : ∀ i, g (b i) = b i)
    {f f' : X → ℂ} (hf : ∀ x, f' (X.act g x) = g (f x))
    (l J : ℕ) (t : X.Arc σ) :
    frameEval X b l J (t.act g) f' =
      map (g : ℂ →+* ℂ) (frameEval X b l J t f) := by
  simp only [frameEval, t.act_form hg.toStable hf,
    t.act_form hg.toStable (frame_act hg hb l), map_mul, map_pow, ← series_inverse,
    PV.Inf.map_series_inverse]

lemma frameEval_mem (hX : X.Defined K) (hb : ∀ i, b i ∈ K)
    {f : X → ℂ} (hf : ∀ g, Fixes g K → ∀ x, f (X.act g x) = g (f x))
    (l J : ℕ) {t : X.Arc σ} (ht : t.Rat K) :
    ∀ d, coeff d (frameEval X b l J t f) ∈ K :=
  PV.Inf.coeff_mem_iff_fixed.mpr fun g hg => by
    rw [← frameEval_act (hX hg) (fun i => hg _ (hb i)) (hf g hg), ht.act hg]

end

variable [NNData] [PathKit]

lemma nsmul_packetPoint (X : AV) (l : ℕ) (x : X) :
    (2 ^ l : ℕ) • packetPoint X l x =
      X.lift ((2 ^ l : ℕ) • x) + X.param.arc 0 := by
  rw [packetPoint, smul_add, X.param.nsmul_inc, PV.Inf.lift_nsmul]

variable [NNTheory] [NumberField K] [Finite σ]

lemma packetPoint_rat (hX : X.Defined K) {x : X} (hx : X.Rat K x) (l : ℕ) :
    (packetPoint X l x).Rat K :=
  (PV.Inf.rat_lift hx).add (X.param.adm_inc hX (X.param_defined hX) l).rat hX

lemma pathPoint_rat (hX : X.Defined K) {t : X.Arc σ} (ht : t.Rat K) (l : ℕ) :
    (pathPoint X l t).Rat K :=
  (ht.rename _).add ((X.param.adm_inc hX (X.param_defined hX) l).rat.rename _) hX

variable [X.Standard]

lemma Conjectures.Bsd.ShaAvArenaV2.MX.Pole.packet_mem (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b) (hX : X.Defined K)
    {x : X} (hx : X.Rat K x) (a : Atom X l m n) (d : Fin X.g →₀ ℕ) :
    coeff d (packet X b l (m + n) x (atom X l m n a)) ∈ K :=
  frameEval_mem hX h.mem (fun _ hg => atom_act (hX hg) a)
    l (m + n) (packetPoint_rat hX hx l) d

lemma pathPacket_mem (hX : X.Defined K) (hb : ∀ i, b i ∈ K)
    {f : X → ℂ} (hf : ∀ g, Fixes g K → ∀ x, f (X.act g x) = g (f x))
    (l J : ℕ) {t : X.Arc σ} (ht : t.Rat K) (d) (k) :
    coeff k (coeff d (pathPacket X b l J t f)) ∈ K := by
  rw [pathPacket, coeff_coeff_curry]
  exact frameEval_mem hX hb hf _ _ (pathPoint_rat hX ht l) _

lemma Conjectures.Bsd.ShaAvArenaV2.MX.Pole.coeff_pathEval_mem (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b) (hX : X.Defined K)
    {g : ι → X} (hg : ∀ i, X.Rat K (g i)) {x : X} (hx : X.Rat K x)
    {t : X.Arc σ} (ht : t.Rat K)
    {A : Matrix (Atom X l m n) κ ℂ} (hA : ∀ a c, A a c ∈ K)
    (N : ℕ) (i c k) :
    coeff k (pathEval X b l (m + n) N g x t (columns X A) i c) ∈ K := by
  rw [pathEval_apply]
  exact pathPacket_mem hX h.mem
    (fun _ hf => columns_act (hX hf) (fun a c => hf _ (hA a c)) c)
    _ _ ((PV.Inf.rat_lift (fun j => Gal.mem_iff_fixed.mpr fun g' hg' => by rw [← (hX hg').toStable.coord_act, (hX hg').act_add, show X.toPV.act g' (g i.1) = g i.1 from X.toPV.coord_injective (funext fun k => by rw [(hX hg').toStable.coord_act, hg' _ (hg i.1 k)]), show X.toPV.act g' x = x from X.toPV.coord_injective (funext fun k => by rw [(hX hg').toStable.coord_act, hg' _ (hx k)])])).add ht hX) _ _

end

/-! ### Eval/Proof -/

variable [NNData]

private structure Start [MetricKit] (X : AV) (s : Slack) : Prop where
  enough (w) : Enough X w (s w)
  inc (l w) : PeakBound w (s w ^ (l + 7)) (X.param.inc l)

namespace Start

variable [MetricKit] {X : AV} [X.Standard] [X.Algebraic] {s : Slack}

lemma mono (h : Start X s) {s' : Slack} (hle : s ≤ s') : Start X s' where
  enough w := (h.enough w).mono (hle w)
  inc l w := (h.inc l w).relax (pow_le_pow_left₀ (Sl.nonneg s w) (hle w) _)

lemma exists_start [PathKit] [NNTheory] (X : AV) [X.Standard] [X.Algebraic] :
    ∃ s, Start X s := by
  obtain ⟨F, _, hX⟩ := AV.Algebraic.exists_defined (X := X)
  obtain ⟨b, hb⟩ := enough_exists X
  obtain ⟨c, hc⟩ := X.param.gauss_inc hX (X.param_defined hX)
  let s := b ⊔ c
  have he (w) : Enough X w (s w) := (hb w).mono (le_max_left ..)
  refine ⟨s, he, fun l w => ?_⟩
  rw [show l + 7 = (l + 1) + 6 by rfl, pow_add]
  apply PeakBound.of_coord _ (one_le_pow₀ (Sl.one_le s w)) (he w)
  intro i
  have h : Control w (c w ^ (l + 1)) ((X.param.inc l).coord i) (c w) := by
    simpa only [Control, inv_pow] using hc l w i
  have hle : c w ≤ s w := le_max_right ..
  exact (h.relax (pow_pos (Sl.pos c w) _) (pow_le_pow_left₀ (Sl.nonneg c w) hle _)).mono hle

lemma enlarge (h : Start X s)
    {I : Type} [Finite I] (t : I → X.Arc Unit)
    {K : OAI.NumberTheory.ShaFiniteness.Amb} (ht : ∀ a, (t a).Adm K) :
    ∃ s' : Slack, s ≤ s' ∧ Start X s' ∧ ∀ a w, PeakBound w (s' w ^ 7) (t a) := by
  obtain ⟨c, hc⟩ := Adm.uniform (fun ai : I × X.ι => (ht ai.1).coord ai.2)
  let s' := s ⊔ c
  have h' : Start X s' := h.mono (fun w => le_max_left (s w) (c w))
  refine ⟨s', fun w => le_max_left (s w) (c w), h', fun a w => ?_⟩
  rw [show s' w ^ 7 = s' w * s' w ^ 6 by rw [← pow_succ']]
  apply PeakBound.of_coord _ (Sl.one_le s' w) (h'.enough w)
  intro i
  have hle : c w ≤ s' w := le_max_right ..
  exact (Control.relax (hc w (a, i)) (Sl.pos c w) hle).mono hle

variable {t : X.Arc Unit}

lemma path (h : Start X s) (l : ℕ) (x : X) (w)
    (ht : PeakBound w (s w ^ 7) t) :
    PeakBound w (s w ^ (l + 63))
      (pathPoint X l (X.lift x + t)) := by
  have ht' := ht.relax (pow_le_pow_right₀ (Sl.one_le s w) (Nat.le_add_left 7 l))
  have ha := (PeakBound.lift w x ht'.one).add ht' (h.enough w)
  have hb := (h.inc l w).relax
    (le_mul_of_one_le_right ht'.pos.le (one_le_pow₀ (n := 28) (Sl.one_le s w)))
  rw [show l + 63 = (l + 7) + 28 + 28 by rfl, pow_add, pow_add _ _ 28]
  exact (ha.rename _).add (hb.rename _) (h.enough w)

private def slackPow (s : Slack) (n : ℕ) : Slack :=
  ⟨fun w => s w ^ n, fun w => one_le_pow₀ (Sl.one_le s w),
   fun w g => by simp [Sl.wact],
   by filter_upwards [Sl.cofinite s] with p hp e; rw [hp e, one_pow]⟩


private lemma eval_rate_pos {r D : ℝ} (hr : 0 < r) (hD : 0 < D) (n l : ℕ) :
    0 < (r ^ n) ^ (l + 1) * D :=
  mul_pos (pow_pos (pow_pos hr n) (l + 1)) hD

lemma bound (h : Start X s) (hz : t.base = 0)
    (ht : ∀ w, PeakBound w (s w ^ 7) t) :
    AtomBound X (slackPow s 100) t := by
  intro F b hp l m n x w D hb a d k
  have hR_def : evalRate (slackPow s 100) l w D = (s w ^ 100) ^ (l + 1) * D := rfl
  rw [hR_def]
  have h100 : s w ^ 100 = (s w ^ 10) ^ 10 := by rw [← pow_mul]
  rw [h100]
  have hr : 0 < ((s w ^ 10) ^ 10) ^ (l + 1) * D := by
    have hp10 : 0 < s w ^ 10 := pow_pos (Sl.pos s w) 10
    exact mul_pos (pow_pos (pow_pos hp10 10) (l + 1)) hb.pos
  have hc : Control w (((s w ^ 10) ^ 10) ^ (l + 1) * D)
      (frameEval X b l (m + n) (pathPoint X l (X.lift x + t)) (atom X l m n a))
      ((((s w ^ 10) ^ 10) ^ (l + 1) * D) ^ (4 ^ l * m + n)) := by
    apply (h.path l x w (ht w)).frame_atom (h.enough w) hp
    · simpa [hz] using hb
    · rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hb.pos.le
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (Sl.one_le s w) (by omega)
    · apply mul_le_mul_of_nonneg_right _ hb.pos.le
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ (Sl.one_le s w) (by omega)
  have he : (k.sumElim d).degree = d.degree + k.degree := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type, add_comm]
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    rfl
  rw [pathPacket, coeff_coeff_curry, add_assoc _ d.degree, ← he, pow_add]
  have hcu := hc.coeff_uniform (inv_pos.mpr hr) (k.sumElim d)
  have hpos : 0 < (((s w ^ 10) ^ 10) ^ (l + 1) * D) ^ (d.degree + k.degree) := pow_pos hr _
  rw [he, inv_pow] at hcu
  have hmul := mul_le_mul_of_nonneg_right hcu hpos.le
  rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
  rwa [he]

lemma props [PathKit] [NNTheory] (X : AV) [X.Standard] [X.Algebraic] :
    ∃ s, GrowthProps X s := by
  obtain ⟨s₀, h₀⟩ := exists_start X
  obtain ⟨F, _, hX⟩ := AV.Algebraic.exists_defined (X := X)
  obtain ⟨s, -, h, ha⟩ :=
    h₀.enlarge X.param.axis (X.param.adm_axis hX (X.param_defined hX))
  have ht {t : X.Arc Unit} (he : t = 0 ∨ ∃ a, t = X.param.axis a) :
      t.base = 0 ∧ ∀ w, PeakBound w (s w ^ 7) t := by
    rcases he with rfl | ⟨a, rfl⟩
    · exact ⟨rfl, fun w => PeakBound.zero w (one_le_pow₀ (Sl.one_le s w))⟩
    · exact ⟨X.param.axis_base a, ha a⟩
  refine ⟨slackPow s 100, ?_, fun he => h.bound (ht he).1 (ht he).2, ?_, ?_, ?_⟩
  · exact fun w => (h.enough w).base.trans (le_self_pow₀ (Sl.one_le s w) (by decide))
  · intro t K hz hadm
    obtain ⟨s', hle, h', ha'⟩ := h.enlarge (fun _ : Unit => t) (fun _ => hadm)
    exact ⟨slackPow s' 100, fun w => pow_le_pow_left₀ (Sl.nonneg s w) (hle w) _,
      h'.bound hz (ha' ())⟩
  · intro l x w i hi j
    have hp : PeakBound w ((slackPow s 100) w ^ (l + 1)) (packetPoint X l x) := by
      refine ((PeakBound.lift w x (h.inc l w).one).add (h.inc l w) (h.enough w)).relax ?_
      change s w ^ (l + 7) * s w ^ 28 ≤ (s w ^ 100) ^ (l + 1)
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (Sl.one_le s w) (by omega)
    exact hp.bound (by simpa) j
  · intro l x w t he i hi j
    have hp : PeakBound w ((slackPow s 100) w ^ (l + 1))
        (pathPoint X l (X.lift x + t)) := by
      refine (h.path l x w ((ht he).2 w)).relax ?_
      change s w ^ (l + 63) ≤ (s w ^ 100) ^ (l + 1)
      rw [← pow_mul]
      exact pow_le_pow_right₀ (Sl.one_le s w) (by omega)
    exact hp.bound (by simpa [(ht he).1]) j

end Start

theorem evalKit [NNTheory] [MetricKit] [PathKit] : EvalKit where
  growth X := Start.props X

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
