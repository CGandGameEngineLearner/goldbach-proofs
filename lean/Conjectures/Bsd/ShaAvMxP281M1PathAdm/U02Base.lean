import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvCoarseShiftLaw
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U01TaylorPure

/-!
# U02Base — Direct-layered bridge over ClosureShaAvCoarseV1, ClosureShaAvArenaV2, and ShaAvCoarseShiftLaw
Zero shadow definitions of `World`, `Slack`, `PV`, `AV`, `MetricKit`, `ShiftLaw`, `TorusKit`, `ArchTorusKit`, or `Pole`.
All metric lemmas are discharged unconditionally via `ShaAvCoarseShiftLaw.MetricBuild.metricKit_uncond`.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxU

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Filter

/-! ### Unconditional MetricKit & ShiftLaw (from ShaAvCoarseShiftLaw) -/

theorem metricKit_uncond : MetricKit := MetricBuild.metricKit_uncond

theorem shiftLaw_uncond : ShiftLaw := Conjectures.Bsd.ShaAvCoarseShiftLaw

/-! ### Slack helpers on Conjectures.Bsd.ShaAvCoarseV1.Slack -/

namespace Slx

lemma same_inf (c : Slack) (e e' : AutC) : c.toFun (.inf e) = c.toFun (.inf e') := by
  have hw : ShaAvCoarseV1.wact (.inf e) (e'.trans e.symm) = .inf e' := by
    simp only [ShaAvCoarseV1.wact]; congr 1; ext x; simp
  have h := Sl.wact c (.inf e) (e'.trans e.symm)
  rw [hw] at h
  exact h.symm

lemma same_fin (c : Slack) {p : Nat.Primes} (e e' : ℂ ≃+* Cp p) :
    c.toFun (.fin e) = c.toFun (.fin e') := by
  have hw : ShaAvCoarseV1.wact (.fin e) (e'.trans e.symm) = .fin e' := by
    simp only [ShaAvCoarseV1.wact]; congr 1; ext x; simp
  have h := Sl.wact c (.fin e) (e'.trans e.symm)
  rw [hw] at h
  exact h.symm

lemma finite_range (c : Slack) : (Set.range c.toFun).Finite := by
  classical
  let S : Set Nat.Primes := {p : Nat.Primes | ∃ e : ℂ ≃+* Cp p, c.toFun (.fin e) ≠ 1}
  have hS : S.Finite := by
    refine (Filter.eventually_cofinite.mp (Sl.cofinite c)).subset ?_
    intro p ⟨e, he⟩ h
    exact he (h e)
  let f : Nat.Primes → ℝ := fun p => if h : ∃ e : ℂ ≃+* Cp p, True then c.toFun (.fin h.choose) else 1
  refine (((hS.image f).insert (c.toFun (.inf (RingEquiv.refl ℂ)))).insert 1).subset ?_
  rintro _ ⟨w, rfl⟩
  cases w with
  | inf g =>
    exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl (same_inf c g (RingEquiv.refl ℂ))))
  | fin e =>
    rename_i p
    by_cases hp : p ∈ S
    · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨p, hp, ?_⟩)
      have hex : ∃ e' : ℂ ≃+* Cp p, True := ⟨e, trivial⟩
      change (if h : ∃ e' : ℂ ≃+* Cp p, True then c.toFun (.fin h.choose) else 1) = c.toFun (.fin e)
      rw [dif_pos hex]
      exact same_fin c hex.choose e
    · by_cases h1 : c.toFun (.fin e) = 1
      · exact Set.mem_insert_iff.mpr (Or.inl h1)
      · exact (hp ⟨e, h1⟩).elim

def bound (c : Slack) : ℝ := ⨆ w, c.toFun w

lemma le_bound (c : Slack) (w : World) : c.toFun w ≤ bound c :=
  le_ciSup (finite_range c).bddAbove w

lemma one_le_bound (c : Slack) : 1 ≤ bound c :=
  (Sl.one_le c (.inf (RingEquiv.refl ℂ))).trans (le_bound c _)

lemma bound_pos (c : Slack) : 0 < bound c :=
  zero_lt_one.trans_le (one_le_bound c)

lemma cofinite_v_le_one {x : ℂ} (hx : x ∈ alg) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, (World.fin e).v x ≤ 1 := by
  obtain ⟨c, hc⟩ := Sl.exists_majorant_v hx
  filter_upwards [Sl.cofinite c] with p hp e
  exact (hc (.fin e)).trans_eq (hp e)

end Slx

/-! ### Unconditional MetricLaws accessors on Conjectures.Bsd.ShaAvCoarseV1.SAV.AV -/

section MetricAccess

variable (X : AV) [X.Standard] [X.Algebraic]

lemma av_metricLaws (w : World) : X.MetricLaws w (X.slack.toFun w) (X.weight w) :=
  Classical.epsilon_spec (Classical.epsilon_spec (metricKit_uncond.exists_laws X) w)

lemma av_weight_pos (w : World) (x : X.pts) : 0 < X.weight w x :=
  (av_metricLaws X w).pos x

lemma av_weight_zero (w : World) : X.weight w 0 = 1 :=
  (av_metricLaws X w).zero

lemma av_weight_upper (w : World) (x : X.pts) :
    X.weight w x * X.toPV.size w x ≤ X.slack.toFun w :=
  (av_metricLaws X w).upper x

lemma av_weight_lower (w : World) (x : X.pts) :
    (X.slack.toFun w)⁻¹ ≤ X.weight w x * X.toPV.size w x :=
  (av_metricLaws X w).lower x

lemma av_weight_normer (w : World) (n : ℤ) (x : X.pts) :
    w.v (X.normer n x) * X.weight w x ^ (n.natAbs ^ 2) = X.weight w (n • x) :=
  (av_metricLaws X w).normer n x

lemma av_weight_normer_nat (w : World) (n : ℕ) (x : X.pts) :
    w.v (X.normer n x) * X.weight w x ^ (n ^ 2) = X.weight w (n • x) := by
  simpa using av_weight_normer X w n x

lemma av_weight_para (w : World) (x y : X.pts) :
    w.v (X.para x y) * X.weight w x ^ 2 * X.weight w y ^ 2 =
      X.weight w (x + y) * X.weight w (x - y) :=
  (av_metricLaws X w).para x y

lemma av_dup_coeff_le (w : World) (i : X.ι) (d) :
    w.v ((X.dup i).coeff d) ≤ X.slack.toFun w :=
  (av_metricLaws X w).dup i d

lemma av_addPoly_coeff_le (w : World) (i j : X.ι) (d) :
    w.v ((X.addPoly i j).coeff d) ≤ X.slack.toFun w :=
  (av_metricLaws X w).addPoly i j d

end MetricAccess

/-! ### PV Peak helpers on Conjectures.Bsd.ShaAvCoarseV1.SAV.PV -/

namespace PVU

lemma le_size (X : PV) (w : World) (x : X.pts) (i : X.ι) :
    w.v (X.coord x i) ≤ X.size w x :=
  W.le_sup w (X.coord x) i

lemma one_le_size (X : PV) (w : World) (x : X.pts) :
    1 ≤ X.size w x := by
  obtain ⟨i, hi, _⟩ := X.normalized x
  simpa [hi] using le_size X w x i

lemma size_pos (X : PV) (w : World) (x : X.pts) :
    0 < X.size w x :=
  zero_lt_one.trans_le (one_le_size X w x)

lemma exists_peak (X : PV) (w : World) (x : X.pts) :
    ∃ i, X.Peak w x i := by
  haveI : Nonempty X.ι := ⟨X.lead x⟩
  exact W.exists_eq_sup w (X.coord x)

lemma peak_ne {X : PV} {w : World} {x : X.pts} {i : X.ι} (hi : X.Peak w x i) :
    X.coord x i ≠ 0 := by
  intro hz
  have h : w.v (X.coord x i) = X.size w x := hi
  rw [hz, map_zero] at h
  linarith [one_le_size X w x]

end PVU

/-! ### Direct Eval Budget & Proximity over ClosureShaAvArenaV2.MX.Pole -/

section BudgetU

open Conjectures.Bsd.ShaAvArenaV2.MX

def baseSlack (X : AV) : Slack :=
  Sl.mul (Sl.arch (2 * Fintype.card X.ι + 2)) X.slack

structure Budget (X : AV) (b : X.ι → ℂ) (y : X.pts) (w : World) (D : ℝ) : Prop where
  one : 1 ≤ D
  cover : X.toPV.size w y ≤ X.slack.toFun w * D * w.v (b ⬝ᵥ X.coord y)

def evalRate (s : Slack) (l : ℕ) (w : World) (D : ℝ) : ℝ :=
  s.toFun w ^ (l + 1) * D

def proximity (X : AV) (b : X.ι → ℂ) (y : X.pts) (w : World) : ℝ :=
  (baseSlack X).toFun w ^ 3 / (X.weight w y * w.v (b ⬝ᵥ X.coord y))

lemma slack_le_base (X : AV) (w : World) : X.slack.toFun w ≤ (baseSlack X).toFun w := by
  rw [baseSlack, Sl.mul_apply]
  exact le_mul_of_one_le_left (Sl.nonneg _ _) (Sl.one_le_arch _ _)

lemma loss_le_base (X : AV) (w : World) {r : ℝ} (hr : r ≤ 2 * Fintype.card X.ι + 2) :
    w.loss r * X.slack.toFun w ≤ (baseSlack X).toFun w := by
  rw [baseSlack, Sl.mul_apply, Sl.arch_apply]
  apply mul_le_mul_of_nonneg_right _ (Sl.nonneg _ _)
  cases w with
  | inf _ => exact hr.trans (le_max_right 1 _)
  | fin _ => simp [W.loss_fin]

lemma loss_le_base' (X : AV) (w : World) {r : ℝ} (hr : r ≤ 2 * Fintype.card X.ι + 2) :
    w.loss r ≤ (baseSlack X).toFun w := by
  cases w with
  | inf _ =>
    rw [W.loss_inf]
    exact hr.trans ((le_max_right 1 _).trans
      (le_mul_of_one_le_right (by positivity) (Sl.one_le _ _)))
  | fin e =>
    simpa [W.loss_fin] using Sl.one_le (baseSlack X) (.fin e)

lemma two_le_base (X : AV) (w : World) : w.loss 2 ≤ (baseSlack X).toFun w :=
  loss_le_base' X w (by have : (0 : ℝ) ≤ Fintype.card X.ι := Nat.cast_nonneg _; linarith)

lemma card_le_base (X : AV) (w : World) : w.loss (Fintype.card X.ι) ≤ (baseSlack X).toFun w :=
  loss_le_base' X w (by have : (0 : ℝ) ≤ Fintype.card X.ι := Nat.cast_nonneg _; linarith)

variable {X : AV} [X.Standard] [X.Algebraic] {K : Amb} {b : X.ι → ℂ}

lemma size_zero_le (w : World) : X.toPV.size w 0 ≤ X.slack.toFun w := by
  simpa only [av_weight_zero X w, one_mul] using av_weight_upper X w 0

lemma pole_bound_base (h : Pole X K b) (w : World) (i) :
    w.v (b i) ≤ (baseSlack X).toFun w := by
  have hloss_nn : 0 ≤ w.loss (2 * Fintype.card X.ι) := W.loss_nonneg w (by positivity)
  refine (h.bound w i).trans ((mul_le_mul_of_nonneg_left (size_zero_le w) hloss_nn).trans ?_)
  exact loss_le_base X w (by have : (0 : ℝ) ≤ Fintype.card X.ι := Nat.cast_nonneg _; linarith)

lemma pole_bound_dot (h : Pole X K b) (w : World) (y : X.pts) :
    w.v (b ⬝ᵥ X.coord y) ≤ (baseSlack X).toFun w ^ 2 * X.toPV.size w y := by
  refine (W.v_sum w _ _ (r := (baseSlack X).toFun w * X.toPV.size w y)
    (mul_nonneg (Sl.nonneg _ _) (PVU.size_pos X.toPV w y).le) ?_).trans ?_
  · intro i _
    rw [map_mul]
    exact mul_le_mul (pole_bound_base h w i) (PVU.le_size X.toPV w y i)
      (w.v.nonneg _) (Sl.nonneg _ _)
  · rw [Finset.card_univ]
    have hmul := mul_le_mul_of_nonneg_right (card_le_base X w)
      (mul_nonneg (Sl.nonneg (baseSlack X) w) (PVU.size_pos X.toPV w y).le)
    simpa [pow_two, mul_assoc] using hmul

lemma pole_budget_zero (h : Pole X K b) (w : World) :
    Budget X b 0 w 1 := by
  refine ⟨le_rfl, ?_⟩
  simpa only [h.zero, map_one, mul_one] using size_zero_le (X := X) w

lemma pole_budget_proximity (h : Pole X K b) {y : X.pts} (hy : b ⬝ᵥ X.coord y ≠ 0) (w : World) :
    Budget X b y w (proximity X b y w) := by
  have hv : 0 < w.v (b ⬝ᵥ X.coord y) := w.v.pos hy
  have hwt : 0 < X.weight w y := av_weight_pos X w y
  have hup : X.weight w y * X.toPV.size w y ≤ X.slack.toFun w := av_weight_upper X w y
  have hsb : X.slack.toFun w ≤ (baseSlack X).toFun w := slack_le_base X w
  have hbd : w.v (b ⬝ᵥ X.coord y) ≤ (baseSlack X).toFun w ^ 2 * X.toPV.size w y :=
    pole_bound_dot h w y
  constructor
  · rw [proximity, one_le_div (mul_pos hwt hv)]
    calc X.weight w y * w.v (b ⬝ᵥ X.coord y)
        ≤ X.weight w y * ((baseSlack X).toFun w ^ 2 * X.toPV.size w y) :=
          mul_le_mul_of_nonneg_left hbd hwt.le
      _ = (baseSlack X).toFun w ^ 2 * (X.weight w y * X.toPV.size w y) := by ring
      _ ≤ (baseSlack X).toFun w ^ 2 * X.slack.toFun w := mul_le_mul_of_nonneg_left hup (sq_nonneg _)
      _ ≤ (baseSlack X).toFun w ^ 2 * (baseSlack X).toFun w := mul_le_mul_of_nonneg_left hsb (sq_nonneg _)
      _ = (baseSlack X).toFun w ^ 3 := by ring
  · rw [proximity, show X.slack.toFun w * ((baseSlack X).toFun w ^ 3 / (X.weight w y * w.v (b ⬝ᵥ X.coord y))) *
        w.v (b ⬝ᵥ X.coord y) = (X.slack.toFun w * (baseSlack X).toFun w ^ 3) / X.weight w y by field_simp]
    rw [le_div_iff₀ hwt]
    calc X.toPV.size w y * X.weight w y
        = X.weight w y * X.toPV.size w y := mul_comm _ _
      _ ≤ X.slack.toFun w := hup
      _ ≤ X.slack.toFun w * (baseSlack X).toFun w ^ 3 :=
          le_mul_of_one_le_right (Sl.pos _ _).le (one_le_pow₀ (Sl.one_le _ _))

end BudgetU

end Conjectures.Bsd.ShaAvMxU
