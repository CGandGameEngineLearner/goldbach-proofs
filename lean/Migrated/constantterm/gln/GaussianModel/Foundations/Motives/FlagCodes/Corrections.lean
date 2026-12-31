-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.FlagCodes.HighProbability
import GaussianModel.Foundations.Motives.Averages.Basic
import GaussianModel.Foundations.Motives.FlagGeometry.Height
import GaussianModel.Foundations.Motives.FlagGeometry.Completeness

noncomputable section
namespace GaussianFoundations.Motives.Arms
open Filter Topology MeasureTheory Set GaussianFoundations.Flag Real
open Integers (PrimePlace placesOver window most primesIn window_apply weight_pos most_iff)
variable {L : Lin} [World L] {y z R : L.SubspaceFlag} {ε h : ℝ} {I : Type*}

structure Ladder (L : Lin) [World L] (S : Set Site) where
  (R R' : ℕ → L.SubspaceFlag)
  neutral (a) : (R a).In (Neutral ·) ∧ (R' a).In (Neutral ·)
  on (a) : (R a).In (On S ·) ∧ (R' a).In (On S ·)

theorem height_add_neutral (n : R.In (Neutral ·)) : (y + R).height ≤ y.height := by simpa [height_eq_zero.2 n] using height_add_le y R

namespace Ladder
variable {S : Set Site} (K : Ladder L S) (s : List ℕ)

def descend (y : L.SubspaceFlag) : L.SubspaceFlag := s.foldr (fun a y => y + K.R a + K.R' a) y

@[simp] theorem descend_nil : K.descend [] y = y := rfl
@[simp] theorem descend_cons (a) : K.descend (a :: s) y = K.descend s y + K.R a + K.R' a := rfl

theorem d2_descend (y z) : d2 (K.descend s y) (K.descend s z) ≤ d2 y z := by
  induction s with
  | nil => rfl
  | cons a s h => simp only [descend_cons]; grw [d2_add_add_le, d2_add_add_le]; simpa

theorem height_descend (y) : (K.descend s y).height ≤ y.height := by
  induction s with
  | nil => rfl
  | cons a s h => exact (height_add_neutral (K.neutral a).2).trans ((height_add_neutral (K.neutral a).1).trans h)

theorem on_descend (o : y.In (On S ·)) : (K.descend s y).In (On S ·) := by
  induction s with
  | nil => exact o
  | cons a s h => exact (h.add (K.on a).1 (isLat_class _) (On.closed S _)).add (K.on a).2 (isLat_class _) (On.closed S _)

def Corrects (A C : ℕ → I → L.SubspaceFlag) : Prop := ∀ ε > 0, ∀ᶠ l in atTop, ∀ a ≤ l, ∀ i, d2 (K.descend (List.Ico a l) (A l i)) (C a i) ≤ ε

theorem exists_corrected {A : ℕ → L.SubspaceFlag} {e : ℕ → ℝ} (t : Tendsto e atTop (𝓝 0)) {n : ℕ}
    (h : ∀ a ≥ n, d2 (A (a + 1) + K.R a + K.R' a) (A a) + e (a + 1) ≤ e a) (a) :
    ∃ C, ∀ l ≥ n, a ≤ l → d2 (K.descend (List.Ico a l) (A l)) C ≤ e l := by
  have key l (p : n ≤ l) (q : a ≤ l) : ∀ m ≥ l, d2 (K.descend (List.Ico a m) (A m)) (K.descend (List.Ico a l) (A l)) ≤ e l - e m := by
    refine Nat.le_induction (by simp) fun m k i => ?_
    rw [List.Ico.succ_top (q.trans k), descend, List.foldr_append]
    exact (d2_triangle _ _ _).trans ((add_le_add (K.d2_descend _ (A (m + 1) + K.R m + K.R' m) _) i).trans (by linarith [h m (p.trans k)]))
  obtain ⟨C, c⟩ := exists_converges (y := fun l => K.descend (List.Ico a l) (A l)) fun ε p => by
    obtain ⟨N, c⟩ := Metric.cauchySeq_iff.1 t.cauchySeq ε p
    exact ⟨N + n + a, fun m k => (key _ (by omega) (by omega) m k).trans_lt (lt_of_abs_lt (c _ (by omega) m (by omega)))⟩
  refine ⟨C, fun l p q => ?_⟩
  simpa [d2_comm] using le_of_tendsto_of_tendsto (c.d2 (.const _)) (t.const_sub (e l)) (eventually_atTop.2 ⟨l, key l p q⟩)

namespace Corrects
variable {K} {A C : ℕ → I → L.SubspaceFlag} (c : K.Corrects A C) (a : ℕ) {i : I}
include c

theorem uniformly : TendstoUniformly (fun l i => Sq.mk (K.descend (List.Ico a l) (A l i))) (fun i => ⟨C a i⟩) atTop :=
  Metric.tendstoUniformly_iff.2 fun ε e => ((c _ (half_pos e)).and (eventually_ge_atTop a)).mono fun _ h i =>
    (d2_comm ..).trans_lt ((h.1 a h.2 i).trans_lt (half_lt_self e))

theorem converges (i) : Converges (fun l => K.descend (List.Ico a l) (A l i)) atTop (C a i) := converges_iff.2 ((c.uniformly a).tendsto_at i)

theorem height_le {H} (h : ∀ l, (A l i).height ≤ H) : (C a i).height ≤ H :=
  height_le_of_tendsto (c.converges a i).tendsto (.of_forall fun l => (K.height_descend ..).trans (h l))

theorem on (h : ∀ l, (A l i).In (On S ·)) : (C a i).In (On S ·) := (c.converges a i).isIn (On.closed S _) (.of_forall fun l => K.on_descend _ (h l))

theorem uniformContinuous {f : ℝ → I} (h : ∀ l, UniformContinuous fun x => Sq.mk (A l (f x))) : UniformContinuous fun x => Sq.mk (C a (f x)) :=
  ((c.uniformly a).comp f).uniformContinuous (.of_forall fun l =>
    (LipschitzWith.mk_one (f := fun y : Sq _ => Sq.mk (K.descend (List.Ico a l) y.1)) fun _ _ => K.d2_descend ..).uniformContinuous.comp (h l))

theorem continuous {f : ℝ → I} (h : ∀ l, Continuous fun x => Sq.mk (A l (f x))) : Continuous fun x => Sq.mk (C a (f x)) :=
  ((c.uniformly a).comp f).continuous (.of_forall fun l =>
    (LipschitzWith.mk_one (f := fun y : Sq _ => Sq.mk (K.descend (List.Ico a l) y.1)) fun _ _ => K.d2_descend ..).continuous.comp (h l))

end Corrects
end Ladder

variable [Sheaves L] [Places L] [Averages L] {D : PrimeDivisors L Nat.Primes}

variable (D) in
abbrev lowOrder (h : ℝ) (ω : PrimePlace L) : ℝ := h * (log ω.1 / ω.1) * D.ord ω.1 ω.2

end GaussianFoundations.Motives.Arms
