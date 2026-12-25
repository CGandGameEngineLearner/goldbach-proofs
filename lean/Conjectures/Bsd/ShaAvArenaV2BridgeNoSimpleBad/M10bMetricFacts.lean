import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M10aGreenQuad

/-!
Faithful verbatim port of ShaAV.Metric.* (Sup, Size, Slack, API, Chord, Aff, Rat,
Transport, Group, Height, Inertia) reusing Conjectures.Bsd.ShaAvCoarseV1.{World,
Slack, Ultra, SAV.PV, SAV.AV, SAV.MetricKit, SAV.MetricLaws, SAV.slack, SAV.weight,
SAV.height} directly with zero proxies and zero redefinitions.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.Metric

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvBridgeV1 Conjectures.Bsd.ShaAvBridgeV1.RC.EC
open Conjectures.Bsd.ShaAvBridgeV1.SF
open Real Filter

/-! ## World helpers (replacing Mist tactic & Ultra helpers) -/

lemma ultra_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) : Ultra (World.fin e).v := by
  have : Fact p.val.Prime := ⟨p.property⟩
  refine ⟨fun x y => ?_⟩
  change ‖e (x + y)‖ ≤ max ‖e x‖ ‖e y‖
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma loss_nonneg (w : World) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ w.loss r := by
  cases w with
  | inf _ => exact hr
  | fin _ => exact zero_le_one

lemma loss_one_le (w : World) {r : ℝ} (hr : 1 ≤ r) : 1 ≤ w.loss r := by
  cases w with
  | inf _ => exact hr
  | fin _ => exact le_rfl

lemma loss_pos (w : World) {r : ℝ} (hr : 0 < r) : 0 < w.loss r := by
  cases w with
  | inf _ => exact hr
  | fin _ => exact zero_lt_one

lemma loss_ultra (w : World) [Ultra w.v] (r : ℝ) : w.loss r = 1 := by
  cases w with
  | inf g =>
    exfalso
    have h := (inferInstance : Ultra (World.inf g).v).na 1 1
    change ‖g (1 + 1)‖ ≤ max ‖g 1‖ ‖g 1‖ at h
    rw [map_add, map_one] at h
    norm_num at h
  | fin _ => rfl

lemma v_add (w : World) (x y : ℂ) : w.v (x + y) ≤ w.loss 2 * max (w.v x) (w.v y) := by
  cases w with
  | inf g =>
    change ‖g (x + y)‖ ≤ 2 * max ‖g x‖ ‖g y‖
    rw [map_add]
    exact (norm_add_le _ _).trans (by linarith [le_max_left ‖g x‖ ‖g y‖, le_max_right ‖g x‖ ‖g y‖])
  | fin e =>
    haveI : Ultra (World.fin e).v := ultra_fin e
    simpa [World.loss] using (ultra_fin e).na x y

lemma v_sub (w : World) (x y : ℂ) : w.v (x - y) ≤ w.loss 2 * max (w.v x) (w.v y) := by
  simpa only [sub_eq_add_neg, AbsoluteValue.map_neg] using v_add w x (-y)

lemma v_sum {κ : Type*} (w : World) (s : Finset κ) (x : κ → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, w.v (x i) ≤ r) :
    w.v (∑ i ∈ s, x i) ≤ w.loss s.card * r := by
  cases w with
  | inf g =>
    change ‖g (∑ i ∈ s, x i)‖ ≤ (s.card : ℝ) * r
    rw [map_sum]
    calc ‖∑ i ∈ s, g (x i)‖ ≤ ∑ i ∈ s, ‖g (x i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ s, r := Finset.sum_le_sum fun i hi => h i hi
      _ = (s.card : ℝ) * r := by simp
  | fin e =>
    have : Fact (‹Nat.Primes›.val.Prime) := ⟨‹Nat.Primes›.property⟩
    change ‖e (∑ i ∈ s, x i)‖ ≤ 1 * r
    rw [one_mul]
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, map_zero, norm_zero]; exact hr
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (h a (Finset.mem_insert_self a t))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-! ## World.sup & World.wedge (Metric.Sup, Metric.Chord) -/

section SupWedge
variable (w : World) {ι : Type*}

lemma sup_of_isEmpty [IsEmpty ι] (x : ι → ℂ) : w.sup x = 0 := by
  simp [World.sup]

lemma sup_le_of_nonempty [Nonempty ι] {x : ι → ℂ} {r : ℝ} (h : ∀ i, w.v (x i) ≤ r) :
    w.sup x ≤ r := ciSup_le h

lemma sup_le {x : ι → ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, w.v (x i) ≤ r) :
    w.sup x ≤ r := by
  cases isEmpty_or_nonempty ι
  · simpa [sup_of_isEmpty] using hr
  · exact sup_le_of_nonempty w h

lemma sup_congr {w' : World} {x y : ι → ℂ} (h : ∀ i, w.v (x i) = w'.v (y i)) :
    w.sup x = w'.sup y := by simp only [World.sup, h]

lemma sup_neg (x : ι → ℂ) : w.sup (-x) = w.sup x :=
  sup_congr w fun _ => w.v.map_neg _

lemma sup_sub_comm (x y : ι → ℂ) : w.sup (x - y) = w.sup (y - x) := by
  rw [← neg_sub y, sup_neg]

lemma sup_zero : w.sup (0 : ι → ℂ) = 0 := by
  cases isEmpty_or_nonempty ι
  · exact sup_of_isEmpty w _
  · simp [World.sup]

section FiniteSup
variable [Finite ι]

lemma exists_eq_sup [Nonempty ι] (x : ι → ℂ) : ∃ i, w.v (x i) = w.sup x :=
  exists_eq_ciSup_of_finite

lemma le_sup (x : ι → ℂ) (i : ι) : w.v (x i) ≤ w.sup x :=
  le_ciSup (Set.finite_range (fun i => w.v (x i))).bddAbove i

lemma sup_lt_of_nonempty [Nonempty ι] {x : ι → ℂ} {r : ℝ} (h : ∀ i, w.v (x i) < r) :
    w.sup x < r := by
  obtain ⟨i, hi⟩ := exists_eq_sup w x
  exact hi ▸ h i

lemma sup_lt {x : ι → ℂ} {r : ℝ} (hr : 0 < r) (h : ∀ i, w.v (x i) < r) :
    w.sup x < r := by
  cases isEmpty_or_nonempty ι
  · simpa [sup_of_isEmpty] using hr
  · exact sup_lt_of_nonempty w h

lemma sup_nonneg (x : ι → ℂ) : 0 ≤ w.sup x := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [sup_of_isEmpty]
  · exact (w.v.nonneg _).trans (le_sup w x h.some)

lemma sup_eq_zero {x : ι → ℂ} : w.sup x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun i => ?_, by rintro rfl; exact sup_zero w⟩
  exact w.v.eq_zero.mp (le_antisymm ((le_sup w x i).trans h.le) (w.v.nonneg _))

lemma sup_pos {x : ι → ℂ} : 0 < w.sup x ↔ x ≠ 0 := by
  rw [← not_iff_not, not_lt, not_not]
  exact ⟨fun h => (sup_eq_zero w).mp (le_antisymm h (sup_nonneg w x)),
    fun h => by rw [h, sup_zero]⟩

lemma sup_smul (a : ℂ) (x : ι → ℂ) : w.sup (a • x) = w.v a * w.sup x := by
  cases isEmpty_or_nonempty ι
  · simp [sup_of_isEmpty]
  apply le_antisymm
  · refine sup_le_of_nonempty w fun i => ?_
    change w.v (a * x i) ≤ _
    rw [map_mul]
    exact mul_le_mul_of_nonneg_left (le_sup w x i) (w.v.nonneg a)
  · obtain ⟨i, hi⟩ := exists_eq_sup w x
    rw [← hi, ← map_mul]
    exact le_sup w (a • x) i

lemma sup_add (x y : ι → ℂ) :
    w.sup (x + y) ≤ w.loss 2 * max (w.sup x) (w.sup y) := by
  refine sup_le w (mul_nonneg (loss_nonneg w (by norm_num))
    (le_max_of_le_left (sup_nonneg w x))) fun i => ?_
  rw [Pi.add_apply]
  exact (v_add w _ _).trans (mul_le_mul_of_nonneg_left
    (max_le_max (le_sup w x i) (le_sup w y i)) (loss_nonneg w (by norm_num)))

lemma sup_sub (x y : ι → ℂ) :
    w.sup (x - y) ≤ w.loss 2 * max (w.sup x) (w.sup y) := by
  simpa only [sub_eq_add_neg, sup_neg] using sup_add w x (-y)

lemma sup_add_le (x y : ι → ℂ) : w.sup (x + y) ≤ w.sup x + w.sup y :=
  sup_le w (add_nonneg (sup_nonneg w _) (sup_nonneg w _)) fun i =>
    (w.v.add_le _ _).trans (add_le_add (le_sup w x i) (le_sup w y i))

lemma sup_sub_le (x y : ι → ℂ) : w.sup (x - y) ≤ w.sup x + w.sup y := by
  simpa only [sub_eq_add_neg, sup_neg] using sup_add_le w x (-y)

lemma sup_sum {κ : Type*} (s : Finset κ) (x : κ → ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, w.sup (x i) ≤ r) :
    w.sup (∑ i ∈ s, x i) ≤ w.loss s.card * r := by
  refine sup_le w (mul_nonneg (loss_nonneg w (Nat.cast_nonneg _)) hr) fun i => ?_
  rw [Finset.sum_apply]
  exact v_sum w s (fun j => x j i) hr fun j hj => (le_sup w (x j) i).trans (h j hj)

lemma sup_add_ultra [Ultra w.v] (x y : ι → ℂ) :
    w.sup (x + y) ≤ max (w.sup x) (w.sup y) := by
  simpa only [loss_ultra w, one_mul] using sup_add w x y

lemma sup_sub_ultra [Ultra w.v] (x y : ι → ℂ) :
    w.sup (x - y) ≤ max (w.sup x) (w.sup y) := by
  simpa only [loss_ultra w, one_mul] using sup_sub w x y

lemma sup_eq_of_sub_lt [Ultra w.v] {x y : ι → ℂ} (h : w.sup (x - y) < w.sup y) :
    w.sup x = w.sup y := by
  refine le_antisymm ?_ ?_
  · have h1 := sup_add_ultra w (x - y) y
    rw [sub_add_cancel] at h1
    exact h1.trans (max_le h.le le_rfl)
  · have h2 := sup_sub_ultra w x (x - y)
    rw [sub_sub_cancel] at h2
    rcases le_max_iff.mp h2 with hle | hle
    · exact hle
    · exact (h.not_ge hle).elim

end FiniteSup

lemma wedge_comm (x y : ι → ℂ) : w.wedge x y = w.wedge y x := by
  apply sup_congr w
  intro p
  rw [← w.v.map_neg]
  congr 1; ring

lemma wedge_self (x : ι → ℂ) : w.wedge x x = 0 := by
  simp only [World.wedge, mul_comm, sub_self]
  exact sup_zero w

section FiniteWedge
variable [Finite ι] (x y z : ι → ℂ)

lemma wedge_nonneg : 0 ≤ w.wedge x y := sup_nonneg w _

lemma le_wedge (i j : ι) : w.v (x i * y j - x j * y i) ≤ w.wedge x y :=
  le_sup w (fun p : ι × ι => x p.1 * y p.2 - x p.2 * y p.1) (i, j)

lemma wedge_eq_zero : w.wedge x y = 0 ↔ ∀ i j, x i * y j = x j * y i := by
  simp [World.wedge, sup_eq_zero w, funext_iff, sub_eq_zero]

lemma wedge_smul_left (a : ℂ) : w.wedge (a • x) y = w.v a * w.wedge x y := by
  unfold World.wedge
  rw [← sup_smul w]
  congr 1; funext p
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma wedge_smul_right (a : ℂ) : w.wedge x (a • y) = w.v a * w.wedge x y := by
  rw [wedge_comm, wedge_smul_left, wedge_comm]

lemma wedge_le : w.wedge x y ≤ w.loss 2 * w.sup x * w.sup y := by
  have hl := loss_nonneg w (by norm_num : (0:ℝ) ≤ 2)
  refine sup_le w (mul_nonneg (mul_nonneg hl (sup_nonneg w x)) (sup_nonneg w y)) ?_
  rintro ⟨i, j⟩
  refine (v_sub w (x i * y j) (x j * y i)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hl
  · rw [map_mul]
    exact mul_le_mul (le_sup w x i) (le_sup w y j) (w.v.nonneg _) (sup_nonneg w x)
  · rw [map_mul, mul_comm (w.v (x j)), mul_comm (w.sup x)]
    exact mul_le_mul (le_sup w y i) (le_sup w x j) (w.v.nonneg _) (sup_nonneg w y)

lemma wedge_le_sub : w.wedge x y ≤ w.loss 2 * w.sup (x - y) * w.sup y := by
  have h : w.wedge x y = w.wedge (x - y) y := by
    apply sup_congr w; intro p; simp only [Pi.sub_apply]; congr 1; ring
  rw [h]; exact wedge_le w (x - y) y

lemma sup_sub_le_wedge (i : ι) : w.sup (y i • x - x i • y) ≤ w.wedge x y := by
  refine sup_le w (wedge_nonneg w x y) fun j => ?_
  simpa [mul_comm] using le_wedge w x y j i

lemma sub_le_wedge {x y : ι → ℂ} {i : ι} (hx : x i = 1) (hy : y i = 1) :
    w.sup (x - y) ≤ w.wedge x y := by
  simpa [hx, hy] using sup_sub_le_wedge w x y i

lemma wedge_triangle :
    w.wedge x z * w.sup y ≤ w.loss 2 ^ 2 *
      max (w.wedge x y * w.sup z) (w.wedge y z * w.sup x) := by
  cases isEmpty_or_nonempty ι
  · simp only [sup_of_isEmpty, mul_zero, max_self, le_refl]
  obtain ⟨k, hk⟩ := exists_eq_sup w y
  obtain ⟨⟨i, j⟩, hij⟩ := exists_eq_sup w
    (fun p : ι × ι => x p.1 * z p.2 - x p.2 * z p.1)
  change w.v (x i * z j - x j * z i) = w.wedge x z at hij
  rw [← hk, ← hij, ← map_mul]
  have id : (x i * z j - x j * z i) * y k =
      (x i * y k - x k * y i) * z j - (x j * y k - x k * y j) * z i +
        (y i * z j - y j * z i) * x k := by ring
  rw [id]
  have hl := loss_nonneg w (by norm_num : (0:ℝ) ≤ 2)
  have hl1 := loss_one_le w (by norm_num : (1:ℝ) ≤ 2)
  let M := max (w.wedge x y * w.sup z) (w.wedge y z * w.sup x)
  have h1 : w.v ((x i * y k - x k * y i) * z j) ≤ M := by
    rw [map_mul]
    exact (mul_le_mul (le_wedge w x y i k) (le_sup w z j) (w.v.nonneg _) (wedge_nonneg w x y)).trans
      (le_max_left _ _)
  have h2 : w.v ((x j * y k - x k * y j) * z i) ≤ M := by
    rw [map_mul]
    exact (mul_le_mul (le_wedge w x y j k) (le_sup w z i) (w.v.nonneg _) (wedge_nonneg w x y)).trans
      (le_max_left _ _)
  have h3 : w.v ((y i * z j - y j * z i) * x k) ≤ M := by
    rw [map_mul]
    exact (mul_le_mul (le_wedge w y z i j) (le_sup w x k) (w.v.nonneg _) (wedge_nonneg w y z)).trans
      (le_max_right _ _)
  have hM : 0 ≤ M := le_max_of_le_left (mul_nonneg (wedge_nonneg w x y) (sup_nonneg w z))
  calc w.v ((x i * y k - x k * y i) * z j - (x j * y k - x k * y j) * z i +
        (y i * z j - y j * z i) * x k)
      ≤ w.loss 2 * max (w.v ((x i * y k - x k * y i) * z j - (x j * y k - x k * y j) * z i))
          (w.v ((y i * z j - y j * z i) * x k)) := v_add w _ _
    _ ≤ w.loss 2 * max (w.loss 2 * M) M := by
        refine mul_le_mul_of_nonneg_left (max_le_max ?_ h3) hl
        exact (v_sub w _ _).trans (mul_le_mul_of_nonneg_left (max_le h1 h2) hl)
    _ = w.loss 2 ^ 2 * M := by
        rw [max_eq_left (le_mul_of_one_le_left hM hl1), sq, mul_assoc]

end FiniteWedge
end SupWedge

/-! ## Slack helpers (Metric.Slack) -/

section SlackHelpers
variable (c d : Slack)

lemma slack_ext {c d : Slack} (h : ∀ w, c.toFun w = d.toFun w) : c = d := by
  cases c; cases d; congr; exact funext h

lemma slack_one_le (w : World) : 1 ≤ c.toFun w := c.one_le' w
lemma slack_pos (w : World) : 0 < c.toFun w := zero_lt_one.trans_le (c.one_le' w)
lemma slack_nonneg (w : World) : 0 ≤ c.toFun w := (slack_pos c w).le
lemma slack_wact (w : World) (g : AutC) : c.toFun (wact w g) = c.toFun w := c.wact' w g
lemma slack_over (K : Amb) : Over K c.toFun := over_iff.mpr fun _ _ _ => c.wact' ..

lemma slack_wFinite_log : WFinite (fun w => Real.log (c.toFun w)) := by
  refine ⟨⟨⊥, inferInstance, fun _ _ h => congrArg _ (slack_over c ⊥ h)⟩, ?_⟩
  filter_upwards [c.cofinite'] with p hp e
  rw [hp, Real.log_one]

end SlackHelpers

/-! ## PV helpers (Size, Chord, Aff, Rat, Transport, Inertia) -/

section PVHelpers
variable (X : PV) (w : World) (x y z : X.pts)

def pvAff (x : X.pts) (i j : X.ι) : ℂ := X.coord x j / X.coord x i

lemma pv_le_size (i : X.ι) : w.v (X.coord x i) ≤ X.size w x := by
  letI := X.fin
  exact le_sup w (X.coord x) i

lemma pv_one_le_size : 1 ≤ X.size w x := by
  obtain ⟨i, hi, _⟩ := X.normalized x
  simpa [hi] using pv_le_size X w x i

lemma pv_size_pos : 0 < X.size w x := zero_lt_one.trans_le (pv_one_le_size X w x)

lemma pv_exists_peak : ∃ i, X.Peak w x i := by
  letI := X.fin
  have : Nonempty X.ι := ⟨X.lead x⟩
  exact exists_eq_sup w (X.coord x)

lemma pv_peak_ne {i : X.ι} (h : X.Peak w x i) : X.coord x i ≠ 0 := by
  intro hz
  have h0 : X.size w x = 0 := by rw [← h, hz, map_zero]
  linarith [pv_size_pos X w x]

lemma pv_chord_comm : X.chord w x y = X.chord w y x := by
  unfold PV.chord; rw [wedge_comm, mul_comm]

lemma pv_chord_self : X.chord w x x = 0 := by
  simp [PV.chord, wedge_self]

lemma pv_chord_nonneg : 0 ≤ X.chord w x y := by
  letI := X.fin
  unfold PV.chord
  exact div_nonneg (wedge_nonneg w _ _) (mul_nonneg (pv_size_pos X w x).le (pv_size_pos X w y).le)

lemma pv_wedge_coord : w.wedge (X.coord x) (X.coord y) =
    X.chord w x y * X.size w x * X.size w y := by
  unfold PV.chord
  have hx := (pv_size_pos X w x).ne'
  have hy := (pv_size_pos X w y).ne'
  field_simp [hx, hy]

lemma pv_coord_eq_of_wedge {x y : X.pts} (hw : ∀ i j, X.coord x i * X.coord y j = X.coord x j * X.coord y i) :
    x = y := by
  letI := X.ord
  obtain ⟨i, hi, i0⟩ := X.normalized x
  obtain ⟨j, hj, j0⟩ := X.normalized y
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have := hw i j; rw [hi, hj, j0 i h] at this; norm_num at this
    · exact h
    · have := hw i j; rw [hi, hj, i0 j h] at this; norm_num at this
  subst j
  apply X.coord_injective; funext k
  have := hw k i
  rw [hi, hj, mul_one, one_mul] at this
  exact this

lemma pv_chord_eq_zero {x y : X.pts} : X.chord w x y = 0 ↔ x = y := by
  letI := X.fin
  constructor
  · intro h
    have hw : w.wedge (X.coord x) (X.coord y) = 0 := by rw [pv_wedge_coord, h]; ring
    exact pv_coord_eq_of_wedge X ((wedge_eq_zero w _ _).mp hw)
  · rintro rfl; exact pv_chord_self X w x

lemma pv_chord_le : X.chord w x y ≤ w.loss 2 := by
  letI := X.fin
  unfold PV.chord
  rw [div_le_iff₀ (mul_pos (pv_size_pos X w x) (pv_size_pos X w y))]
  simpa only [PV.size, mul_assoc] using wedge_le w (X.coord x) (X.coord y)

lemma pv_chord_triangle :
    X.chord w x z ≤ w.loss 2 ^ 2 * max (X.chord w x y) (X.chord w y z) := by
  letI := X.fin
  have hx := pv_size_pos X w x
  have hy := pv_size_pos X w y
  have hz := pv_size_pos X w z
  have h := wedge_triangle w (X.coord x) (X.coord y) (X.coord z)
  rw [pv_wedge_coord, pv_wedge_coord, pv_wedge_coord] at h
  change X.chord w x z * X.size w x * X.size w z * X.size w y ≤
    w.loss 2 ^ 2 * max (X.chord w x y * X.size w x * X.size w y * X.size w z)
      (X.chord w y z * X.size w y * X.size w z * X.size w x) at h
  have hpos : 0 < X.size w x * X.size w y * X.size w z := by positivity
  have eqL : X.chord w x z * X.size w x * X.size w z * X.size w y =
      X.chord w x z * (X.size w x * X.size w y * X.size w z) := by ring
  have eq1 : X.chord w x y * X.size w x * X.size w y * X.size w z =
      X.chord w x y * (X.size w x * X.size w y * X.size w z) := by ring
  have eq2 : X.chord w y z * X.size w y * X.size w z * X.size w x =
      X.chord w y z * (X.size w x * X.size w y * X.size w z) := by ring
  rw [eqL, eq1, eq2, ← max_mul_of_nonneg _ _ hpos.le, ← mul_assoc (w.loss 2 ^ 2)] at h
  exact le_of_mul_le_mul_right h hpos

lemma pv_chord_triangle_ultra [Ultra w.v] :
    X.chord w x z ≤ max (X.chord w x y) (X.chord w y z) := by
  simpa [loss_ultra w] using pv_chord_triangle X w x y z

lemma pv_minor_le_chord (i j : X.ι) :
    w.v (X.coord x i * X.coord y j - X.coord x j * X.coord y i) ≤
      X.chord w x y * X.size w x * X.size w y := by
  letI := X.fin
  rw [← pv_wedge_coord]; exact le_wedge w _ _ i j

lemma pv_coord_le_chord (i : X.ι) :
    w.v (X.coord x i) / X.size w x ≤
      w.loss 2 * max (X.chord w x y) (w.v (X.coord y i) / X.size w y) := by
  letI := X.fin
  obtain ⟨j, hj⟩ := pv_exists_peak X w y
  have h := v_add w
    (X.coord x i * X.coord y j - X.coord x j * X.coord y i)
    (X.coord x j * X.coord y i)
  rw [sub_add_cancel, map_mul, hj] at h
  have hx := pv_size_pos X w x
  have hy := pv_size_pos X w y
  have h1 := pv_minor_le_chord X w x y i j
  have h2 : w.v (X.coord x j * X.coord y i) ≤
      X.size w x * w.v (X.coord y i) := by
    rw [map_mul]
    exact mul_le_mul_of_nonneg_right (pv_le_size X w x j) (w.v.nonneg _)
  have h3 := h.trans (mul_le_mul_of_nonneg_left (max_le_max h1 h2) (loss_nonneg w (by norm_num)))
  rw [div_le_iff₀ hx]
  calc w.v (X.coord x i)
      = w.v (X.coord x i) * X.size w y / X.size w y := by field_simp [hy.ne']
    _ ≤ w.loss 2 * max (X.chord w x y * X.size w x * X.size w y)
          (X.size w x * w.v (X.coord y i)) / X.size w y :=
        div_le_div_of_nonneg_right h3 hy.le
    _ = w.loss 2 * max (X.chord w x y) (w.v (X.coord y i) / X.size w y) * X.size w x := by
        rw [show X.chord w x y * X.size w x * X.size w y =
            X.chord w x y * (X.size w x * X.size w y) by ring,
          show X.size w x * w.v (X.coord y i) =
            (w.v (X.coord y i) / X.size w y) * (X.size w x * X.size w y) by field_simp [hy.ne'],
          ← max_mul_of_nonneg _ _ (mul_pos hx hy).le]
        field_simp [hy.ne']

lemma pv_wedge_rep (a b : ℂ) :
    w.wedge (a • X.coord x) (b • X.coord y) =
      X.chord w x y * w.sup (a • X.coord x) * w.sup (b • X.coord y) := by
  letI := X.fin
  rw [wedge_smul_left, wedge_smul_right, pv_wedge_coord,
    sup_smul, sup_smul]
  change w.v a * (w.v b * (X.chord w x y * X.size w x * X.size w y)) =
    X.chord w x y * (w.v a * X.size w x) * (w.v b * X.size w y)
  ring

lemma pv_chord_le_sub (a b : ℂ) :
    X.chord w x y * w.sup (a • X.coord x) ≤
      w.loss 2 * w.sup (a • X.coord x - b • X.coord y) := by
  letI := X.fin
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_smul, sub_zero]
    exact mul_le_mul_of_nonneg_right (pv_chord_le X w x y) (sup_nonneg w _)
  have hpos : 0 < w.sup (b • X.coord y) := by
    rw [sup_smul]
    exact mul_pos (w.v.pos hb) (pv_size_pos X w y)
  exact le_of_mul_le_mul_right (by rw [← pv_wedge_rep]; exact wedge_le_sub w _ _) hpos

lemma pv_sup_aff (x : X.pts) (i : X.ι) :
    w.sup (pvAff X x i) = X.size w x / w.v (X.coord x i) := by
  letI := X.fin
  have eq : pvAff X x i = (X.coord x i)⁻¹ • X.coord x :=
    funext fun _ => div_eq_inv_mul ..
  rw [eq, sup_smul, map_inv₀, div_eq_inv_mul]; rfl

lemma pv_chord_le_aff' (i j : X.ι) :
    X.chord w x y * w.sup (pvAff X x i) ≤ w.loss 2 * w.sup (pvAff X x i - pvAff X y j) := by
  have e1 : pvAff X x i = (X.coord x i)⁻¹ • X.coord x := funext fun _ => div_eq_inv_mul ..
  have e2 : pvAff X y j = (X.coord y j)⁻¹ • X.coord y := funext fun _ => div_eq_inv_mul ..
  rw [e1, e2]; exact pv_chord_le_sub X w x y _ _

lemma pv_chord_le_aff {i : X.ι} (hx : X.coord x i ≠ 0) :
    X.chord w x y ≤ w.loss 2 * w.sup (pvAff X x i - pvAff X y i) := by
  have h1 : 1 ≤ w.sup (pvAff X x i) := by
    rw [pv_sup_aff, one_le_div (w.v.pos hx)]
    exact pv_le_size X w x i
  calc X.chord w x y = X.chord w x y * 1 := (mul_one _).symm
    _ ≤ X.chord w x y * w.sup (pvAff X x i) := mul_le_mul_of_nonneg_left h1 (pv_chord_nonneg X w x y)
    _ ≤ w.loss 2 * w.sup (pvAff X x i - pvAff X y i) := pv_chord_le_aff' X w x y i i

lemma pv_peak_aff_le {i : X.ι} (hx : X.Peak w x i) (j : X.ι) :
    w.v (pvAff X x i j) ≤ 1 := by
  change w.v (X.coord x j / X.coord x i) ≤ 1
  rw [map_div₀, hx, div_le_one (pv_size_pos X w x)]
  exact pv_le_size X w x j

lemma pv_cofinite_size {x : X.pts} (hx : X.Rat alg x) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, X.size (.fin e) x = 1 := by
  letI := X.fin
  filter_upwards [eventually_all.mpr fun i => cofinite_v_le_one (hx i)] with p hp e
  exact le_antisymm (sup_le (.fin e) zero_le_one fun i => hp i e) (pv_one_le_size X (.fin e) x)

lemma pv_stable_size_act {g : AutC} (hg : X.Stable g) (w : World) (x : X.pts) :
    X.size w (X.act g x) = X.size (wact w g) x :=
  sup_congr w fun i => by rw [hg.coord_act, v_wact]

lemma pv_stable_chord_act {g : AutC} (hg : X.Stable g) (w : World) (x y : X.pts) :
    X.chord w (X.act g x) (X.act g y) = X.chord (wact w g) x y := by
  unfold PV.chord
  rw [pv_stable_size_act X hg, pv_stable_size_act X hg]
  congr 1
  apply sup_congr w
  intro p
  simp only [hg.coord_act, v_wact, map_sub, map_mul]

lemma pv_rat_size_eq {K : Amb} {w' : World} {x : X.pts} (hx : X.Rat K x)
    (h : ∀ z ∈ K, w.v z = w'.v z) : X.size w x = X.size w' x :=
  sup_congr w fun i => h _ (hx i)

lemma pv_rat_chord_eq {K : Amb} {w' : World} {x y : X.pts}
    (hx : X.Rat K x) (hy : X.Rat K y) (h : ∀ z ∈ K, w.v z = w'.v z) :
    X.chord w x y = X.chord w' x y := by
  unfold PV.chord
  rw [pv_rat_size_eq X w hx h, pv_rat_size_eq X w hy h]
  congr 1
  exact sup_congr w fun _ => h _ (K.sub_mem (K.mul_mem (hx _) (hy _)) (K.mul_mem (hx _) (hy _)))

lemma pv_rat_exists_numberField {x : X.pts} (hx : X.Rat alg x) :
    ∃ K : Amb, NumberField K ∧ X.Rat K x := by
  letI := X.fin
  refine ⟨IntermediateField.adjoin ℚ (Set.range (X.coord x)),
    numberField_adjoin (Set.finite_range _) (by rintro _ ⟨i, rfl⟩; exact hx i),
    fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

lemma pv_wFinite_log_size {x : X.pts} (hx : X.Rat alg x) :
    WFinite (fun w => log (X.size w x)) := by
  obtain ⟨K, _, h⟩ := pv_rat_exists_numberField X hx
  refine ⟨⟨K, inferInstance, fun _ _ he => congrArg _ (pv_rat_size_eq X _ h (fun _ hz => over_v hz he))⟩, ?_⟩
  filter_upwards [pv_cofinite_size X hx] with p hp e
  rw [hp, log_one]

/-- Inertia preserves residue disks (ShaAV.Metric.Inertia). -/
lemma pv_chord_inertia {p : Nat.Primes} {e : Pad p} {x : X.pts} {g : AutC}
    (hx : X.Rat (padAlg e) x) (hg : X.Stable g) (hi : g ∈ inertia e) :
    X.chord (.fin e) (X.act g x) x < 1 := by
  letI := X.fin
  haveI : Ultra (World.fin e).v := ultra_fin e
  obtain ⟨i, hp⟩ := pv_exists_peak X (.fin e) x
  have hn : X.coord (X.act g x) i ≠ 0 := by
    rw [hg.coord_act]; exact (map_ne_zero g.toRingHom).mpr (pv_peak_ne X (.fin e) x hp)
  apply (pv_chord_le_aff X (.fin e) (X.act g x) x hn).trans_lt
  rw [loss_ultra, one_mul]
  apply sup_lt (.fin e) one_pos
  intro j
  rw [Pi.sub_apply, show pvAff X (X.act g x) i j = g (pvAff X x i j) by
    simp [pvAff, hg.coord_act]]
  have : Pads := pads
  exact Pads.residue hi (div_mem (hx j) (hx i)) (pv_peak_aff_le X (.fin e) x hp j)

end PVHelpers

/-! ## AV helpers (API, Rat, Transport, Group, Height) -/

section AVHelpers
variable (X : AV)

lemma av_laws_valid [hS : X.Standard] : AV.LawData.Valid X (X.laws) :=
  Classical.epsilon_spec hS.exists_laws

lemma av_defined_alg [hA : X.Algebraic] : X.Defined alg := by
  obtain ⟨K, _, h⟩ := hA.exists_defined
  exact fun _ hg => h (Fixes.mono hg (le_alg K))

lemma av_defined_rat_iff {F : Amb} (h : X.Defined F) {x : X.pts} :
    X.toPV.Rat F x ↔ ∀ g, Fixes g F → X.toPV.act g x = x := by
  refine ⟨fun hx g hg => ?_, fun hx i => mem_iff_fixed.mpr fun g hg => ?_⟩
  · unfold PV.act
    have he : X.coord x = g ∘ X.coord x := funext fun i => (hg _ (hx i)).symm
    split
    · rename_i h'; exact X.coord_injective (h'.choose_spec.trans he.symm)
    · rename_i h'; exact (h' ⟨_, he⟩).elim
  · rw [← (h hg).coord_act, hx g hg]

lemma av_stable_act_zero {g : AutC} (hg : X.Stable g) :
    letI : AddCommGroup X.pts := X.add
    X.toPV.act g 0 = 0 := by
  letI : AddCommGroup X.pts := X.add
  exact add_left_cancel (show X.toPV.act g 0 + X.toPV.act g 0 = X.toPV.act g 0 + 0 by
    rw [← hg.act_add, add_zero, add_zero])

lemma av_stable_act_neg {g : AutC} (hg : X.Stable g) (x : X.pts) :
    letI : AddCommGroup X.pts := X.add
    X.toPV.act g (-x) = -X.toPV.act g x := by
  letI : AddCommGroup X.pts := X.add
  exact eq_neg_of_add_eq_zero_left (by rw [← hg.act_add, neg_add_cancel, av_stable_act_zero X hg])

lemma av_stable_act_sub {g : AutC} (hg : X.Stable g) (x y : X.pts) :
    letI : AddCommGroup X.pts := X.add
    X.toPV.act g (x - y) = X.toPV.act g x - X.toPV.act g y := by
  letI : AddCommGroup X.pts := X.add
  rw [sub_eq_add_neg, hg.act_add, av_stable_act_neg X hg, ← sub_eq_add_neg]

lemma av_stable_act_nsmul {g : AutC} (hg : X.Stable g) (n : ℕ) (x : X.pts) :
    letI : AddCommGroup X.pts := X.add
    X.toPV.act g (n • x) = n • X.toPV.act g x := by
  letI : AddCommGroup X.pts := X.add
  induction n with
  | zero => simpa using av_stable_act_zero X hg
  | succ n ih => rw [succ_nsmul, hg.act_add, ih, succ_nsmul]

lemma av_defined_rat_zero {F : Amb} (h : X.Defined F) :
    letI : AddCommGroup X.pts := X.add
    X.toPV.Rat F 0 :=
  (av_defined_rat_iff X h).mpr fun _ hg => av_stable_act_zero X (h hg)

lemma av_defined_rat_add {F : Amb} (h : X.Defined F) {x y : X.pts}
    (hx : X.toPV.Rat F x) (hy : X.toPV.Rat F y) :
    letI : AddCommGroup X.pts := X.add
    X.toPV.Rat F (x + y) :=
  (av_defined_rat_iff X h).mpr fun _ hg => by
    letI : AddCommGroup X.pts := X.add
    rw [(h hg).act_add, (av_defined_rat_iff X h).mp hx _ hg, (av_defined_rat_iff X h).mp hy _ hg]

lemma av_defined_rat_neg {F : Amb} (h : X.Defined F) {x : X.pts} (hx : X.toPV.Rat F x) :
    letI : AddCommGroup X.pts := X.add
    X.toPV.Rat F (-x) :=
  (av_defined_rat_iff X h).mpr fun _ hg => by
    letI : AddCommGroup X.pts := X.add
    rw [av_stable_act_neg X (h hg), (av_defined_rat_iff X h).mp hx _ hg]

lemma av_defined_rat_sub {F : Amb} (h : X.Defined F) {x y : X.pts}
    (hx : X.toPV.Rat F x) (hy : X.toPV.Rat F y) :
    letI : AddCommGroup X.pts := X.add
    X.toPV.Rat F (x - y) :=
  (av_defined_rat_iff X h).mpr fun _ hg => by
    letI : AddCommGroup X.pts := X.add
    rw [av_stable_act_sub X (h hg), (av_defined_rat_iff X h).mp hx _ hg,
      (av_defined_rat_iff X h).mp hy _ hg]

lemma av_defined_rat_nsmul {F : Amb} (h : X.Defined F) (n : ℕ) {x : X.pts}
    (hx : X.toPV.Rat F x) :
    letI : AddCommGroup X.pts := X.add
    X.toPV.Rat F (n • x) :=
  (av_defined_rat_iff X h).mpr fun _ hg => by
    letI : AddCommGroup X.pts := X.add
    rw [av_stable_act_nsmul X (h hg), (av_defined_rat_iff X h).mp hx _ hg]

def avRatGroup {F : Amb} (h : X.Defined F) : @AddSubgroup X.pts X.add.toAddGroup :=
  letI : AddCommGroup X.pts := X.add
  { carrier := {x | X.toPV.Rat F x}, zero_mem' := av_defined_rat_zero X h, add_mem' := av_defined_rat_add X h, neg_mem' := av_defined_rat_neg X h }

section WithMetric
variable [MetricKit] [X.Standard] [X.Algebraic]

lemma av_metricLaws (w : World) : X.MetricLaws w (X.slack.toFun w) (X.weight w) :=
  Classical.epsilon_spec (Classical.epsilon_spec (MetricKit.exists_laws X) w)

lemma av_weight_pos (w : World) (x : X.pts) : 0 < X.weight w x := (av_metricLaws X w).pos x
lemma av_weight_zero (w : World) :
    letI : AddCommGroup X.pts := X.add
    X.weight w 0 = 1 := (av_metricLaws X w).zero
lemma av_weight_upper (w : World) (x : X.pts) :
    X.weight w x * X.toPV.size w x ≤ X.slack.toFun w := (av_metricLaws X w).upper x
lemma av_weight_lower (w : World) (x : X.pts) :
    (X.slack.toFun w)⁻¹ ≤ X.weight w x * X.toPV.size w x := (av_metricLaws X w).lower x
lemma av_weight_normer_nat (w : World) (n : ℕ) (x : X.pts) :
    letI : AddCommGroup X.pts := X.add
    w.v (X.normer n x) * X.weight w x ^ (n ^ 2) = X.weight w (n • x) := by
  simpa using (av_metricLaws X w).normer n x
lemma av_weight_para (w : World) (x y : X.pts) :
    letI : AddCommGroup X.pts := X.add
    w.v (X.para x y) * X.weight w x ^ 2 * X.weight w y ^ 2 =
      X.weight w (x + y) * X.weight w (x - y) := (av_metricLaws X w).para x y

lemma av_weight_le (w : World) (x : X.pts) : X.weight w x ≤ X.slack.toFun w := by
  calc X.weight w x = X.weight w x * 1 := (mul_one _).symm
    _ ≤ X.weight w x * X.toPV.size w x :=
        mul_le_mul_of_nonneg_left (pv_one_le_size X.toPV w x) (av_weight_pos X w x).le
    _ ≤ X.slack.toFun w := av_weight_upper X w x

lemma av_weight_eq {w : World} (hs : X.slack.toFun w = 1) (x : X.pts) :
    X.weight w x = (X.toPV.size w x)⁻¹ := by
  have hu := av_weight_upper X w x
  have hl := av_weight_lower X w x
  rw [hs] at hu hl; norm_num at hl
  have he : X.weight w x * X.toPV.size w x = 1 := le_antisymm hu hl
  exact eq_inv_of_mul_eq_one_left he

lemma av_weight_le_of {w w' : World} {x y : X.pts}
    (h : ∀ n : ℕ, letI : AddCommGroup X.pts := X.add
      w.v (X.normer n x) * X.toPV.size w (n • x) =
      w'.v (X.normer n y) * X.toPV.size w' (n • y)) :
    X.weight w x ≤ X.weight w' y := by
  letI : AddCommGroup X.pts := X.add
  by_contra hlt
  push_neg at hlt
  have hv : 1 < X.weight w x / X.weight w' y :=
    (one_lt_div (av_weight_pos X w' y)).mpr hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (X.slack.toFun w * X.slack.toFun w') hv
  have hn' := hn.trans_le (pow_le_pow_right₀ hv.le (Nat.le_self_pow (by decide : 2 ≠ 0) n))
  apply hn'.not_ge
  rw [div_pow]
  have h1 := av_weight_normer_nat X w n x
  have h2 := av_weight_normer_nat X w' n y
  have hu := av_weight_upper X w (n • x)
  have hl := av_weight_lower X w' (n • y)
  have hpos1 : 0 < w.v (X.normer n x) * X.toPV.size w (n • x) := by
    refine mul_pos (w.v.pos ((av_laws_valid X).normer_ne_zero n x)) (pv_size_pos X.toPV w _)
  have hsp : 0 < X.slack.toFun w' := slack_pos X.slack w'
  have eq1 : X.weight w x ^ (n ^ 2) * (w.v (X.normer n x) * X.toPV.size w (n • x)) =
      X.weight w (n • x) * X.toPV.size w (n • x) := by rw [← h1]; ring
  have eq2 : X.weight w' y ^ (n ^ 2) * (w'.v (X.normer n y) * X.toPV.size w' (n • y)) =
      X.weight w' (n • y) * X.toPV.size w' (n • y) := by rw [← h2]; ring
  rw [h n] at eq1
  have hpos2 : 0 < w'.v (X.normer n y) * X.toPV.size w' (n • y) := by rwa [← h n]
  rw [div_le_iff₀ (pow_pos (av_weight_pos X w' y) _)]
  have hratio : X.weight w x ^ (n ^ 2) ≤
      (X.slack.toFun w * X.slack.toFun w') * X.weight w' y ^ (n ^ 2) := by
    apply le_of_mul_le_mul_right _ hpos2
    rw [eq1]
    have hl' : 1 ≤ X.slack.toFun w' * (X.weight w' (n • y) * X.toPV.size w' (n • y)) := by
      have := mul_le_mul_of_nonneg_left hl hsp.le
      rwa [mul_inv_cancel₀ hsp.ne'] at this
    calc X.weight w (n • x) * X.toPV.size w (n • x)
        ≤ X.slack.toFun w := hu
      _ = X.slack.toFun w * 1 := (mul_one _).symm
      _ ≤ X.slack.toFun w * (X.slack.toFun w' * (X.weight w' (n • y) * X.toPV.size w' (n • y))) :=
          mul_le_mul_of_nonneg_left hl' (slack_nonneg X.slack w)
      _ = (X.slack.toFun w * X.slack.toFun w') * X.weight w' y ^ (n ^ 2) *
            (w'.v (X.normer n y) * X.toPV.size w' (n • y)) := by rw [← eq2]; ring
  exact hratio

lemma av_weight_eq_of {w w' : World} {x y : X.pts}
    (h : ∀ n : ℕ, letI : AddCommGroup X.pts := X.add
      w.v (X.normer n x) * X.toPV.size w (n • x) =
      w'.v (X.normer n y) * X.toPV.size w' (n • y)) :
    X.weight w x = X.weight w' y :=
  le_antisymm (av_weight_le_of X h) (av_weight_le_of X fun n => (h n).symm)

lemma av_stable_weight_act {g : AutC} (hg : X.Stable g) (w : World) (x : X.pts) :
    X.weight w (X.toPV.act g x) = X.weight (wact w g) x := by
  letI : AddCommGroup X.pts := X.add
  exact av_weight_eq_of X fun n => by
    unfold AV.normer
    rw [(av_laws_valid X).normer_act g hg, ← av_stable_act_nsmul X hg,
      pv_stable_size_act X.toPV hg.toStable, v_wact]

lemma av_defined_weight_eq {K : Amb} (hX : X.Defined K) {x : X.pts} (hx : X.toPV.Rat K x)
    {w w' : World} (h : ∀ z ∈ K, w.v z = w'.v z) : X.weight w x = X.weight w' x := by
  letI : AddCommGroup X.pts := X.add
  exact av_weight_eq_of X fun n => by
    have hmem : X.normer n x ∈ K := by
      rw [mem_iff_fixed]
      intro g hg
      have heq := (av_laws_valid X).normer_act g (hX hg) n x
      rw [(av_defined_rat_iff X hX).mp hx g hg] at heq
      exact heq.symm
    rw [h _ hmem, pv_rat_size_eq X.toPV w (av_defined_rat_nsmul X hX n hx) h]

lemma av_cofinite_weight {x : X.pts} (hx : X.toPV.Rat alg x) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, X.weight (.fin e) x = 1 := by
  filter_upwards [X.slack.cofinite', pv_cofinite_size X.toPV hx] with p hs h e
  rw [av_weight_eq X (hs e), h, inv_one]

lemma av_wFinite_log_weight {x : X.pts} (hx : X.toPV.Rat alg x) :
    WFinite (fun w => log (X.weight w x)) := by
  obtain ⟨K, _, hK⟩ := (inferInstance : X.Algebraic).exists_defined
  obtain ⟨L, _, hL⟩ := pv_rat_exists_numberField X.toPV hx
  refine ⟨⟨K ⊔ L, inferInstance, fun _ _ he => congrArg _ (av_defined_weight_eq X
    (fun _ hg => hK (Fixes.mono hg le_sup_left)) (fun i => (le_sup_right : L ≤ K ⊔ L) (hL i))
    (fun _ hz => over_v hz he))⟩, ?_⟩
  filter_upwards [av_cofinite_weight X hx] with p hp e
  rw [hp, log_one]

lemma av_log_weight_para (w : World) (x y : X.pts) :
    letI : AddCommGroup X.pts := X.add
    log (w.v (X.para x y)) + 2 * (log (X.weight w x) + log (X.weight w y)) =
      log (X.weight w (x + y)) + log (X.weight w (x - y)) := by
  letI : AddCommGroup X.pts := X.add
  have hv : 0 < w.v (X.para x y) := w.v.pos ((av_laws_valid X).para_ne_zero x y)
  have hx := av_weight_pos X w x
  have hy := av_weight_pos X w y
  have ha := av_weight_pos X w (x + y)
  have hs := av_weight_pos X w (x - y)
  symm
  rw [← log_mul ha.ne' hs.ne', ← av_weight_para X w x y,
    log_mul (mul_pos hv (pow_pos hx 2)).ne' (pow_pos hy 2).ne',
    log_mul hv.ne' (pow_pos hx 2).ne', log_pow, log_pow]
  push_cast; ring

lemma av_para_mem_alg {x y : X.pts} (hx : X.toPV.Rat alg x) (hy : X.toPV.Rat alg y) :
    X.para x y ∈ alg := by
  rw [mem_iff_fixed]
  intro g hg
  have hX := av_defined_alg X
  have heq := (av_laws_valid X).para_act g (hX hg) x y
  rw [(av_defined_rat_iff X hX).mp hx g hg, (av_defined_rat_iff X hX).mp hy g hg] at heq
  exact heq.symm

lemma av_height_parallelogram {x y : X.pts} (hx : X.toPV.Rat alg x) (hy : X.toPV.Rat alg y) :
    letI : AddCommGroup X.pts := X.add
    X.height (x + y) + X.height (x - y) = 2 * (X.height x + X.height y) := by
  letI : AddCommGroup X.pts := X.add
  unfold AV.height
  have h := asum_congr fun w => av_log_weight_para X w x y
  rw [asum_add, asum_add, asum_const_mul, asum_add,
    asum_log_v (av_para_mem_alg X hx hy)] at h
  linarith

lemma av_quadratic_height :
    letI : AddCommGroup X.pts := X.add
    Quadratic (fun x : avRatGroup X (av_defined_alg X) => X.height x.val) := by
  letI : AddCommGroup X.pts := X.add
  exact fun x y => av_height_parallelogram X x.property y.property

lemma av_height_nonneg {x : X.pts} (hx : X.toPV.Rat alg x) : 0 ≤ X.height x := by
  letI : AddCommGroup X.pts := X.add
  have hq : Quadratic (fun z : avRatGroup X (av_defined_alg X) => -X.height z.val) :=
    fun a b => by linarith [av_quadratic_height X a b]
  apply neg_nonpos.mp
  exact nonpos_of_quadratic hq (C := asum (fun w => log (X.slack.toFun w))) (fun z => by
    rw [AV.height, neg_neg]
    exact asum_mono (av_wFinite_log_weight X z.property) (slack_wFinite_log X.slack) fun w =>
      log_le_log (av_weight_pos X w z.val) (av_weight_le X w z.val)) ⟨x, hx⟩

lemma av_height_zero :
    letI : AddCommGroup X.pts := X.add
    X.height 0 = 0 := by
  letI : AddCommGroup X.pts := X.add
  exact (av_quadratic_height X).zero

lemma av_height_neg {x : X.pts} (hx : X.toPV.Rat alg x) :
    letI : AddCommGroup X.pts := X.add
    X.height (-x) = X.height x := by
  letI : AddCommGroup X.pts := X.add
  exact (av_quadratic_height X).neg ⟨x, hx⟩

lemma av_height_nsmul (n : ℕ) {x : X.pts} (hx : X.toPV.Rat alg x) :
    letI : AddCommGroup X.pts := X.add
    X.height (n • x) = n ^ 2 * X.height x := by
  letI : AddCommGroup X.pts := X.add
  exact (av_quadratic_height X).nsmul n ⟨x, hx⟩

lemma av_height_zsmul (n : ℤ) {x : X.pts} (hx : X.toPV.Rat alg x) :
    letI : AddCommGroup X.pts := X.add
    X.height (n • x) = n ^ 2 * X.height x := by
  letI : AddCommGroup X.pts := X.add
  exact (av_quadratic_height X).zsmul n ⟨x, hx⟩

lemma av_stable_height_act {g : AutC} (hg : X.Stable g) {x : X.pts} (hx : X.toPV.Rat alg x) :
    X.height (X.toPV.act g x) = X.height x := by
  unfold AV.height
  simp_rw [av_stable_weight_act X hg]
  rw [asum_wact (av_wFinite_log_weight X hx) g]

lemma av_height_eq_of_nsmul {n : ℕ} (hn : 0 < n) {x y : X.pts}
    (hx : X.toPV.Rat alg x) (hy : X.toPV.Rat alg y)
    (h : letI : AddCommGroup X.pts := X.add; n • x = n • y) :
    X.height x = X.height y := by
  letI : AddCommGroup X.pts := X.add
  apply mul_left_cancel₀ (show (n : ℝ) ^ 2 ≠ 0 by positivity)
  rw [← av_height_nsmul X n hx, ← av_height_nsmul X n hy, h]

lemma av_height_add_tors {x y : X.pts} (hx : X.toPV.Rat alg x) (hy : X.toPV.Rat alg y)
    (h : letI : AddCommGroup X.pts := X.add; IsOfFinAddOrder y) :
    letI : AddCommGroup X.pts := X.add
    X.height (x + y) = X.height x := by
  letI : AddCommGroup X.pts := X.add
  obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  exact av_height_eq_of_nsmul X hn (av_defined_rat_add X (av_defined_alg X) hx hy) hx
    (by rw [smul_add, he, add_zero])

lemma av_height_sub_le {x y : X.pts} (hx : X.toPV.Rat alg x) (hy : X.toPV.Rat alg y) :
    letI : AddCommGroup X.pts := X.add
    X.height (x - y) ≤ 2 * (X.height x + X.height y) := by
  letI : AddCommGroup X.pts := X.add
  linarith [av_height_parallelogram X hx hy,
    av_height_nonneg X (av_defined_rat_add X (av_defined_alg X) hx hy)]

lemma av_sqrt_height_add {x y : X.pts} (hx : X.toPV.Rat alg x) (hy : X.toPV.Rat alg y) :
    letI : AddCommGroup X.pts := X.add
    √(X.height (x + y)) ≤ √(X.height x) + √(X.height y) := by
  letI : AddCommGroup X.pts := X.add
  have h : X.height (x + y) - X.height x - X.height y ≤
      2 * √(X.height x) * √(X.height y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (av_height_nonneg X hx), sq_sqrt (av_height_nonneg X hy),
      show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact quadratic_cauchy (av_quadratic_height X)
      (fun z => av_height_nonneg X z.property) ⟨x, hx⟩ ⟨y, hy⟩
  rw [sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, sq_sqrt (av_height_nonneg X hx), sq_sqrt (av_height_nonneg X hy)]
  linarith

lemma av_sqrt_height_sum {ι : Type*} {f : ι → X.pts} {s : Finset ι}
    (h : ∀ i ∈ s, X.toPV.Rat alg (f i)) :
    letI : AddCommGroup X.pts := X.add
    √(X.height (∑ i ∈ s, f i)) ≤ ∑ i ∈ s, √(X.height (f i)) := by
  letI : AddCommGroup X.pts := X.add
  classical
  induction s using Finset.induction_on with
  | empty => simp [av_height_zero X]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    have hsum : X.toPV.Rat alg (∑ j ∈ s, f j) :=
      (avRatGroup X (av_defined_alg X)).sum_mem h.2
    exact (av_sqrt_height_add X h.1 hsum).trans (by gcongr; exact ih h.2)

lemma av_height_sum_le {ι : Type*} {f : ι → X.pts} {s : Finset ι}
    (h : ∀ i ∈ s, X.toPV.Rat alg (f i)) :
    letI : AddCommGroup X.pts := X.add
    X.height (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, X.height (f i) := by
  letI : AddCommGroup X.pts := X.add
  have hsum : X.toPV.Rat alg (∑ j ∈ s, f j) :=
    (avRatGroup X (av_defined_alg X)).sum_mem h
  rw [← sq_sqrt (av_height_nonneg X hsum)]
  refine (pow_le_pow_left₀ (sqrt_nonneg _) (av_sqrt_height_sum X h) 2).trans ?_
  have eq : ∑ i ∈ s, √(X.height (f i)) ^ 2 = ∑ i ∈ s, X.height (f i) :=
    Finset.sum_congr rfl fun i hi => sq_sqrt (av_height_nonneg X (h i hi))
  simpa [eq] using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
    (fun i => √(X.height (f i)))

end WithMetric
end AVHelpers

end Conjectures.Bsd.ShaAvBridgeV1.Metric
