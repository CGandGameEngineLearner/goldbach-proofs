import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests

noncomputable section
open Filter Finset MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc

namespace HotDelete32

private lemma clipProd (a b x y : ℝ) : |clip a x * clip b y| ≤ |a| * |b| := by
  have one (c z : ℝ) : |clip c z| ≤ |c| := by
    have h := abs_abs_sub_abs_le_abs_sub (c + z) (z - c)
    rw [abs_sub_comm z c, show c+z-(z-c) = 2*c by ring,abs_mul,
      abs_of_pos (show (0:ℝ) < 2 by norm_num)] at h
    rw [clip, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith
  rw [abs_mul]
  exact mul_le_mul (one a x) (one b y) (abs_nonneg _) (abs_nonneg _)

private lemma payoff (P : Palette) {X h : ℝ} (cap : P.cap ≤ 4 * X^4)
    (hh : |h| ≤ 1) (b : Two) (u v : ℝ) : 0 ≤ P.payoff X h b u v := by
  have hf : 0 ≤ P.ff b := by
    rw [Palette.ff, Palette.f, Palette.f, div_mul_div_comm]
    exact div_nonneg (mul_pos (exp_pos _) (exp_pos _)).le (mul_self_nonneg _)
  have hc (s : Style) : 0 < P.C s := mul_pos (exp_pos _) (P.mem _).1
  have bound (s : Style) : 2 * |P.C s| ≤ P.b X s := by
    rw [abs_of_pos (hc s), Palette.C, Palette.b, mul_left_comm, mul_comm (bank X)]
    refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ P.z s.1 from (exp_pos _).le)
    unfold bank
    linarith [(P.mem s.2).2, show 0 ≤ X^4 by positivity]
  have base := mul_le_mul (bound b.1) (bound b.2)
    (by positivity : 0 ≤ 2 * |P.C b.2|) ((show 0 ≤ 2 * |P.C b.1| by positivity).trans (bound b.1))
  have main : |h * (clip (P.C b.1) u * clip (P.C b.2) v)| ≤
      1 * (|P.C b.1| * |P.C b.2|) := by
    rw [abs_mul]
    exact mul_le_mul hh (clipProd ..) (abs_nonneg _) zero_le_one
  have hj : 0 < jitter X := by unfold jitter; positivity
  have hjw : 0 ≤ jitWeight X := by unfold jitWeight; positivity
  have err : |jitWeight X * (clip (P.C b.1 / jitter X) u *
      clip (P.C b.2 / jitter X) v)| ≤ |P.C b.1| * |P.C b.2| / 3 := by
    rw [abs_mul,abs_of_nonneg hjw]
    refine (mul_le_mul_of_nonneg_left (clipProd ..) hjw).trans ?_
    rw [abs_div, abs_div, abs_of_pos hj, jitWeight]
    exact le_of_eq (by field_simp)
  rw [Palette.payoff]
  apply mul_nonneg hf
  linarith only [base, (abs_le.mp main).1, (abs_le.mp err).1,
    mul_nonneg (abs_nonneg (P.C b.1)) (abs_nonneg (P.C b.2))]

variable {S T : Set Nat.Primes} {θ : Nat.Primes → ℝ} {X U D c : ℝ}

def restrict (sub : S ⊆ T) (R : Tracks T θ) : Tracks S θ :=
  ⟨fun p h => R.rail p (sub h)⟩

private lemma patch_iff (S : Set Nat.Primes) {d : ℝ} {q : PPIdx} :
    q ∈ patch S d ↔ q.1 ∈ S ∧ |d - shift q| ≤ 1 :=
  Set.Finite.mem_toFinset _

private lemma cell_le (sub : S ⊆ T) (R : Tracks T θ) (P : Palette) (χ : Color)
    (cap : P.cap ≤ 4 * X^4) (x y i t : ℝ) (hi : |i| ≤ 1) (a : Two) :
    P.cellScore X (restrict sub R) χ x y i t a ≤ P.cellScore X R χ x y i t a := by
  classical
  rw [Palette.cellScore, Palette.cellScore]
  refine sub_le_sub ?_ le_rfl
  have incl : patch S (y-x) ⊆ patch T (y-x) := by
    intro q hq
    obtain ⟨p,h⟩ := (patch_iff S).mp hq
    exact (patch_iff T).mpr ⟨sub p,h⟩
  calc
    _ = ∑ q ∈ patch S (y-x), weight q * P.reward X R χ q x y i t a := by
      refine Finset.sum_congr rfl ?_
      intro q hq
      have h := ((patch_iff S).mp hq).1
      have strip : (restrict sub R).strip q.1 (stripe x y q t) = R.strip q.1 (stripe x y q t) := by
        simp only [Tracks.strip, dite_eq_left h, dite_eq_left (sub h), restrict]
      rw [Palette.reward, Palette.reward, strip]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg incl
      intro q _ _
      apply mul_nonneg (weight_pos q).le
      have h : |i * hue χ q| ≤ 1 := by
        rw [abs_mul,hue,abs_pow]
        split <;> simpa using hi
      exact integral_nonneg (fun _ => payoff P cap h _ _ _)

private lemma sorted_le (sub : S ⊆ T) (R : Tracks T θ) (P : Palette) (χ : Color)
    (cap : P.cap ≤ 4 * X^4) (g x y i t : ℝ) (hi : |i| ≤ 1) (a : Two) :
    P.sortedScore X (restrict sub R) χ 1 g x y i t a ≤ P.sortedScore X R χ 1 g x y i t a := by
  have echo (u v : ℝ) (b : Two) :
      P.echoScore X (restrict sub R) χ 1 g u v i t b ≤ P.echoScore X R χ 1 g u v i t b := by
    simp only [Palette.echoScore, one_mul]
    exact add_le_add (cell_le sub R P χ cap _ _ _ _ hi _)
      (mul_le_mul_of_nonneg_left (add_le_add (cell_le sub R P χ cap _ _ _ _ hi _)
        (cell_le sub R P χ cap _ _ _ _ hi _)) (exp_pos _).le)
  unfold Palette.sortedScore
  split <;> exact echo _ _ _

theorem delete (sub : S ⊆ T) {P : Palette} {χ : Color} {spin : Bool}
    (cap : P.cap ≤ 4 * X^4) (h : CellBound T θ χ spin P X U D c 1) :
    CellBound S θ χ spin P X U D c 1 := by
  obtain ⟨L,δ,hδ,H⟩ := h
  refine ⟨L,δ,hδ,?_⟩
  intro p hp hl k hk hcos
  obtain ⟨R,hR⟩ := H p (sub hp) hl k hk hcos
  refine ⟨restrict sub R,?_⟩
  intro n s x m σ hx hs hm t a
  refine le_trans ?_ (hR n s x m σ hx hs hm t a)
  unfold off
  apply Finset.sum_le_sum
  intro q _
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos (hm q.1) (hm q.2)).le
  have mark_le : |mark spin (σ q.1) (σ q.2)| ≤ 1 := by
    unfold mark
    split <;> norm_num
  exact add_le_add (sorted_le sub R P χ cap _ _ _ _ _ mark_le _) le_rfl

def HotSpin : Prop :=
  ∀ e : Env, ∀ᶠ X : ℝ in atTop, ∀ P : Palette, P.cap ≤ 4 * X^4 →
    (∀ a : ℝ, 2 * X^4 ≤ P.c a) → P.n = 1 →
      CellBound (e.bad : Set Nat.Primes)ᶜ e.θ e.flip true P X (X^27) (X^10/2) 0 1

theorem hotSpin (hot : HotSpin) (e : Env) (S : Set Nat.Primes)
    (hg : ∀ p ∈ S, p ∉ e.bad) :
    ∀ᶠ X : ℝ in atTop, ∀ P : Palette, P.cap ≤ 4 * X^4 →
      (∀ a : ℝ, 2 * X^4 ≤ P.c a) → P.n = 1 →
        CellBound S e.θ e.flip true P X (X^27) (X^10/2) 0 1 := by
  filter_upwards [hot e] with X h P cap low n
  exact delete (fun {p} hp => hg p hp) cap (h P cap low n)

def HotDebit : Prop :=
  ∀ e : Env, e.Untwisted → ∀ c : ℝ, 0 < c → c < (e.r : ℝ) →
    ∀ᶠ X : ℝ in atTop, ∀ P : Palette, P.cap ≤ 4 * X^4 →
      (∀ a : ℝ, 2 * X^4 ≤ P.c a) → P.n = 1 →
        CellBound (e.bad : Set Nat.Primes)ᶜ e.θ e.flip false P X (X^27) (X^24/2) c 1

theorem hotDebit (hot : HotDebit) (e : Env) (S : Set Nat.Primes)
    (hu : e.Untwisted) (hg : ∀ p ∈ S, p ∉ e.bad) :
    ∀ c : ℝ, 0 < c → c < (e.r : ℝ) →
      ∀ᶠ X : ℝ in atTop, ∀ P : Palette, P.cap ≤ 4 * X^4 →
        (∀ a : ℝ, 2 * X^4 ≤ P.c a) → P.n = 1 →
          CellBound S e.θ e.flip false P X (X^27) (X^24/2) c 1 := by
  intro d hd hr
  filter_upwards [hot e hu d hd hr] with X h P cap low n
  exact delete (fun {p} hp => hg p hp) cap (h P cap low n)

end HotDelete32
end
