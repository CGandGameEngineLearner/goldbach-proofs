
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith

/-! The lower filtration on the positive half-line can be extended constantly
to the left. Only nonnegative times enter the upper numbering on [0,∞). -/


noncomputable section
namespace LFInfra.HerbrandWD

open MeasureTheory Set

variable {G : Type*} [Group G] [Finite G]

structure Lower (G : Type*) [Group G] [Finite G] where
  level : ℝ → Subgroup G
  anti : Antitone level
  terminal : ∃ t, level t = ⊥

namespace Lower

def ofNonneg (f : Ici (0 : ℝ) → Subgroup G) (hf : Antitone f)
    (ht : ∃ t, f t = ⊥) : Lower G where
  level t := f ⟨max t 0, le_max_right t 0⟩
  anti x y h := hf (show max x 0 ≤ max y 0 from max_le_max h le_rfl)
  terminal := by
    obtain ⟨t, ht⟩ := ht
    exact ⟨t, by simpa [max_eq_left (show 0 ≤ t.val from t.property)] using ht⟩

variable (F : Lower G)

def slope (A : Subgroup G) : ℝ := Nat.card A / (Nat.card (F.level 0) : ℝ)

theorem slope_pos (A : Subgroup G) : 0 < F.slope A :=
  div_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)

theorem slope_index {t : ℝ} (ht : 0 ≤ t) :
    F.slope (F.level t) = 1 / ((F.level t).relIndex (F.level 0) : ℝ) := by
  have h := (F.level t).relIndex_mul_card (F.level 0)
  rw [inf_eq_left.mpr (F.anti ht)] at h
  have he : (((F.level t).relIndex (F.level 0)) : ℝ) * (Nat.card (F.level t) : ℝ) =
      (Nat.card (F.level 0) : ℝ) := by exact_mod_cast h
  have hn : (Nat.card (F.level t) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold slope
  rw [← he, mul_comm, ← div_div, div_self hn]

def phi (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, F.slope (F.level t)

theorem slope_integrable (a b : ℝ) :
    IntervalIntegrable (fun t => F.slope (F.level t)) volume a b := by
  apply Antitone.intervalIntegrable
  intro x y h
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Subgroup.card_le_of_le (F.anti h))) (Nat.cast_nonneg _)

@[simp] theorem phi_zero : F.phi 0 = 0 := by simp [phi]

theorem continuous_phi : Continuous F.phi :=
  intervalIntegral.continuous_primitive F.slope_integrable 0

theorem phi_sub (a b : ℝ) :
    F.phi b - F.phi a = ∫ t in a..b, F.slope (F.level t) :=
  intervalIntegral.integral_interval_sub_left (F.slope_integrable 0 b) (F.slope_integrable 0 a)

theorem phi_lower {a b : ℝ} (h : a ≤ b) :
    (b - a) * F.slope ⊥ ≤ F.phi b - F.phi a := by
  rw [F.phi_sub, ← smul_eq_mul, ← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_on h intervalIntegrable_const (F.slope_integrable a b)
  exact fun t _ => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Subgroup.card_le_of_le (bot_le : ⊥ ≤ F.level t))) (Nat.cast_nonneg _)

theorem strictMono_phi : StrictMono F.phi :=
  fun _ _ h => sub_pos.mp ((mul_pos (sub_pos.mpr h) (F.slope_pos ⊥)).trans_le (F.phi_lower h.le))

theorem onto_phi : Function.Surjective F.phi := by
  intro y
  let R := |y| / F.slope ⊥
  have hR : 0 ≤ R := div_nonneg (abs_nonneg y) (F.slope_pos ⊥).le
  have e : R * F.slope ⊥ = |y| := div_mul_cancel₀ _ (F.slope_pos ⊥).ne'
  have hl := F.phi_lower (neg_nonpos.mpr hR)
  have hr := F.phi_lower hR
  rw [F.phi_zero, zero_sub, neg_neg, e] at hl
  rw [F.phi_zero, sub_zero, e] at hr
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc ((neg_nonpos.mpr hR).trans hR)
    F.continuous_phi.continuousOn (show y ∈ Icc (F.phi (-R)) (F.phi R) from
      ⟨by linarith [neg_le_abs y], by linarith [le_abs_self y]⟩)
  exact ⟨x, hx⟩

def numbering : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective F.phi F.strictMono_phi F.onto_phi

def psi : ℝ → ℝ := F.numbering.symm

@[simp] theorem phi_psi (v : ℝ) : F.phi (F.psi v) = v := F.numbering.apply_symm_apply v
@[simp] theorem psi_phi (u : ℝ) : F.psi (F.phi u) = u := F.numbering.symm_apply_apply u

@[simp] theorem psi_zero : F.psi 0 = 0 := by simpa using F.psi_phi 0

theorem strictMono_psi : StrictMono F.psi := F.numbering.symm.strictMono
theorem continuous_psi : Continuous F.psi := F.numbering.symm.continuous

theorem phi_nonneg_iff (u : ℝ) : 0 ≤ F.phi u ↔ 0 ≤ u := by
  simpa using (F.strictMono_phi.le_iff_le (a := 0) (b := u))

theorem onto_nonneg : SurjOn F.phi (Ici 0) (Ici 0) := by
  intro v hv
  exact ⟨F.psi v, (F.phi_nonneg_iff _).mp (by rwa [F.phi_psi]), F.phi_psi v⟩

def upper (v : ℝ) : Subgroup G := F.level (F.psi v)

/-- The integral on a single open step is the rectangle rule.
No convention on the values at the two endpoints is needed. -/
theorem affine_on {a b : ℝ} (hab : a ≤ b) {A : Subgroup G}
    (h : ∀ t ∈ Ioo a b, F.level t = A) :
    F.phi b - F.phi a = (b - a) * F.slope A := by
  rw [F.phi_sub, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact intervalIntegral.integral_congr_Ioo_of_le hab fun t ht => congrArg F.slope (h t ht)

def breaks : Set ℝ := Set.range fun g : G => sSup {t | g ∈ F.level t}

theorem finite_breaks : F.breaks.Finite := Set.finite_range _

private theorem same_step {a b : ℝ} (h : Disjoint (Ioo a b) F.breaks)
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : F.level x ≤ F.level y := by
  intro g hg
  by_contra hgy
  let S := {t | g ∈ F.level t}
  have hub : y ∈ upperBounds S := by
    intro t ht
    exact le_of_not_gt (fun hyt => hgy (F.anti hyt.le ht))
  have hl := le_csSup (show BddAbove S from ⟨_, hub⟩) (show x ∈ S from hg)
  have hr := csSup_le (show S.Nonempty from ⟨_, hg⟩) hub
  exact Set.disjoint_left.mp h (show sSup S ∈ Ioo a b from
    ⟨hx.1.trans_le hl, hr.trans_lt hy.2⟩) ⟨g, rfl⟩

theorem step {a b : ℝ} (h : Disjoint (Ioo a b) F.breaks) :
    ∃ A, ∀ x ∈ Ioo a b, F.level x = A := by
  by_cases hab : a < b
  · obtain ⟨y, hy⟩ := exists_between hab
    exact ⟨F.level y, fun _ hx => le_antisymm (F.same_step h hx hy) (F.same_step h hy hx)⟩
  · exact ⟨⊥, fun _ hx => (hab (hx.1.trans hx.2)).elim⟩

theorem piecewise_linear : ∃ s : Set ℝ, s.Finite ∧ ∀ a b : ℝ, a ≤ b →
    Disjoint (Ioo a b) s → ∃ A, F.phi b - F.phi a = (b - a) * F.slope A ∧
      ∀ t ∈ Ioo a b, F.level t = A := by
  refine ⟨_, F.finite_breaks, fun _ _ hab h => ?_⟩
  obtain ⟨A, hA⟩ := F.step h
  exact ⟨A, F.affine_on hab hA, hA⟩

theorem phi_index {u : ℝ} (hu : 0 ≤ u) : F.phi u =
    ∫ t in (0 : ℝ)..u, 1 / ((F.level t).relIndex (F.level 0) : ℝ) :=
  intervalIntegral.integral_congr_Ioo_of_le hu fun _ ht => F.slope_index ht.1.le

/-- Evaluate on any real mesh containing all intervening breaks. -/
theorem phi_sum {n : ℕ} (x : ℕ → ℝ) (h0 : x 0 = 0)
    (hx : ∀ i < n, x i < x (i+1))
    (h : ∀ i < n, Disjoint (Ioo (x i) (x (i+1))) F.breaks) :
    F.phi (x n) = ∑ i ∈ Finset.range n,
      (x (i+1) - x i) * F.slope (F.level ((x i + x (i+1))/2)) := by
  calc
    _ = ∑ i ∈ Finset.range n, (F.phi (x (i+1)) - F.phi (x i)) := by
      rw [Finset.sum_range_sub (fun i => F.phi (x i)), h0, F.phi_zero, sub_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have lt := hx i (Finset.mem_range.mp hi)
      obtain ⟨A, hA⟩ := F.step (h i (Finset.mem_range.mp hi))
      rw [F.affine_on lt.le hA, hA _ ⟨by linarith, by linarith⟩]

theorem tail {a b : ℝ} (ha : F.level a = ⊥) (hab : a ≤ b) :
    F.phi b - F.phi a = (b - a) / Nat.card (F.level 0) := by
  have h (t : ℝ) (ht : t ∈ Ioo a b) : F.level t = ⊥ :=
    bot_unique ((F.anti ht.1.le).trans ha.le)
  rw [F.affine_on hab h, slope, Subgroup.card_bot, Nat.cast_one, mul_one_div]

theorem psi_piecewise : ∃ s : Set ℝ, s.Finite ∧ ∀ a b : ℝ, a ≤ b →
    Disjoint (Ioo a b) s → ∃ A, F.psi b - F.psi a = (b - a) / F.slope A ∧
      ∀ t ∈ Ioo a b, F.upper t = A := by
  refine ⟨_, F.finite_breaks.image F.phi, fun a b hab h => ?_⟩
  have hd : Disjoint (Ioo (F.psi a) (F.psi b)) F.breaks := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    apply Set.disjoint_left.mp h _ (Set.mem_image_of_mem _ ht')
    exact ⟨by simpa using F.strictMono_phi ht.1, by simpa using F.strictMono_phi ht.2⟩
  obtain ⟨A, hA⟩ := F.step hd
  refine ⟨A, ?_, fun _ ht => hA _ ⟨F.strictMono_psi ht.1, F.strictMono_psi ht.2⟩⟩
  have e := F.affine_on (F.strictMono_psi.monotone hab) hA
  rw [F.phi_psi, F.phi_psi] at e
  exact (eq_div_iff (F.slope_pos A).ne').mpr e.symm

end Lower
end LFInfra.HerbrandWD
