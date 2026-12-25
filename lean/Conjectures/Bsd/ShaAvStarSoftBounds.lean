import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarSoftApi

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarSoftBounds : ((∀ {I : Type} [Fintype I] {w : ℝ} (hw : 0 ≤ w) {c d : I → WithBot ℝ}, (∀ i, c i ≤ d i) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.soft w c ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.soft w d) ∧ (∀ {I : Type} [Fintype I] {w : ℝ} (hw : 0 ≤ w) (c : I → WithBot ℝ) (i : I), c i ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.soft w c) ∧ (∀ {I : Type} [Fintype I] {w : ℝ} (hw : 0 ≤ w) (c : I → WithBot ℝ), Finset.univ.sup c ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.soft w c) ∧ (∀ {I : Type} [Fintype I] [Nonempty I] (w : ℝ) (v : WithBot ℝ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.soft w (fun _ : I => v) = v + ((w * Real.log (Fintype.card I : ℝ)) : WithBot ℝ)) ∧ (∀ {I : Type} [Fintype I] [Nonempty I] {w : ℝ} (hw : 0 ≤ w) (c : I → WithBot ℝ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.soft w c ≤ Finset.univ.sup c + ((w * Real.log (Fintype.card I : ℝ)) : WithBot ℝ))) := by
  have hscale_mono : ∀ {a : ℝ}, 0 ≤ a → ∀ {x y : WithBot ℝ}, x ≤ y →
      scaleBot a x ≤ scaleBot a y := by
    intro a ha x y h
    by_cases hx : x = ⊥
    · subst hx
      simp [scaleBot]
    · obtain ⟨x, rfl⟩ := WithBot.ne_bot_iff_exists.mp hx
      by_cases hy : y = ⊥
      · subst hy
        simp at h
      · obtain ⟨y, rfl⟩ := WithBot.ne_bot_iff_exists.mp hy
        simp only [scaleBot, WithBot.map_coe, WithBot.coe_le_coe] at h ⊢
        exact mul_le_mul_of_nonneg_left h ha
  have hexp_nonneg : ∀ x : WithBot ℝ, 0 ≤ expBot x := by
    intro x
    by_cases hx : x = ⊥
    · subst hx
      simp [expBot]
    · obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.mp hx
      simp only [expBot, WithBot.recBotCoe_coe]
      exact (Real.exp_pos a).le
  have hexp_mono : ∀ {x y : WithBot ℝ}, x ≤ y → expBot x ≤ expBot y := by
    intro x y h
    by_cases hx : x = ⊥
    · subst hx
      simp only [expBot, WithBot.recBotCoe_bot]
      exact hexp_nonneg y
    · obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.mp hx
      by_cases hy : y = ⊥
      · subst hy
        simp at h
      · obtain ⟨b, rfl⟩ := WithBot.ne_bot_iff_exists.mp hy
        simp only [expBot, WithBot.recBotCoe_coe]
        exact Real.exp_le_exp.mpr (WithBot.coe_le_coe.mp h)
  have hlog_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → logBot x ≤ logBot y := by
    intro x y hx hxy
    by_cases hx0 : x = 0
    · subst hx0
      simp [logBot]
    · have hy0 : y ≠ 0 := by
        intro hy
        rw [hy] at hxy
        exact hx0 (le_antisymm (by linarith) hx)
      unfold logBot
      rw [if_neg hx0, if_neg hy0, WithBot.coe_le_coe]
      exact Real.log_le_log (lt_of_le_of_ne hx (Ne.symm hx0)) hxy
  have hmono : ∀ {I : Type} [Fintype I] {w : ℝ}, 0 ≤ w →
      ∀ {c d : I → WithBot ℝ}, (∀ i, c i ≤ d i) → soft w c ≤ soft w d := by
    intro I _ w hw c d h
    by_cases hw0 : w = 0
    · subst hw0
      unfold soft
      rw [if_pos rfl, if_pos rfl]
      exact Finset.sup_le fun i _ =>
        (h i).trans (Finset.le_sup (Finset.mem_univ i))
    · unfold soft
      rw [if_neg hw0, if_neg hw0]
      apply hscale_mono hw
      apply hlog_mono (Finset.sum_nonneg fun i _ => hexp_nonneg _)
      exact Finset.sum_le_sum fun i _ =>
        hexp_mono (hscale_mono (inv_nonneg.mpr hw) (h i))
  have hle_soft : ∀ {I : Type} [Fintype I] {w : ℝ}, 0 ≤ w →
      ∀ (c : I → WithBot ℝ) (i : I), c i ≤ soft w c := by
    intro I _ w hw c i
    by_cases hw0 : w = 0
    · subst hw0
      unfold soft
      rw [if_pos rfl]
      exact Finset.le_sup (Finset.mem_univ i)
    · by_cases hc : c i = ⊥
      · rw [hc]
        exact bot_le
      · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hc
        have hterm : Real.exp (w⁻¹ * a) ≤
            ∑ j, expBot (scaleBot w⁻¹ (c j)) := by
          have heq : Real.exp (w⁻¹ * a) = expBot (scaleBot w⁻¹ (c i)) := by
            rw [← ha]
            rfl
          rw [heq]
          exact Finset.single_le_sum (fun j _ => hexp_nonneg _)
            (Finset.mem_univ i)
        have hsumpos : 0 < ∑ j, expBot (scaleBot w⁻¹ (c j)) :=
          lt_of_lt_of_le (Real.exp_pos _) hterm
        have hlog : ((w⁻¹ * a : ℝ) : WithBot ℝ) ≤
            logBot (∑ j, expBot (scaleBot w⁻¹ (c j))) := by
          unfold logBot
          rw [if_neg hsumpos.ne', WithBot.coe_le_coe]
          calc w⁻¹ * a = Real.log (Real.exp (w⁻¹ * a)) :=
                (Real.log_exp _).symm
            _ ≤ Real.log (∑ j, expBot (scaleBot w⁻¹ (c j))) :=
                Real.log_le_log (Real.exp_pos _) hterm
        calc c i = scaleBot w ((w⁻¹ * a : ℝ) : WithBot ℝ) := by
              rw [← ha]
              simp only [scaleBot, WithBot.map_coe, WithBot.coe_eq_coe]
              rw [← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
          _ ≤ scaleBot w (logBot (∑ j, expBot (scaleBot w⁻¹ (c j)))) :=
              hscale_mono hw hlog
          _ = soft w c := by
              unfold soft
              rw [if_neg hw0]
  have hsup_le : ∀ {I : Type} [Fintype I] {w : ℝ}, 0 ≤ w →
      ∀ (c : I → WithBot ℝ), Finset.univ.sup c ≤ soft w c := by
    intro I _ w hw c
    exact Finset.sup_le fun i _ => hle_soft hw c i
  have hconst : ∀ {I : Type} [Fintype I] [Nonempty I] (w : ℝ)
      (v : WithBot ℝ), soft w (fun _ : I => v) =
        v + ((w * Real.log (Fintype.card I : ℝ)) : WithBot ℝ) := by
    intro I _ _ w v
    by_cases hv : v = ⊥
    · subst hv
      have hbot : ∀ {J : Type} [Fintype J] [Nonempty J] (w : ℝ),
          soft w (fun _ : J => (⊥ : WithBot ℝ)) = ⊥ :=
        Conjectures.Bsd.ShaAvStarSoftApi.2.2.2.1
      rw [hbot w]
      simp
    · obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.mp hv
      have hcoe : ∀ {J : Type} [Fintype J] [Nonempty J] (w a : ℝ),
          soft w (fun _ : J => (a : WithBot ℝ)) =
            ((a + w * Real.log (Fintype.card J : ℝ)) : WithBot ℝ) :=
        Conjectures.Bsd.ShaAvStarSoftApi.2.2.1
      rw [hcoe w a]
  have hsoft_le : ∀ {I : Type} [Fintype I] [Nonempty I] {w : ℝ}, 0 ≤ w →
      ∀ (c : I → WithBot ℝ), soft w c ≤
        Finset.univ.sup c +
          ((w * Real.log (Fintype.card I : ℝ)) : WithBot ℝ) := by
    intro I _ _ w hw c
    calc soft w c ≤ soft w (fun _ : I => Finset.univ.sup c) :=
          hmono hw fun i => Finset.le_sup (Finset.mem_univ i)
      _ = Finset.univ.sup c +
            ((w * Real.log (Fintype.card I : ℝ)) : WithBot ℝ) :=
          hconst w _
  exact ⟨hmono, hle_soft, hsup_le, hconst, hsoft_le⟩
