import Mathlib.Tactic
import Mathlib.Probability.Distributions.Gaussian.Real
import Conjectures.Goldbach.BsdClosureExportArithTests

theorem Conjectures.Bsd.ClosureHwOffLocalized : (∀ (n : ℕ) (s : Finset (Fin n)) (x m : Fin n → ℝ) (C : Finset ℝ) (D : ℝ) (F : Fin n → Fin n → ℝ), Conjectures.Bsd.SeedTests.Window.Spaced s x → 0 ≤ D → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → |F i j| ≤ D ∧ (F i j ≠ 0 → ∃ c ∈ C, |(x j - x i) - c| ≤ 1)) → |Conjectures.Bsd.SeedTests.Window.off s m F| ≤ (C.card : ℝ) * D * ∑ i ∈ s, m i ^ 2) := by
  intro n s x m C D F hsp hD hF
  have hS0 : 0 ≤ ∑ i ∈ s, m i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (m i))
  let T : ℝ → Finset (Fin n × Fin n) := fun c => s.offDiag.filter (fun p => |x p.2 - x p.1 - c| ≤ 1)
  have hTmem : ∀ c p, p ∈ T c ↔ p ∈ s.offDiag ∧ |x p.2 - x p.1 - c| ≤ 1 := by
    intro c p
    simp [T]
  have hpair_mem : ∀ (c : ℝ) (p : Fin n × Fin n), p ∈ T c →
      p.1 ∈ s ∧ p.2 ∈ s ∧ |x p.2 - x p.1 - c| ≤ 1 := by
    intro c p hp
    have h := (hTmem c p).mp hp
    have h' := Finset.mem_offDiag.mp h.1
    exact ⟨h'.1, h'.2.1, h.2⟩
  have hmatch_fst : ∀ c, Set.InjOn (Prod.fst : Fin n × Fin n → Fin n) ↑(T c) := by
    intro c p1 hp1 p2 hp2 heq
    obtain ⟨h1s, h2s, b1⟩ := hpair_mem c p1 hp1
    obtain ⟨g1s, g2s, b2⟩ := hpair_mem c p2 hp2
    by_contra hne
    have hp12 : p1.2 ≠ p2.2 := by
      intro hh
      apply hne
      exact Prod.ext heq hh
    have hlt := hsp p1.2 h2s p2.2 g2s hp12
    have heq' : (p1.1 : Fin n) = (p2.1 : Fin n) := heq
    rw [heq'] at b1
    have hle2 : |x p1.2 - x p2.2| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [abs_le.mp b1, abs_le.mp b2]
    linarith
  have hmatch_snd : ∀ c, Set.InjOn (Prod.snd : Fin n × Fin n → Fin n) ↑(T c) := by
    intro c p1 hp1 p2 hp2 heq
    obtain ⟨h1s, h2s, b1⟩ := hpair_mem c p1 hp1
    obtain ⟨g1s, g2s, b2⟩ := hpair_mem c p2 hp2
    by_contra hne
    have hp12 : p1.1 ≠ p2.1 := by
      intro hh
      apply hne
      exact Prod.ext hh heq
    have hlt := hsp p1.1 h1s p2.1 g1s hp12
    have heq' : p1.2 = p2.2 := heq
    rw [heq'] at b1
    have hle2 : |x p1.1 - x p2.1| ≤ 2 := by
      rw [abs_sub_comm, abs_le]
      constructor <;> linarith [abs_le.mp b1, abs_le.mp b2]
    linarith
  have hsumT : ∀ c, (∑ p ∈ T c, |m p.1| * |m p.2|) ≤ ∑ i ∈ s, m i ^ 2 := by
    intro c
    have hpt : ∀ p ∈ T c, 2 * (|m p.1| * |m p.2|) ≤ m p.1 ^ 2 + m p.2 ^ 2 := by
      intro p _
      nlinarith [sq_nonneg (|m p.1| - |m p.2|), sq_abs (m p.1), sq_abs (m p.2)]
    have h1 := Finset.sum_le_sum hpt
    have hfst : (∑ p ∈ T c, m p.1 ^ 2) ≤ ∑ i ∈ s, m i ^ 2 := by
      have him : (∑ i ∈ (T c).image (Prod.fst : Fin n × Fin n → Fin n), m i ^ 2) = ∑ p ∈ T c, m p.1 ^ 2 :=
        Finset.sum_image (hmatch_fst c)
      rw [← him]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
          exact (hpair_mem c p hp).1)
        (fun i _ _ => sq_nonneg (m i))
    have hsnd : (∑ p ∈ T c, m p.2 ^ 2) ≤ ∑ i ∈ s, m i ^ 2 := by
      have him : (∑ i ∈ (T c).image (Prod.snd : Fin n × Fin n → Fin n), m i ^ 2) = ∑ p ∈ T c, m p.2 ^ 2 :=
        Finset.sum_image (hmatch_snd c)
      rw [← him]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
          exact (hpair_mem c p hp).2.1)
        (fun i _ _ => sq_nonneg (m i))
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h1
    linarith
  have hmain : |Conjectures.Bsd.SeedTests.Window.off s m F| ≤ ∑ p ∈ s.offDiag, ∑ c ∈ C, if p ∈ T c then |m p.1| * |m p.2| * D else 0 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro p hp
    have hp' := Finset.mem_offDiag.mp hp
    rw [abs_mul, abs_mul]
    by_cases hf : F p.1 p.2 = 0
    · rw [hf, abs_zero, mul_zero]
      exact Finset.sum_nonneg (fun c _ => by positivity)
    · obtain ⟨c0, hc0C, hc0d⟩ := (hF p.1 hp'.1 p.2 hp'.2.1 hp'.2.2).2 hf
      have hFT := hF p.1 hp'.1 p.2 hp'.2.1 hp'.2.2
      have hpc : p ∈ T c0 := by
        rw [hTmem]
        refine ⟨hp, ?_⟩
        have heq0 : x p.2 - x p.1 - c0 = (x p.2 - x p.1) - c0 := by ring
        rw [heq0]
        exact hc0d
      have hle : |m p.1| * |m p.2| * |F p.1 p.2| ≤ |m p.1| * |m p.2| * D := by
        apply mul_le_mul_of_nonneg_left hFT.1 (by positivity)
      have hmemsum := Finset.single_le_sum (s := C)
        (f := fun c => if p ∈ T c then |m p.1| * |m p.2| * D else 0)
        (fun c _ => by positivity) hc0C
      rw [if_pos hpc] at hmemsum
      exact hle.trans hmemsum
  rw [Finset.sum_comm] at hmain
  have hcol : ∀ c ∈ C, (∑ p ∈ s.offDiag, if p ∈ T c then |m p.1| * |m p.2| * D else 0) ≤ D * ∑ i ∈ s, m i ^ 2 := by
    intro c _
    rw [← Finset.sum_filter]
    have hfilter : s.offDiag.filter (fun p => p ∈ T c) = T c := by
      apply Finset.ext
      intro p
      rw [Finset.mem_filter, hTmem]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    rw [hfilter]
    have hmul : (∑ p ∈ T c, |m p.1| * |m p.2| * D) = (∑ p ∈ T c, |m p.1| * |m p.2|) * D := by
      rw [Finset.sum_mul]
    rw [hmul, mul_comm D]
    exact mul_le_mul_of_nonneg_right (hsumT c) hD
  have hfinal := Finset.sum_le_sum hcol
  refine hmain.trans (hfinal.trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  ring
