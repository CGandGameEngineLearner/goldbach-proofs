import Mathlib
import Conjectures.TriangleLogSaving.Nx04.Expand

namespace X3
open XFour Finset
noncomputable section

private def pivot (b : Fin 4) : ℕ := ![155,161,164,174] b

private lemma pivot_mem : ∀ b, pivot b ∈ I := by decide +kernel

set_option maxRecDepth 4096 in
private lemma diag_ok : ∀ a : Fin 4, adj (171+a.val) (pivot a) ≠ 0 ∧
    ∀ b : Fin 4, b ≠ a → adj (171+a.val) (pivot b) = 0 := by decide +kernel

private def liftD (d : Fin 171 → ℝ) (x : ℕ) : ℝ :=
  if hx : x < 171 then d ⟨x,hx⟩ else 0

private def extra (v : Fin 4 → ℝ) (i : ℕ) : ℝ :=
  ∑ a : Fin 4, if pivot a = i then v a else 0

private def completed : ((Fin 171 → ℝ) × (Fin 4 → ℝ)) →ₗ[ℝ] (Fin 175 → ℝ) where
  toFun p i := sc (liftD p.1) (r i.val) + extra p.2 i.val
  map_add' p q := by
    funext i
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    rw [add_add_add_comm (sc _ _) (extra _ _) (sc _ _) (extra _ _)]
    refine congrArg₂ ((· + ·) : ℝ → ℝ → ℝ) ?_ ?_
    · unfold sc
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      unfold liftD
      split_ifs <;> simp [add_comm]
    · unfold extra
      rw [← sum_add_distrib]
      exact sum_congr rfl fun a _ => by split <;> simp
  map_smul' c p := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_add]
    refine congrArg₂ ((· + ·) : ℝ → ℝ → ℝ) ?_ ?_
    · unfold sc
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      unfold liftD
      split_ifs <;> simp
    · unfold extra
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by split <;> simp

private lemma extra_sum (a : Fin 4) (v : Fin 4 → ℝ) :
    ∑ i ∈ I, (adj (171+a.val) i : ℝ) * extra v i =
      (adj (171+a.val) (pivot a) : ℝ) * v a := by
  simp only [extra, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq, pivot_mem, ite_true]
  rw [sum_eq_single a]
  · intro b _ hba
    rw [(diag_ok a).2 b hba, Int.cast_zero, zero_mul]
  · simp

private lemma tail_zero (s : ℕ → ℝ)
    (hs : ∀ j ∈ Finset.Ico 171 175, ∑ i ∈ I, (adj j i : ℝ) * s i = 0)
    (p : (Fin 171 → ℝ) × (Fin 4 → ℝ))
    (he : ∀ i ∈ I, sc (liftD p.1) (r i) + extra p.2 i = s i) : p.2 = 0 := by
  funext a
  have ha : 171 + a.val ∈ Finset.Ico 171 175 := mem_Ico.mpr (by omega)
  have hI : 171 + a.val ∈ I := mem_range.mpr (by omega)
  have hD : 171 + a.val ∉ D := by rw [D, mem_range]; omega
  have hz := hs _ ha
  have eq := sum_congr (s₁ := I) rfl fun i hi =>
    congrArg (fun t : ℝ => (adj (171+a.val) i : ℝ) * t) (he i hi)
  rw [← eq] at hz
  simp only [mul_add, sum_add_distrib] at hz
  rw [expand_sum adj ptsOK mat _ _ hI, ite_eq_right hD, zero_add, extra_sum] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast (diag_ok a).1)

private lemma completed_inj : Function.Injective completed := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have he (i : ℕ) (hi : i ∈ I) : sc (liftD p.1) (r i) + extra p.2 i = 0 :=
    congrFun hp ⟨i,mem_range.mp hi⟩
  have hv := tail_zero (fun _ => 0) (by simp) p he
  have hh : ∀ i ∈ I, sc (liftD p.1) (r i) = 0 := by
    intro i hi
    simpa [hv, extra] using he i hi
  refine Prod.ext ?_ hv
  funext x
  have hx := XFour.inject _ hh x.val (mem_range.mpr x.isLt)
  simpa [liftD, x.isLt] using hx

theorem onto (s : ℕ → ℝ)
    (hs : ∀ j ∈ Finset.Ico 171 175, ∑ i ∈ I, (adj j i : ℝ) * s i = 0) :
    ∃ d : ℕ → ℝ, ∀ i ∈ I, sc d (r i) = s i := by
  have hd : Module.finrank ℝ ((Fin 171 → ℝ) × (Fin 4 → ℝ)) =
      Module.finrank ℝ (Fin 175 → ℝ) := by
    simp [Module.finrank_prod]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp completed_inj
  obtain ⟨p, hp⟩ := hsurj (fun i => s i.val)
  have he (i : ℕ) (hi : i ∈ I) : sc (liftD p.1) (r i) + extra p.2 i = s i :=
    congrFun hp ⟨i,mem_range.mp hi⟩
  have hv := tail_zero s hs p he
  refine ⟨liftD p.1, fun i hi => ?_⟩
  simpa [hv, extra] using he i hi

end
end X3
