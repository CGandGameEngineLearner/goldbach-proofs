import Mathlib

theorem Conjectures.GeneralizedRamanujan.FixedShiftLimit : (by
  classical
  exact ∀ (d : ℕ) (a : Fin d → ℤ), let D := fun n : ℕ => Finset.Icc (fun _ : Fin d => -(n:ℤ)) (fun _ : Fin d => (n:ℤ)); Filter.Tendsto (fun n => let B := (D n).image (fun x => x-a); (((D n \ B) ∪ (B \ D n)).card : ℝ)/(D n).card) Filter.atTop (nhds 0)) := by
  classical
  intro d a
  dsimp only
  let D : ℕ → Finset (Fin d → ℤ) :=
    fun n => Finset.Icc (fun _ : Fin d => -(n : ℤ)) (fun _ : Fin d => (n : ℤ))
  let M : ℕ := Finset.univ.sup (fun i : Fin d => (a i).natAbs)
  have hM : ∀ i : Fin d, -(M : ℤ) ≤ a i ∧ a i ≤ (M : ℤ) := by
    intro i
    have hle : (a i).natAbs ≤ M := Finset.le_sup (f := fun j : Fin d => (a j).natAbs) (Finset.mem_univ i)
    omega
  have hD_card : ∀ n : ℕ, (D n).card = (2 * n + 1) ^ d := by
    intro n
    have hEq : D n = Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      ext x
      simp only [D, Finset.mem_Icc, Fintype.mem_piFinset, Pi.le_def, ← forall_and]
    rw [hEq, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
    omega
  let g : ℕ → ℝ := fun n =>
    2 * (1 - (1 - (2 * M : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) ^ d)
  have hdiv : Filter.Tendsto (fun n : ℕ => (2 * M : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have h1 : Filter.Tendsto (fun n : ℕ => (2 * n + 1 : ℕ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    exact tendsto_natCast_atTop_atTop.comp h1
  have hg : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => 1 - (2 * M : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hdiv
    rw [sub_zero] at h1
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (h1.pow d)).const_mul 2
    simpa [g] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · exact Filter.Eventually.of_forall fun n => by positivity
  · refine Filter.eventually_atTop.mpr ⟨M, fun n hn => ?_⟩
    set B := (D n).image (fun x => x - a) with hB_def
    have hB_card : B.card = (D n).card := by
      rw [hB_def, Finset.card_image_of_injective]
      intro x y hxy
      simpa using congr_arg (fun z => z + a) hxy
    have hsub : D (n - M) ⊆ D n ∩ B := by
      intro x hx
      simp only [D, Finset.mem_Icc, Pi.le_def] at hx
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · simp only [D, Finset.mem_Icc, Pi.le_def]
        exact ⟨fun i => by have := hx.1 i; omega, fun i => by have := hx.2 i; omega⟩
      · rw [hB_def, Finset.mem_image]
        refine ⟨x + a, ?_, by ext i; simp⟩
        simp only [D, Finset.mem_Icc, Pi.le_def]
        exact ⟨fun i => by have := hx.1 i; have := (hM i).1; simp [Pi.add_apply]; omega,
               fun i => by have := hx.2 i; have := (hM i).2; simp [Pi.add_apply]; omega⟩
    have hsym_card : ((D n \ B) ∪ (B \ D n)).card ≤ 2 * ((D n).card - (D (n - M)).card) := by
      have hdisj : Disjoint (D n \ B) (B \ D n) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
      rw [Finset.card_union_of_disjoint hdisj]
      have h1 := Finset.card_sdiff_add_card_inter (D n) B
      have h2 := Finset.card_sdiff_add_card_inter B (D n)
      rw [Finset.inter_comm B (D n)] at h2
      have h3 : (D (n - M)).card ≤ (D n ∩ B).card := Finset.card_le_card hsub
      omega
    have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
    have hDn_pos : (0 : ℝ) < ((D n).card : ℝ) := by
      rw [hD_card]
      positivity
    have hratio : ((2 * (n - M) + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) =
        1 - (2 * M : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
      have hnum : ((2 * (n - M) + 1 : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) - (2 * M : ℝ) := by
        have : (2 * (n - M) + 1) + 2 * M = 2 * n + 1 := by omega
        have hcast : ((2 * (n - M) + 1 : ℕ) : ℝ) + (2 * M : ℝ) = ((2 * n + 1 : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith
      rw [hnum, sub_div, div_self (ne_of_gt hpos)]
    have hcard_le : (((D n \ B) ∪ (B \ D n)).card : ℝ) ≤
        2 * (((D n).card : ℝ) - ((D (n - M)).card : ℝ)) := by
      have hle : (D (n - M)).card ≤ (D n).card := by
        rw [hD_card, hD_card]
        exact Nat.pow_le_pow_left (by omega) d
      have hcast : (((D n \ B) ∪ (B \ D n)).card : ℝ) ≤
          ((2 * ((D n).card - (D (n - M)).card) : ℕ) : ℝ) := by
        exact_mod_cast hsym_card
      simpa [Nat.cast_sub hle] using hcast
    calc (((D n \ B) ∪ (B \ D n)).card : ℝ) / ((D n).card : ℝ)
        ≤ (2 * (((D n).card : ℝ) - ((D (n - M)).card : ℝ))) / ((D n).card : ℝ) :=
          div_le_div_of_nonneg_right hcard_le (le_of_lt hDn_pos)
      _ = 2 * (1 - ((D (n - M)).card : ℝ) / ((D n).card : ℝ)) := by
          field_simp [ne_of_gt hDn_pos]
      _ = g n := by
          simp only [g, hD_card, Nat.cast_pow]
          rw [← div_pow, hratio]
