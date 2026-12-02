import Mathlib

/-- Restores the registered lemma `L-hash-collision-lab-balanced-equality`. -/

theorem Conjectures.HashCollisionLab.BalancedEquality :
    ∀ (q : ℕ) (h : Fin (q^2) → Fin q), 2 ≤ q → let size := fun y : Fin q => (Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card; let pairs := ((Finset.univ : Finset (Fin (q^2) × Fin (q^2))).filter (fun z => z.1 ≠ z.2 ∧ h z.1 = h z.2)).card; (pairs = q^2*(q-1) ↔ ∀ y, size y = q) := by
  intro q h hq
  dsimp only
  set pairs : ℕ := ((Finset.univ : Finset (Fin (q^2) × Fin (q^2))).filter (fun z => z.1 ≠ z.2 ∧ h z.1 = h z.2)).card with hpairsdef
  have hmul : ∀ c : ℕ, c * (c - 1) = c * c - c := by
    intro c
    rw [mul_comm c (c - 1), Nat.sub_mul, one_mul]
  have hpairs : pairs
      = Finset.sum Finset.univ (fun y : Fin q => (Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card
          * ((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card - 1)) := by
    rw [hpairsdef]
    have hbij : ((Finset.univ : Finset (Fin (q^2) × Fin (q^2))).filter (fun z => z.1 ≠ z.2 ∧ h z.1 = h z.2)).card
        = (Finset.univ.sigma (fun y : Fin q =>
            (Finset.univ.filter (fun x : Fin (q^2) => h x = y)).offDiag)).card := by
      refine Finset.card_bij (fun z _ => (⟨h z.1, (z.1, z.2)⟩ : Sigma fun _ : Fin q => Fin (q^2) × Fin (q^2))) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        obtain ⟨hne, heq⟩ := hz
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_offDiag, Finset.mem_filter]
        exact ⟨heq.symm, hne⟩
      · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hEq
        simp only [Sigma.mk.injEq] at hEq
        obtain ⟨-, rfl, rfl⟩ := hEq
        rfl
      · rintro ⟨y, a, b⟩ hz
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_offDiag, Finset.mem_filter] at hz
        obtain ⟨ha, hb, hne⟩ := hz
        refine ⟨(a, b), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hne, by rw [ha, hb]⟩
        · simp only [ha]
    rw [hbij, Finset.card_sigma]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [Finset.offDiag_card, hmul]
  have hcast1 : ∀ a : ℕ, ((a * (a - 1) : ℕ) : ℝ) = (a:ℝ) * ((a:ℝ) - 1) := by
    intro a
    cases a with
    | zero => simp
    | succ b => push_cast [Nat.succ_sub_one]; ring
  have hsum0 := Finset.card_eq_sum_card_fiberwise (f := h)
    (s := (Finset.univ : Finset (Fin (q^2)))) (t := (Finset.univ : Finset (Fin q)))
    (fun x _ => Finset.mem_univ _)
  have hsum : (∑ y : Fin q, ((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ)) = (q:ℝ)^2 := by
    have hc := congrArg (fun n : ℕ => (n:ℝ)) hsum0
    push_cast at hc
    rw [Finset.card_univ, Fintype.card_fin, Nat.cast_pow] at hc
    simpa using hc.symm
  set T : ℝ := ∑ y : Fin q, (((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ))^2 with hT
  have hcs : ((q:ℝ)^2)^2 ≤ (q:ℝ) * T := by
    have hle := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin q)))
      (f := fun _ : Fin q => (1:ℝ))
      (g := fun y : Fin q => ((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hle
    rw [← hT] at hle
    rwa [hsum] at hle
  have hq0 : (0:ℝ) < (q:ℝ) := by
    have : 0 < q := by omega
    exact_mod_cast this
  have hq3 : (q:ℝ)^3 ≤ T := by
    have h2 : (q:ℝ) * ((q:ℝ)^3) ≤ (q:ℝ) * T := by nlinarith [hcs]
    exact (mul_le_mul_iff_of_pos_left hq0).mp h2
  have hq1 : 1 ≤ q := by omega
  have hmainsum : (Finset.sum Finset.univ (fun y : Fin q =>
      ((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ)
        * (((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ) - 1))) = T - (q:ℝ)^2 := by
    have hpt : ∀ y : Fin q, ((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ)
        * (((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ) - 1)
        = (((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ))^2
          - ((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ) := by
      intro y; ring
    rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_sub_distrib, hT, hsum]

  have hcast2 : ((q^2*(q-1) : ℕ) : ℝ) = (q:ℝ)^2 * ((q:ℝ) - 1) := by
    push_cast [Nat.cast_sub hq1]
    ring
  have hcast_sum : (((Finset.sum Finset.univ (fun y : Fin q =>
        (Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card
          * ((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card - 1)) : ℕ) : ℝ))
      = ∑ y : Fin q, (((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ)
          * (((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ) - 1)) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun y _ => hcast1 _)
  have hpr : (pairs:ℝ) = T - (q:ℝ)^2 := by
    rw [hpairs, hcast_sum, hmainsum]
  have hsumsq : (Finset.sum Finset.univ (fun y : Fin q =>
      (((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ) - (q:ℝ))^2))
      = T - (q:ℝ)^3 := by
    have hpt : ∀ y : Fin q, (((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ) - (q:ℝ))^2
        = ((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ)^2
          - 2*(q:ℝ)*((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ) + (q:ℝ)^2 := by
      intro y; ring
    rw [Finset.sum_congr rfl (fun y _ => hpt y)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hT, hsum]
    ring
  have hkey : (pairs:ℝ) - (q:ℝ)^2*((q:ℝ)-1)
      = ∑ y : Fin q, (((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ) - (q:ℝ))^2 := by
    rw [hpr, hsumsq]
    ring
  constructor
  · intro hp
    have hz : (pairs:ℝ) - (q:ℝ)^2*((q:ℝ)-1) = 0 := by
      have hpR : (pairs:ℝ) = ((q^2*(q-1) : ℕ) : ℝ) := by exact_mod_cast hp
      rw [hpR, hcast2]; ring
    rw [hkey] at hz
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun y (_ : y ∈ Finset.univ) => sq_nonneg
      (((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ) - (q:ℝ)))).mp hz
    intro y
    have hy := hterm y (Finset.mem_univ y)
    have hsub : ((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ) - (q:ℝ) = 0 := by
      nlinarith [hy, sq_nonneg (((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ) - (q:ℝ))]
    have hcast : ((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ) = (q:ℝ) := by linarith
    exact_mod_cast hcast
  · intro hall
    have hz : (∑ y : Fin q, (((Finset.univ.filter (fun x : Fin (q^2) => h x = y)).card : ℝ) - (q:ℝ))^2) = 0 := by
      refine Finset.sum_eq_zero (fun y _ => ?_)
      rw [hall y]; ring
    have hz2 : (pairs:ℝ) - (q:ℝ)^2*((q:ℝ)-1) = 0 := by rw [hkey, hz]
    have hpR : (pairs:ℝ) = ((q^2*(q-1) : ℕ) : ℝ) := by
      rw [hcast2]; linarith
    exact_mod_cast hpR
