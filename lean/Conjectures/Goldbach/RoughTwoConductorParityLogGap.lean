import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped ArithmeticFunction

private lemma totient_two_mul_of_even {N : ℕ} (hEven : Even N) :
    (2 * N).totient = 2 * N.totient :=
  Nat.totient_mul_of_dvd (even_iff_two_dvd.mp hEven)

private lemma u_sq_eq_one {N : ℕ} (hEven : Even N) :
    ((1 + N : ℕ) : ZMod (2 * N)) * ((1 + N : ℕ) : ZMod (2 * N)) = 1 := by
  rcases hEven with ⟨k, hk⟩
  have hnat : (1 + N) * (1 + N) = 1 + (2 * N) * (1 + k) := by
    rw [hk]
    ring
  rw [← Nat.cast_mul, hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    Nat.cast_one]

private lemma u_ne_one {N : ℕ} (hN : 8 ≤ N) :
    ((1 + N : ℕ) : ZMod (2 * N)) ≠ 1 := by
  intro h
  have hzero : (N : ZMod (2 * N)) = 0 := by
    have h1 : (1 : ZMod (2 * N)) + (N : ZMod (2 * N)) = 1 + 0 := by
      simpa [Nat.cast_add, Nat.cast_one, add_zero] using h
    exact add_left_cancel h1
  have hdvd : 2 * N ∣ N := (ZMod.natCast_eq_zero_iff N (2 * N)).mp hzero
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma u_ne_neg_one {N : ℕ} (hN : 8 ≤ N) :
    ((1 + N : ℕ) : ZMod (2 * N)) ≠ -1 := by
  intro h
  have hzero : ((N + 2 : ℕ) : ZMod (2 * N)) = 0 := by
    have h1 : ((1 + N : ℕ) : ZMod (2 * N)) + 1 = 0 := by
      rw [h, neg_add_cancel]
    have h2 : ((N + 2 : ℕ) : ZMod (2 * N)) = ((1 + N : ℕ) : ZMod (2 * N)) + 1 := by
      push_cast
      ring
    rw [h2, h1]
  have hdvd : 2 * N ∣ N + 2 := (ZMod.natCast_eq_zero_iff (N + 2) (2 * N)).mp hzero
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma star_dirichlet_apply_of_isUnit {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {a : ZMod M} (ha : IsUnit a) :
    starRingEnd ℂ (χ a) = χ a⁻¹ := by
  obtain ⟨u, rfl⟩ := ha
  have hpow : (χ (u : ZMod M)) ^ Fintype.card (ZMod M)ˣ = 1 := by
    rw [← map_pow]
    have hu : (u : ZMod M) ^ Fintype.card (ZMod M)ˣ = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    rw [hu, map_one]
  have hnorm : ‖χ (u : ZMod M)‖ = 1 := by
    have h1 : ‖χ (u : ZMod M)‖ ^ Fintype.card (ZMod M)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp h1
  have hmul_star : χ (u : ZMod M) * starRingEnd ℂ (χ (u : ZMod M)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hmul_inv : χ (u : ZMod M) * χ (u : ZMod M)⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ u.isUnit, map_one]
  have hne : χ (u : ZMod M) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hmul_inv
    exact zero_ne_one hmul_inv
  exact mul_left_cancel₀ hne (hmul_star.trans hmul_inv.symm)

private lemma dirichlet_apply_sq_eq_one_cases {M : ℕ}
    (χ : DirichletCharacter ℂ M) {x : ZMod M} (hx : x * x = 1) :
    χ x = 1 ∨ χ x = -1 := by
  have hsq : χ x * χ x = 1 := by
    rw [← map_mul, hx, map_one]
  exact mul_self_eq_one_iff.mp hsq

private lemma conductor_dvd_N_of_apply_u_eq_one {N : ℕ} (hN : 8 ≤ N)
    (χ : DirichletCharacter ℂ (2 * N))
    (hχu : χ ((1 + N : ℕ) : ZMod (2 * N)) = 1) :
    χ.conductor ∣ N := by
  have : NeZero (2 * N) := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  have hd : N ∣ 2 * N := dvd_mul_left N 2
  rw [← DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hd,
    DirichletCharacter.mem_conductorSet_iff,
    DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
  intro x hx
  rw [MonoidHom.mem_ker] at hx ⊢
  rw [Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
  have hxval : ZMod.cast (x : ZMod (2 * N)) = (1 : ZMod N) := by
    have := congrArg Units.val hx
    simpa [ZMod.unitsMap_val] using this
  set v : ℕ := (x : ZMod (2 * N)).val
  have hv_lt : v < 2 * N := ZMod.val_lt _
  have hv_cast : (v : ZMod (2 * N)) = (x : ZMod (2 * N)) := ZMod.natCast_zmod_val _
  have hv_mod : (v : ZMod N) = 1 := by
    rw [← ZMod.cast_natCast hd v, hv_cast, hxval]
  have hv_rem : v % N = 1 := by
    have h1 := (ZMod.natCast_eq_natCast_iff' v 1 N).mp (by simpa using hv_mod)
    rw [Nat.mod_eq_of_lt (by omega : 1 < N)] at h1
    exact h1
  have hv_cases : v = 1 ∨ v = 1 + N := by
    have hdiv : v = N * (v / N) + v % N := (Nat.div_add_mod v N).symm
    have hq : v / N < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).mpr (by omega)
    cases hq_val : v / N with
    | zero =>
      left
      rw [hq_val, mul_zero, zero_add, hv_rem] at hdiv
      exact hdiv
    | succ q =>
      cases q with
      | zero =>
        right
        rw [hq_val, zero_add, mul_one, hv_rem] at hdiv
        omega
      | succ q' =>
        rw [hq_val] at hq
        omega
  rcases hv_cases with h1 | h2
  · rw [← hv_cast, h1, Nat.cast_one, map_one]
  · rw [← hv_cast, h2, hχu]

private lemma zmod_neg_one_eq_one_iff {d : ℕ} :
    (-1 : ZMod d) = 1 ↔ d ∣ 2 := by
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    calc ((2 : ℕ) : ZMod d) = 1 + 1 := by norm_num
      _ = 1 + (-1 : ZMod d) := by rw [h]
      _ = 0 := add_neg_cancel 1
  · intro h
    have : (1 : ZMod d) + 1 = 0 := by
      have h2 : ((2 : ℕ) : ZMod d) = 1 + 1 := by norm_num
      rw [← h2, h]
    exact eq_neg_of_add_eq_zero_right this |>.symm

private lemma zmod_u_eq_one_iff {N d : ℕ} :
    ((1 + N : ℕ) : ZMod d) = 1 ↔ d ∣ N := by
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have h1 : (1 : ZMod d) + (N : ZMod d) = 1 + 0 := by
      simpa [Nat.cast_add, Nat.cast_one, add_zero] using h
    exact add_left_cancel h1
  · intro h
    simp [Nat.cast_add, Nat.cast_one, h]

private lemma zmod_neg_u_eq_one_iff {N d : ℕ} :
    -((1 + N : ℕ) : ZMod d) = 1 ↔ d ∣ (N + 2) := by
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have h1 : ((1 + N : ℕ) : ZMod d) + 1 = 0 := by
      have := neg_eq_iff_eq_neg.mp h
      rw [this, neg_add_cancel]
    have h2 : ((N + 2 : ℕ) : ZMod d) = ((1 + N : ℕ) : ZMod d) + 1 := by
      push_cast
      ring
    rw [h2, h1]
  · intro h
    have h1 : ((1 + N : ℕ) : ZMod d) + 1 = 0 := by
      have h2 : ((N + 2 : ℕ) : ZMod d) = ((1 + N : ℕ) : ZMod d) + 1 := by
        push_cast
        ring
      rw [← h2, h]
    exact (neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left h1))

private lemma card_filter_conductor_dvd {N d : ℕ} (hN : 8 ≤ N) (hEven : Even N)
    (hd : d ∣ 2 * N) (s : ℝ) (hs : s = -1 ∨ s = 1) :
    (((Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * N) =>
        (χ (-1) = -1 ∧ χ ((1 + N : ℕ) : ZMod (2 * N)) = (s : ℂ)) ∧
          χ.conductor ∣ d)).card : ℝ)) =
      ((d.totient : ℝ) / 4) *
        ((1 - if d ∣ 2 then (1 : ℝ) else 0) +
          s * ((if d ∣ N then (1 : ℝ) else 0) - (if d ∣ (N + 2) then (1 : ℝ) else 0))) := by
  classical
  have : NeZero (2 * N) := ⟨by omega⟩
  have hd_ne : d ≠ 0 := fun h0 => by
    rw [h0, zero_dvd_iff] at hd
    omega
  have : NeZero d := ⟨hd_ne⟩
  set u : ZMod (2 * N) := ((1 + N : ℕ) : ZMod (2 * N))
  set ud : ZMod d := ((1 + N : ℕ) : ZMod d)
  have hu_sq : u * u = 1 := u_sq_eq_one hEven
  have hud_sq : ud * ud = 1 := by
    have h1 := congrArg (ZMod.castHom hd (ZMod d)) hu_sq
    have hcast_u0 : ZMod.castHom hd (ZMod d) u = ud := by
      change ZMod.castHom hd (ZMod d) ((1 + N : ℕ) : ZMod (2 * N)) = ((1 + N : ℕ) : ZMod d)
      exact map_natCast (ZMod.castHom hd (ZMod d)) (1 + N)
    rw [map_mul, map_one, hcast_u0] at h1
    exact h1
  let uUnit : (ZMod (2 * N))ˣ := ⟨u, u, hu_sq, hu_sq⟩
  have hcast_u : ∀ ψ : DirichletCharacter ℂ d,
      (DirichletCharacter.changeLevel hd ψ) u = ψ ud := by
    intro ψ
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd uUnit
    have h2 : ZMod.cast (uUnit : ZMod (2 * N)) = ud := by
      change ZMod.cast ((1 + N : ℕ) : ZMod (2 * N)) = ((1 + N : ℕ) : ZMod d)
      exact ZMod.cast_natCast hd (1 + N)
    change (DirichletCharacter.changeLevel hd ψ) (uUnit : ZMod (2 * N)) = ψ ud
    rw [h1, h2]
  have hcast_neg1 : ∀ ψ : DirichletCharacter ℂ d,
      (DirichletCharacter.changeLevel hd ψ) (-1 : ZMod (2 * N)) = ψ (-1 : ZMod d) := by
    intro ψ
    have hcop : IsCoprime (-1 : ℤ) (2 * N : ℕ) := ⟨-1, 0, by ring⟩
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hcop
    simpa using h1
  set S2N : Finset (DirichletCharacter ℂ (2 * N)) :=
    Finset.univ.filter (fun χ => (χ (-1) = -1 ∧ χ u = (s : ℂ)) ∧ χ.conductor ∣ d)
  set Sd : Finset (DirichletCharacter ℂ d) :=
    Finset.univ.filter (fun ψ => ψ (-1) = -1 ∧ ψ ud = (s : ℂ))
  have hcard_eq : S2N.card = Sd.card := by
    symm
    refine Finset.card_nbij (DirichletCharacter.changeLevel hd) ?_ ?_ ?_
    · intro ψ hψ
      simp only [Finset.mem_coe, Sd, S2N, Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hcast_neg1, hψ.1]
      · rw [hcast_u, hψ.2]
      · rw [DirichletCharacter.conductor_changeLevel]
        exact ψ.conductor_dvd_level
    · intro ψ₁ _ ψ₂ _ h
      exact DirichletCharacter.changeLevel_injective hd h
    · intro χ hχ
      simp only [Finset.mem_coe, S2N, Finset.mem_filter, Finset.mem_univ, true_and] at hχ
      have hfac : χ.FactorsThrough d :=
        (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hd).mpr hχ.2
      obtain ⟨_, ψ, rfl⟩ := hfac
      refine ⟨ψ, ?_, rfl⟩
      simp only [Finset.mem_coe, Sd, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [← hcast_neg1]; exact hχ.1.1, by rw [← hcast_u]; exact hχ.1.2⟩
  rw [hcard_eq]
  have hsum_complex :
      (4 : ℂ) * (Sd.card : ℂ) =
        (d.totient : ℂ) *
          ((1 - if d ∣ 2 then (1 : ℂ) else 0) +
            (s : ℂ) * ((if d ∣ N then (1 : ℂ) else 0) - (if d ∣ (N + 2) then (1 : ℂ) else 0))) := by
    have hcard_sum : (Sd.card : ℂ) =
        ∑ ψ : DirichletCharacter ℂ d,
          if ψ (-1 : ZMod d) = -1 ∧ ψ ud = (s : ℂ) then (1 : ℂ) else 0 := by
      simp only [Sd, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hcard_sum, Finset.mul_sum]
    have hpt : ∀ ψ : DirichletCharacter ℂ d,
        (4 : ℂ) * (if ψ (-1 : ZMod d) = -1 ∧ ψ ud = (s : ℂ) then (1 : ℂ) else 0) =
          (1 : ℂ) - ψ (-1 : ZMod d) + (s : ℂ) * (ψ ud - ψ (-ud)) := by
      intro ψ
      have hneg : ψ (-ud) = ψ (-1 : ZMod d) * ψ ud := by
        rw [← map_mul]
        congr 1
        ring
      rw [hneg]
      have h1 : ψ (-1 : ZMod d) = 1 ∨ ψ (-1 : ZMod d) = -1 :=
        dirichlet_apply_sq_eq_one_cases ψ (by ring)
      have h2 : ψ ud = 1 ∨ ψ ud = -1 :=
        dirichlet_apply_sq_eq_one_cases ψ hud_sq
      rcases hs with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        simp [h1, h2] <;> norm_num
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum1 : ∑ _ψ : DirichletCharacter ℂ d, (1 : ℂ) = (d.totient : ℂ) := by
      have h := DirichletCharacter.sum_characters_eq ℂ (1 : ZMod d)
      simpa using h
    have hsum_m1 : ∑ ψ : DirichletCharacter ℂ d, ψ (-1 : ZMod d) =
        if d ∣ 2 then (d.totient : ℂ) else 0 := by
      rw [DirichletCharacter.sum_characters_eq ℂ (-1 : ZMod d)]
      simp only [zmod_neg_one_eq_one_iff]
    have hsum_ud : ∑ ψ : DirichletCharacter ℂ d, ψ ud =
        if d ∣ N then (d.totient : ℂ) else 0 := by
      rw [DirichletCharacter.sum_characters_eq ℂ ud]
      simp only [ud, zmod_u_eq_one_iff]
    have hsum_mud : ∑ ψ : DirichletCharacter ℂ d, ψ (-ud) =
        if d ∣ (N + 2) then (d.totient : ℂ) else 0 := by
      rw [DirichletCharacter.sum_characters_eq ℂ (-ud)]
      simp only [ud, zmod_neg_u_eq_one_iff]
    rw [hsum1, hsum_m1, hsum_ud, hsum_mud]
    split_ifs <;> ring
  have hreal : (4 : ℝ) * (Sd.card : ℝ) =
      (d.totient : ℝ) *
        ((1 - if d ∣ 2 then (1 : ℝ) else 0) +
          s * ((if d ∣ N then (1 : ℝ) else 0) - (if d ∣ (N + 2) then (1 : ℝ) else 0))) := by
    have hcast : (((4 : ℝ) * (Sd.card : ℝ) : ℝ) : ℂ) =
        (((d.totient : ℝ) *
          ((1 - if d ∣ 2 then (1 : ℝ) else 0) +
            s * ((if d ∣ N then (1 : ℝ) else 0) - (if d ∣ (N + 2) then (1 : ℝ) else 0))) : ℝ) : ℂ) := by
      simpa [apply_ite Complex.ofReal] using hsum_complex
    exact Complex.ofReal_injective hcast
  linarith

private lemma card_filter_conductor_eq {N d : ℕ} (hN : 8 ≤ N) (hEven : Even N)
    (hd : d ∈ (2 * N).divisors) (s : ℝ) (hs : s = -1 ∨ s = 1) :
    let F : Finset (DirichletCharacter ℂ (2 * N)) :=
      Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ ((1 + N : ℕ) : ZMod (2 * N)) = (s : ℂ))
    let Cs : ℕ → ℝ := fun t =>
      ((t.totient : ℝ) / 4) *
        ((1 - if t ∣ 2 then (1 : ℝ) else 0) +
          s * ((if t ∣ N then (1 : ℝ) else 0) - (if t ∣ (N + 2) then (1 : ℝ) else 0)))
    ((F.filter (fun χ => χ.conductor = d)).card : ℝ) =
      ∑ t ∈ d.divisors, (ArithmeticFunction.moebius (d / t) : ℝ) * Cs t := by
  classical
  dsimp only
  set F : Finset (DirichletCharacter ℂ (2 * N)) :=
    Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ ((1 + N : ℕ) : ZMod (2 * N)) = (s : ℂ))
  set f : ℕ → ℝ := fun t => ((F.filter (fun χ => χ.conductor = t)).card : ℝ)
  set g : ℕ → ℝ := fun t => ((F.filter (fun χ => χ.conductor ∣ t)).card : ℝ)
  have hsum_fg : ∀ n > 0, ∑ t ∈ n.divisors, f t = g n := by
    intro n hn
    have hbi : F.filter (fun χ => χ.conductor ∣ n) =
        n.divisors.biUnion (fun t => F.filter (fun χ => χ.conductor = t)) := by
      ext χ
      simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors]
      constructor
      · rintro ⟨hχ, hdvd⟩
        exact ⟨χ.conductor, ⟨hdvd, hn.ne'⟩, hχ, rfl⟩
      · rintro ⟨t, ⟨ht, _⟩, hχ, rfl⟩
        exact ⟨hχ, ht⟩
    have hdisj : Set.PairwiseDisjoint (n.divisors : Set ℕ)
        (fun t => F.filter (fun χ => χ.conductor = t)) := by
      intro t₁ _ t₂ _ hne
      exact Finset.disjoint_left.mpr fun χ h₁ h₂ => by
        simp only [Finset.mem_filter] at h₁ h₂
        exact hne (h₁.2.symm.trans h₂.2)
    have hcard : (F.filter (fun χ => χ.conductor ∣ n)).card =
        ∑ t ∈ n.divisors, (F.filter (fun χ => χ.conductor = t)).card := by
      rw [hbi, Finset.card_biUnion hdisj]
    simp only [f, g, ← Nat.cast_sum, hcard]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum_fg) d
    (Nat.pos_of_mem_divisors hd)
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => (ArithmeticFunction.moebius x : ℝ) * g y)] at hinv
  change f d = _
  rw [← hinv]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht_dvd : t ∣ 2 * N := dvd_trans (Nat.dvd_of_mem_divisors ht) (Nat.dvd_of_mem_divisors hd)
  have hgt : g t = ((t.totient : ℝ) / 4) *
      ((1 - if t ∣ 2 then (1 : ℝ) else 0) +
        s * ((if t ∣ N then (1 : ℝ) else 0) - (if t ∣ (N + 2) then (1 : ℝ) else 0))) := by
    have hfilt : F.filter (fun χ => χ.conductor ∣ t) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * N) =>
          (χ (-1) = -1 ∧ χ ((1 + N : ℕ) : ZMod (2 * N)) = (s : ℂ)) ∧ χ.conductor ∣ t) := by
      ext χ
      simp [F]
    change ((F.filter (fun χ => χ.conductor ∣ t)).card : ℝ) = _
    rw [hfilt]
    exact card_filter_conductor_dvd hN hEven ht_dvd s hs
  rw [hgt]

private lemma card_Fp_Fm {N : ℕ} (hN : 8 ≤ N) (hEven : Even N) :
    let u : ZMod (2 * N) := ((1 + N : ℕ) : ZMod (2 * N))
    let Fp : Finset (DirichletCharacter ℂ (2 * N)) :=
      Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ u = -1)
    let Fm : Finset (DirichletCharacter ℂ (2 * N)) :=
      Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ u = 1)
    2 * Fp.card = N.totient ∧ 2 * Fm.card = N.totient := by
  classical
  dsimp only
  have hnot2 : ¬ (2 * N ∣ 2) := fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  have hnotN : ¬ (2 * N ∣ N) := fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  have hnotN2 : ¬ (2 * N ∣ N + 2) := fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  have htot : (2 * N).totient = 2 * N.totient := totient_two_mul_of_even hEven
  have haux : ∀ s : ℝ, s = -1 ∨ s = 1 →
      2 * (Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * N) =>
        χ (-1) = -1 ∧ χ ((1 + N : ℕ) : ZMod (2 * N)) = (s : ℂ))).card = N.totient := by
    intro s hs
    have hfilt : Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * N) =>
        (χ (-1) = -1 ∧ χ ((1 + N : ℕ) : ZMod (2 * N)) = (s : ℂ)) ∧ χ.conductor ∣ 2 * N) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * N) =>
          χ (-1) = -1 ∧ χ ((1 + N : ℕ) : ZMod (2 * N)) = (s : ℂ)) := by
      ext χ
      simp [DirichletCharacter.conductor_dvd_level]
    have h1 := card_filter_conductor_dvd hN hEven (dvd_refl (2 * N)) s hs
    rw [hfilt, if_neg hnot2, if_neg hnotN, if_neg hnotN2, htot] at h1
    have h2 : (2 * (Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * N) =>
        χ (-1) = -1 ∧ χ ((1 + N : ℕ) : ZMod (2 * N)) = (s : ℂ))).card : ℝ) = (N.totient : ℝ) := by
      push_cast at h1 ⊢
      linarith
    exact_mod_cast h2
  exact ⟨by simpa using haux (-1) (Or.inl rfl), by simpa using haux 1 (Or.inr rfl)⟩

private lemma u_mul_odd_nat {N a : ℕ} (ha : Nat.Coprime a (2 * N)) :
    ((1 + N : ℕ) : ZMod (2 * N)) * (a : ZMod (2 * N)) = ((a + N : ℕ) : ZMod (2 * N)) := by
  have ha2 : Nat.Coprime a 2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 N) ha
  have hodd : a % 2 = 1 := by
    have hnot : ¬ (2 ∣ a) := fun h => by
      have : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd h (dvd_refl 2)
      rw [ha2.gcd_eq_one] at this
      omega
    omega
  have hnat : (1 + N) * a = (a + N) + (2 * N) * (a / 2) := by
    set q := a / 2
    have ha_eq : a = 2 * q + 1 := by omega
    rw [ha_eq]
    ring
  rw [← Nat.cast_mul, hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

private lemma zmod_eq_neg_add_N_iff {N a b : ℕ} (hN : 8 ≤ N) :
    ((b : ZMod (2 * N)) = -((a + N : ℕ) : ZMod (2 * N))) ↔ (a + b) % (2 * N) = N := by
  have h1 : ((b : ZMod (2 * N)) = -((a + N : ℕ) : ZMod (2 * N))) ↔
      ((a + b + N : ℕ) : ZMod (2 * N)) = 0 := by
    constructor
    · intro h
      have h2 : ((a + b + N : ℕ) : ZMod (2 * N)) = (b : ZMod (2 * N)) + ((a + N : ℕ) : ZMod (2 * N)) := by
        push_cast
        ring
      rw [h2, h, neg_add_cancel]
    · intro h
      have h2 : (b : ZMod (2 * N)) + ((a + N : ℕ) : ZMod (2 * N)) = 0 := by
        have h3 : ((a + b + N : ℕ) : ZMod (2 * N)) = (b : ZMod (2 * N)) + ((a + N : ℕ) : ZMod (2 * N)) := by
          push_cast
          ring
        rw [← h3, h]
      exact eq_neg_of_add_eq_zero_left h2
  rw [h1, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have hmod : (a + b + N) % (2 * N) = ((a + b) % (2 * N) + N) % (2 * N) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : N < 2 * N)]
  rw [hmod]
  have hlt : (a + b) % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
  constructor
  · intro h
    by_contra hne
    have : ((a + b) % (2 * N) + N) % (2 * N) ≠ 0 := by
      have hlt2 : (a + b) % (2 * N) + N < 3 * N := by omega
      by_cases hc : (a + b) % (2 * N) + N < 2 * N
      · rw [Nat.mod_eq_of_lt hc]
        omega
      · have hsub : ((a + b) % (2 * N) + N) % (2 * N) = (a + b) % (2 * N) + N - 2 * N := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
        omega
    exact this h
  · intro h
    rw [h]
    have : N + N = 2 * N := by omega
    rw [this, Nat.mod_self]

private lemma char_pair_diff_eq {N a b : ℕ} (hN : 8 ≤ N) (hEven : Even N)
    (ha : Nat.Coprime a (2 * N)) (hb : Nat.Coprime b (2 * N)) :
    let u : ZMod (2 * N) := ((1 + N : ℕ) : ZMod (2 * N))
    let Fp : Finset (DirichletCharacter ℂ (2 * N)) :=
      Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ u = -1)
    let Fm : Finset (DirichletCharacter ℂ (2 * N)) :=
      Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ u = 1)
    (∑ χ ∈ Fp, χ a * starRingEnd ℂ (χ b)) - (∑ χ ∈ Fm, χ a * starRingEnd ℂ (χ b)) =
      (N.totient : ℂ) *
        ((if (a + b) % (2 * N) = N then (1 : ℂ) else 0) -
          (if (a + N) % (2 * N) = b % (2 * N) then (1 : ℂ) else 0)) := by
  classical
  dsimp only
  have : NeZero (2 * N) := ⟨by omega⟩
  set u : ZMod (2 * N) := ((1 + N : ℕ) : ZMod (2 * N))
  have hu_sq : u * u = 1 := u_sq_eq_one hEven
  have hb_unit : IsUnit (b : ZMod (2 * N)) := (ZMod.isUnit_iff_coprime b (2 * N)).mpr hb
  have hrewrite :
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * N) => χ (-1) = -1 ∧ χ u = -1),
          χ a * starRingEnd ℂ (χ b)) -
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * N) => χ (-1) = -1 ∧ χ u = 1),
          χ a * starRingEnd ℂ (χ b)) =
      (1 / 2 : ℂ) * ∑ χ : DirichletCharacter ℂ (2 * N),
        (χ (-u) - χ u) * (χ a * starRingEnd ℂ (χ b)) := by
    simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have hneg : χ (-u) = χ (-1 : ZMod (2 * N)) * χ u := by
      rw [← map_mul]
      congr 1
      ring
    rw [hneg]
    have h1 := dirichlet_apply_sq_eq_one_cases χ (x := (-1 : ZMod (2 * N))) (by ring)
    have h2 := dirichlet_apply_sq_eq_one_cases χ hu_sq
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] <;> norm_num <;> ring
  rw [hrewrite]
  have hsplit :
      ∑ χ : DirichletCharacter ℂ (2 * N), (χ (-u) - χ u) * (χ a * starRingEnd ℂ (χ b)) =
        (∑ χ : DirichletCharacter ℂ (2 * N), χ (b : ZMod (2 * N))⁻¹ * χ (-u * (a : ZMod (2 * N)))) -
          (∑ χ : DirichletCharacter ℂ (2 * N), χ (b : ZMod (2 * N))⁻¹ * χ (u * (a : ZMod (2 * N)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [star_dirichlet_apply_of_isUnit χ hb_unit, map_mul, map_mul]
    ring
  rw [hsplit, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb_unit (-u * (a : ZMod (2 * N))),
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb_unit (u * (a : ZMod (2 * N)))]
  have hua : u * (a : ZMod (2 * N)) = ((a + N : ℕ) : ZMod (2 * N)) := u_mul_odd_nat ha
  have hneg_ua : -u * (a : ZMod (2 * N)) = -((a + N : ℕ) : ZMod (2 * N)) := by
    rw [neg_mul, hua]
  have hcond2 : ((b : ZMod (2 * N)) = ((a + N : ℕ) : ZMod (2 * N))) ↔
      (a + N) % (2 * N) = b % (2 * N) := by
    rw [eq_comm, ZMod.natCast_eq_natCast_iff']
  rw [hua, hneg_ua, totient_two_mul_of_even hEven]
  simp only [zmod_eq_neg_add_N_iff hN, hcond2]
  push_cast
  split_ifs <;> ring

private lemma weighted_sq_diff_eq {N : ℕ} (hN : 8 ≤ N) (hEven : Even N) (w : ℕ → ℝ) :
    let u : ZMod (2 * N) := ((1 + N : ℕ) : ZMod (2 * N))
    let Fp : Finset (DirichletCharacter ℂ (2 * N)) :=
      Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ u = -1)
    let Fm : Finset (DirichletCharacter ℂ (2 * N)) :=
      Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ u = 1)
    (2 / (N.totient : ℝ)) *
      ((∑ χ ∈ Fp, ‖∑ n ∈ Finset.Ioo 0 N, (w n : ℂ) * χ n‖ ^ 2) -
        (∑ χ ∈ Fm, ‖∑ n ∈ Finset.Ioo 0 N, (w n : ℂ) * χ n‖ ^ 2)) =
      2 * ∑ n ∈ (Finset.Ioo 0 N).filter (fun n => Nat.Coprime n N), w n * w (N - n) := by
  classical
  dsimp only
  have : NeZero (2 * N) := ⟨by omega⟩
  set u : ZMod (2 * N) := ((1 + N : ℕ) : ZMod (2 * N))
  set Fp : Finset (DirichletCharacter ℂ (2 * N)) :=
    Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ u = -1)
  set Fm : Finset (DirichletCharacter ℂ (2 * N)) :=
    Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ u = 1)
  have hcop_iff : ∀ n : ℕ, Nat.Coprime n (2 * N) ↔ Nat.Coprime n N := fun n => by
    constructor
    · exact Nat.Coprime.coprime_dvd_right (dvd_mul_left N 2)
    · intro h
      exact Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right (even_iff_two_dvd.mp hEven) h) h
  have hcomplex :
      ((∑ χ ∈ Fp, ‖∑ n ∈ Finset.Ioo 0 N, (w n : ℂ) * χ n‖ ^ 2 : ℝ) : ℂ) -
        ((∑ χ ∈ Fm, ‖∑ n ∈ Finset.Ioo 0 N, (w n : ℂ) * χ n‖ ^ 2 : ℝ) : ℂ) =
      (N.totient : ℂ) *
        ∑ n ∈ (Finset.Ioo 0 N).filter (fun n => Nat.Coprime n N), ((w n * w (N - n) : ℝ) : ℂ) := by
    have hexpand : ∀ F : Finset (DirichletCharacter ℂ (2 * N)),
        ((∑ χ ∈ F, ‖∑ n ∈ Finset.Ioo 0 N, (w n : ℂ) * χ n‖ ^ 2 : ℝ) : ℂ) =
          ∑ n ∈ Finset.Ioo 0 N, ∑ m ∈ Finset.Ioo 0 N,
            ((w n : ℂ) * (w m : ℂ)) * ∑ χ ∈ F, χ n * starRingEnd ℂ (χ m) := by
      intro F
      rw [Complex.ofReal_sum]
      have h1 : ∀ χ : DirichletCharacter ℂ (2 * N),
          ((‖∑ n ∈ Finset.Ioo 0 N, (w n : ℂ) * χ n‖ ^ 2 : ℝ) : ℂ) =
            ∑ n ∈ Finset.Ioo 0 N, ∑ m ∈ Finset.Ioo 0 N,
              ((w n : ℂ) * (w m : ℂ)) * (χ n * starRingEnd ℂ (χ m)) := by
        intro χ
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        simp only [map_sum, map_mul, Complex.conj_ofReal]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum]
    rw [hexpand Fp, hexpand Fm, ← Finset.sum_sub_distrib]
    have hsub_inner : ∀ n ∈ Finset.Ioo 0 N,
        (∑ m ∈ Finset.Ioo 0 N, ((w n : ℂ) * (w m : ℂ)) * ∑ χ ∈ Fp, χ n * starRingEnd ℂ (χ m)) -
          (∑ m ∈ Finset.Ioo 0 N, ((w n : ℂ) * (w m : ℂ)) * ∑ χ ∈ Fm, χ n * starRingEnd ℂ (χ m)) =
        if Nat.Coprime n N then (N.totient : ℂ) * ((w n * w (N - n) : ℝ) : ℂ) else 0 := by
      intro n hn
      rw [← Finset.sum_sub_distrib]
      have hn' := Finset.mem_Ioo.mp hn
      by_cases hcn : Nat.Coprime n N
      · rw [ite_eq_left hcn]
        have hcn2 : Nat.Coprime n (2 * N) := (hcop_iff n).mpr hcn
        have hsub_mem : N - n ∈ Finset.Ioo 0 N := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
        have hsub_cop : Nat.Coprime (N - n) (2 * N) := by
          rw [hcop_iff]
          refine Nat.coprime_of_dvd' fun p hp h1 h2 => ?_
          have hpn : p ∣ n := by
            have hadd : N - n + n = N := Nat.sub_add_cancel (by omega)
            rw [← hadd] at h2
            exact (Nat.dvd_add_right h1).mp h2
          exact (Nat.dvd_gcd hpn h2).trans (by rw [hcn.gcd_eq_one])
        have hterm : ∀ m ∈ Finset.Ioo 0 N,
            ((w n : ℂ) * (w m : ℂ)) * (∑ χ ∈ Fp, χ n * starRingEnd ℂ (χ m)) -
              ((w n : ℂ) * (w m : ℂ)) * (∑ χ ∈ Fm, χ n * starRingEnd ℂ (χ m)) =
            if m = N - n then (N.totient : ℂ) * ((w n * w (N - n) : ℝ) : ℂ) else 0 := by
          intro m hm
          have hm' := Finset.mem_Ioo.mp hm
          rw [← mul_sub]
          by_cases hcm : Nat.Coprime m (2 * N)
          · rw [char_pair_diff_eq hN hEven hcn2 hcm]
            have hmod1 : (n + m) % (2 * N) = N ↔ m = N - n := by
              rw [Nat.mod_eq_of_lt (by omega : n + m < 2 * N)]
              omega
            have hmod2 : (n + N) % (2 * N) ≠ m % (2 * N) := by
              rw [Nat.mod_eq_of_lt (by omega : n + N < 2 * N),
                Nat.mod_eq_of_lt (by omega : m < 2 * N)]
              omega
            rw [if_neg hmod2, sub_zero]
            by_cases hmeq : m = N - n
            · rw [if_pos (hmod1.mpr hmeq), if_pos hmeq, hmeq]
              push_cast
              ring
            · rw [if_neg (fun h => hmeq (hmod1.mp h)), if_neg hmeq]
              ring
          · have hne : m ≠ N - n := fun h => hcm (h ▸ hsub_cop)
            rw [if_neg hne]
            have hnotu : ¬ IsUnit (m : ZMod (2 * N)) := fun hu =>
              hcm ((ZMod.isUnit_iff_coprime m (2 * N)).mp hu)
            have hzero : ∀ χ : DirichletCharacter ℂ (2 * N), χ m = 0 :=
              fun χ => MulChar.map_nonunit χ hnotu
            simp [hzero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hsub_mem]
      · rw [if_neg hcn]
        have hcn2 : ¬ Nat.Coprime n (2 * N) := fun h => hcn ((hcop_iff n).mp h)
        have hnotu : ¬ IsUnit (n : ZMod (2 * N)) := fun hu =>
          hcn2 ((ZMod.isUnit_iff_coprime n (2 * N)).mp hu)
        have hzero : ∀ χ : DirichletCharacter ℂ (2 * N), χ n = 0 :=
          fun χ => MulChar.map_nonunit χ hnotu
        refine Finset.sum_eq_zero fun m _ => ?_
        simp [hzero]
    rw [Finset.sum_congr rfl hsub_inner, ← Finset.sum_filter, Finset.mul_sum]
  have hreal_diff :
      (∑ χ ∈ Fp, ‖∑ n ∈ Finset.Ioo 0 N, (w n : ℂ) * χ n‖ ^ 2) -
        (∑ χ ∈ Fm, ‖∑ n ∈ Finset.Ioo 0 N, (w n : ℂ) * χ n‖ ^ 2) =
      (N.totient : ℝ) *
        ∑ n ∈ (Finset.Ioo 0 N).filter (fun n => Nat.Coprime n N), w n * w (N - n) := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum] using hcomplex
  rw [hreal_diff]
  have htot_real_ne : (N.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < N)).ne'
  field_simp [htot_real_ne]

private lemma sum_moebius_real (M : ℕ) :
    ∑ k ∈ M.divisors, (ArithmeticFunction.moebius k : ℝ) = if M = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f M) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have hcast : ((∑ k ∈ M.divisors, ArithmeticFunction.moebius k : ℤ) : ℝ) =
      ((if M = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
    exact_mod_cast h
  simpa [apply_ite Int.cast] using hcast

private lemma sum_moebius_mul_log_mul {t M : ℕ} (ht : t ≠ 0) :
    ∑ k ∈ M.divisors, (ArithmeticFunction.moebius k : ℝ) * Real.log ((t * k : ℕ) : ℝ) =
      (if M = 1 then Real.log (t : ℝ) else 0) - Λ M := by
  have hterm : ∀ k ∈ M.divisors,
      (ArithmeticFunction.moebius k : ℝ) * Real.log ((t * k : ℕ) : ℝ) =
        (ArithmeticFunction.moebius k : ℝ) * Real.log (t : ℝ) +
          (ArithmeticFunction.moebius k : ℝ) * Real.log (k : ℝ) := by
    intro k hk
    have hk0 : k ≠ 0 := (Nat.pos_of_mem_divisors hk).ne'
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ht) (by exact_mod_cast hk0)]
    ring
  have hvm : ∑ k ∈ M.divisors, (ArithmeticFunction.moebius k : ℝ) * Real.log (k : ℝ) = -Λ M := by
    simpa [ArithmeticFunction.log_apply] using ArithmeticFunction.sum_moebius_mul_log_eq (n := M)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_moebius_real, hvm]
  split_ifs <;> ring

private lemma log_sum_diff_eq_S1_sub_S2 {N : ℕ} (hN : 8 ≤ N) (hEven : Even N) :
    let u : ZMod (2 * N) := ((1 + N : ℕ) : ZMod (2 * N))
    let Fp : Finset (DirichletCharacter ℂ (2 * N)) :=
      Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ u = -1)
    let Fm : Finset (DirichletCharacter ℂ (2 * N)) :=
      Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ u = 1)
    (2 / (N.totient : ℝ)) * (∑ χ ∈ Fp, Real.log (χ.conductor : ℝ)) -
      (2 / (N.totient : ℝ)) * (∑ χ ∈ Fm, Real.log (χ.conductor : ℝ)) =
      (1 / (N.totient : ℝ)) *
        ((∑ t ∈ N.divisors, (t.totient : ℝ) * Λ ((2 * N) / t)) -
          (∑ t ∈ (Nat.gcd (2 * N) (N + 2)).divisors, (t.totient : ℝ) * Λ ((2 * N) / t))) := by
  classical
  dsimp only
  set u : ZMod (2 * N) := ((1 + N : ℕ) : ZMod (2 * N))
  set Fp : Finset (DirichletCharacter ℂ (2 * N)) :=
    Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ u = -1)
  set Fm : Finset (DirichletCharacter ℂ (2 * N)) :=
    Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ u = 1)
  have h2N_ne : 2 * N ≠ 0 := by omega
  have hfiber : ∀ F : Finset (DirichletCharacter ℂ (2 * N)),
      ∑ χ ∈ F, Real.log (χ.conductor : ℝ) =
        ∑ d ∈ (2 * N).divisors,
          ((F.filter (fun χ => χ.conductor = d)).card : ℝ) * Real.log (d : ℝ) := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun χ => χ.conductor)
      (t := (2 * N).divisors) (fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, h2N_ne⟩)]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hcongr : ∑ χ ∈ F.filter (fun χ => χ.conductor = d), Real.log (χ.conductor : ℝ) =
        ∑ _χ ∈ F.filter (fun χ => χ.conductor = d), Real.log (d : ℝ) := by
      refine Finset.sum_congr rfl fun χ hχ => ?_
      rw [(Finset.mem_filter.mp hχ).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  let D : ℕ → ℝ := fun t =>
    ((t.totient : ℝ) / 2) *
      ((if t ∣ (N + 2) then (1 : ℝ) else 0) - (if t ∣ N then (1 : ℝ) else 0))
  have hdiff_raw :
      (∑ χ ∈ Fp, Real.log (χ.conductor : ℝ)) - (∑ χ ∈ Fm, Real.log (χ.conductor : ℝ)) =
        ∑ d ∈ (2 * N).divisors,
          ∑ t ∈ d.divisors, (ArithmeticFunction.moebius (d / t) : ℝ) * D t * Real.log (d : ℝ) := by
    rw [hfiber Fp, hfiber Fm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hp := card_filter_conductor_eq hN hEven hd (-1) (Or.inl rfl)
    have hm := card_filter_conductor_eq hN hEven hd 1 (Or.inr rfl)
    simp only [Complex.ofReal_neg, Complex.ofReal_one] at hp hm
    rw [← sub_mul, hp, hm, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [D]
    ring
  have hswap :
      (∑ d ∈ (2 * N).divisors,
          ∑ t ∈ d.divisors, (ArithmeticFunction.moebius (d / t) : ℝ) * D t * Real.log (d : ℝ)) =
      ∑ t ∈ (2 * N).divisors,
        D t * ∑ k ∈ ((2 * N) / t).divisors,
          (ArithmeticFunction.moebius k : ℝ) * Real.log ((t * k : ℕ) : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p : (d : ℕ) × ℕ => (⟨p.2, p.1 / p.2⟩ : (t : ℕ) × ℕ))
      (fun q : (t : ℕ) × ℕ => (⟨q.1 * q.2, q.1⟩ : (d : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hd2N, _⟩, ⟨htd, hd0⟩⟩
      have ht0 : p.2 ≠ 0 := fun h0 => hd0 (by rw [h0, zero_dvd_iff] at htd; exact htd)
      refine ⟨⟨dvd_trans htd hd2N, h2N_ne⟩, ?_, ?_⟩
      · rcases htd with ⟨k, hk⟩
        rcases hd2N with ⟨q, hq⟩
        have hdiv1 : p.1 / p.2 = k := by rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ht0)]
        have hdiv2 : 2 * N / p.2 = k * q := by
          rw [hq, hk, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ht0)]
        rw [hdiv1, hdiv2]
        exact dvd_mul_right k q
      · exact (Nat.div_pos (Nat.le_of_dvd (by omega) (dvd_trans htd hd2N))
          (Nat.pos_of_ne_zero ht0)).ne'
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hq ⊢
      rcases hq with ⟨⟨ht2N, _⟩, ⟨hk, _⟩⟩
      have ht0 : q.1 ≠ 0 := fun h0 => h2N_ne (by rw [h0, zero_dvd_iff] at ht2N; exact ht2N)
      have hk0 : q.2 ≠ 0 := fun h0 => by
        rw [h0, zero_dvd_iff] at hk
        have hpos := Nat.div_pos (Nat.le_of_dvd (by omega) ht2N) (Nat.pos_of_ne_zero ht0)
        omega
      refine ⟨⟨?_, h2N_ne⟩, dvd_mul_right q.1 q.2, Nat.mul_ne_zero ht0 hk0⟩
      calc q.1 * q.2 ∣ q.1 * (2 * N / q.1) := Nat.mul_dvd_mul_left q.1 hk
        _ = 2 * N := Nat.mul_div_cancel' ht2N
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp
      exact Sigma.ext (Nat.mul_div_cancel' hp.2.1) (heq_of_eq rfl)
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hq
      have ht0 : q.1 ≠ 0 := fun h0 => h2N_ne (by rw [h0, zero_dvd_iff] at hq; exact hq.1.1)
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 (Nat.pos_of_ne_zero ht0)))
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp
      rw [Nat.mul_div_cancel' hp.2.1]
      ring
  have hsum_t :
      (∑ t ∈ (2 * N).divisors,
        D t * ∑ k ∈ ((2 * N) / t).divisors,
          (ArithmeticFunction.moebius k : ℝ) * Real.log ((t * k : ℕ) : ℝ)) =
      (1 / 2 : ℝ) *
        ((∑ t ∈ N.divisors, (t.totient : ℝ) * Λ ((2 * N) / t)) -
          (∑ t ∈ (Nat.gcd (2 * N) (N + 2)).divisors, (t.totient : ℝ) * Λ ((2 * N) / t))) := by
    have hpt : ∀ t ∈ (2 * N).divisors,
        D t * ∑ k ∈ ((2 * N) / t).divisors,
            (ArithmeticFunction.moebius k : ℝ) * Real.log ((t * k : ℕ) : ℝ) =
          (1 / 2 : ℝ) * ((if t ∣ N then (t.totient : ℝ) * Λ ((2 * N) / t) else 0) -
            (if t ∣ (N + 2) then (t.totient : ℝ) * Λ ((2 * N) / t) else 0)) := by
      intro t ht
      have ht0 : t ≠ 0 := (Nat.pos_of_mem_divisors ht).ne'
      have ht_dvd : t ∣ 2 * N := Nat.dvd_of_mem_divisors ht
      rw [sum_moebius_mul_log_mul ht0]
      have hD_if : D t * (if (2 * N) / t = 1 then Real.log (t : ℝ) else 0) = 0 := by
        split_ifs with h1
        · have ht_eq : t = 2 * N := by
            have := Nat.mul_div_cancel' ht_dvd
            rw [h1, mul_one] at this
            exact this
          have hnotN : ¬ (t ∣ N) := fun h => by
            rw [ht_eq] at h
            have := Nat.le_of_dvd (by omega) h
            omega
          have hnotN2 : ¬ (t ∣ N + 2) := fun h => by
            rw [ht_eq] at h
            have := Nat.le_of_dvd (by omega) h
            omega
          simp [D, hnotN, hnotN2]
        · ring
      rw [mul_sub, hD_if, zero_sub]
      dsimp only [D]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    have h1 : ∑ t ∈ (2 * N).divisors, (if t ∣ N then (t.totient : ℝ) * Λ ((2 * N) / t) else 0) =
        ∑ t ∈ N.divisors, (t.totient : ℝ) * Λ ((2 * N) / t) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext t
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨⟨_, _⟩, h⟩ => ⟨h, by omega⟩, fun ⟨h, _⟩ => ⟨⟨dvd_trans h (dvd_mul_left N 2), h2N_ne⟩, h⟩⟩
    have h2 : ∑ t ∈ (2 * N).divisors, (if t ∣ (N + 2) then (t.totient : ℝ) * Λ ((2 * N) / t) else 0) =
        ∑ t ∈ (Nat.gcd (2 * N) (N + 2)).divisors, (t.totient : ℝ) * Λ ((2 * N) / t) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext t
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have hgcd0 : Nat.gcd (2 * N) (N + 2) ≠ 0 := by
        intro h0
        have := Nat.gcd_eq_zero_iff.mp h0
        omega
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨⟨h1, h2⟩, hgcd0⟩, fun ⟨⟨h1, h2⟩, _⟩ => ⟨⟨h1, h2N_ne⟩, h2⟩⟩
    rw [h1, h2]
  have hdiff : (∑ χ ∈ Fp, Real.log (χ.conductor : ℝ)) - (∑ χ ∈ Fm, Real.log (χ.conductor : ℝ)) =
      (1 / 2 : ℝ) *
        ((∑ t ∈ N.divisors, (t.totient : ℝ) * Λ ((2 * N) / t)) -
          (∑ t ∈ (Nat.gcd (2 * N) (N + 2)).divisors, (t.totient : ℝ) * Λ ((2 * N) / t))) := by
    rw [hdiff_raw, hswap, hsum_t]
  rw [← mul_sub, hdiff]
  ring

private lemma odd_part_props {N : ℕ} (hN : 8 ≤ N) (hEven : Even N) :
    let a2 := N.factorization 2
    let mOdd := N / 2 ^ a2
    1 ≤ a2 ∧ 2 ^ a2 * mOdd = N ∧ ¬ (2 ∣ mOdd) ∧ mOdd ≠ 0 ∧
      N.totient = 2 ^ (a2 - 1) * mOdd.totient := by
  dsimp only
  set a2 := N.factorization 2
  set mOdd := N / 2 ^ a2
  have hN0 : N ≠ 0 := by omega
  have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
  have ha2_pos : 1 ≤ a2 := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hN0 h2N
  have hdvd : 2 ^ a2 ∣ N := Nat.ordProj_dvd N 2
  have hmul : 2 ^ a2 * mOdd = N := Nat.mul_div_cancel' hdvd
  have hodd : ¬ (2 ∣ mOdd) := by
    intro h2m
    have hpow : 2 ^ (a2 + 1) ∣ N := by
      rw [pow_succ, ← hmul]
      exact Nat.mul_dvd_mul_left (2 ^ a2) h2m
    exact Nat.pow_succ_factorization_not_dvd hN0 Nat.prime_two hpow
  have hm0 : mOdd ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hmul
    omega
  have hcop : Nat.Coprime (2 ^ a2) mOdd :=
    Nat.Coprime.pow_left a2 (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
  have htot : N.totient = 2 ^ (a2 - 1) * mOdd.totient := by
    rw [← hmul, Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  exact ⟨ha2_pos, hmul, hodd, hm0, htot⟩

private lemma sum_S1_eq {N : ℕ} (hN : 8 ≤ N) (hEven : Even N) :
    ∑ t ∈ N.divisors, (t.totient : ℝ) * Λ ((2 * N) / t) =
      2 * (N.totient : ℝ) * Real.log 2 := by
  obtain ⟨ha2_pos, hmul, hodd, hm0, htot⟩ := odd_part_props hN hEven
  set a2 := N.factorization 2
  set mOdd := N / 2 ^ a2
  have hN0 : N ≠ 0 := by omega
  set S : Finset ℕ := (Finset.range (a2 + 1)).image (fun i => 2 ^ i * mOdd)
  have hS_sub : S ⊆ N.divisors := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    have hi' : i ≤ a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine Nat.mem_divisors.mpr ⟨?_, hN0⟩
    rw [← hmul]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hi') mOdd
  have houtside : ∀ t ∈ N.divisors, t ∉ S → (t.totient : ℝ) * Λ ((2 * N) / t) = 0 := by
    intro t ht htS
    have ht_dvd : t ∣ N := Nat.dvd_of_mem_divisors ht
    have hnotpp : ¬ IsPrimePow ((2 * N) / t) := by
      intro hpp
      obtain ⟨p, k, hp, hk, heq⟩ := (isPrimePow_nat_iff _).mp hpp
      have hdiv_eq : (2 * N) / t = 2 * (N / t) := Nat.mul_div_assoc 2 ht_dvd
      have h2dvd_pk : 2 ∣ p ^ k := by
        rw [heq, hdiv_eq]
        exact dvd_mul_right 2 (N / t)
      have hp2 : p = 2 := by
        have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2dvd_pk
        exact ((Nat.dvd_prime hp).mp h2p).resolve_left (by omega) |>.symm
      rw [hp2] at heq
      have hNt : N / t = 2 ^ (k - 1) := by
        have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hdiv_eq, h2k] at heq
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) heq.symm
      have ht_mul : t * 2 ^ (k - 1) = 2 ^ a2 * mOdd := by
        rw [← hNt, Nat.mul_div_cancel' ht_dvd, hmul]
      have hcop_k : Nat.Coprime (2 ^ (k - 1)) mOdd :=
        Nat.Coprime.pow_left (k - 1) (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
      have hm_dvd_t : mOdd ∣ t := by
        have : mOdd ∣ t * 2 ^ (k - 1) := by
          rw [ht_mul]
          exact dvd_mul_left mOdd (2 ^ a2)
        exact hcop_k.symm.dvd_of_dvd_mul_right this
      rcases hm_dvd_t with ⟨q, hq⟩
      have hq_mul : q * 2 ^ (k - 1) = 2 ^ a2 := by
        have h1 : mOdd * (q * 2 ^ (k - 1)) = mOdd * 2 ^ a2 := by
          calc mOdd * (q * 2 ^ (k - 1)) = (mOdd * q) * 2 ^ (k - 1) := by ring
            _ = t * 2 ^ (k - 1) := by rw [hq]
            _ = 2 ^ a2 * mOdd := ht_mul
            _ = mOdd * 2 ^ a2 := by ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) h1
      have hq_dvd : q ∣ 2 ^ a2 := ⟨2 ^ (k - 1), hq_mul.symm⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hq_dvd
      apply htS
      refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
      rw [hq, mul_comm]
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp, mul_zero]
  rw [← Finset.sum_subset hS_sub houtside]
  have hinj : Set.InjOn (fun i => 2 ^ i * mOdd) (Finset.range (a2 + 1) : Set ℕ) := by
    intro i _ j _ h
    have hpow : 2 ^ i = 2 ^ j := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hm0) h
    exact Nat.pow_right_injective (by omega : 1 < 2) hpow
  rw [Finset.sum_image (fun i hi j hj h => hinj hi hj h)]
  have hterm : ∀ i ∈ Finset.range (a2 + 1),
      ((2 ^ i * mOdd).totient : ℝ) * Λ ((2 * N) / (2 ^ i * mOdd)) =
        ((2 ^ i).totient : ℝ) * ((mOdd.totient : ℝ) * Real.log 2) := by
    intro i hi
    have hi' : i ≤ a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcop_i : Nat.Coprime (2 ^ i) mOdd :=
      Nat.Coprime.pow_left i (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
    have hdiv_eq : (2 * N) / (2 ^ i * mOdd) = 2 ^ (a2 + 1 - i) := by
      have hnum : 2 * N = (2 ^ i * mOdd) * 2 ^ (a2 + 1 - i) := by
        rw [← hmul]
        calc 2 * (2 ^ a2 * mOdd) = 2 ^ (a2 + 1) * mOdd := by rw [pow_succ]; ring
          _ = (2 ^ i * 2 ^ (a2 + 1 - i)) * mOdd := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          _ = (2 ^ i * mOdd) * 2 ^ (a2 + 1 - i) := by ring
      rw [hnum, Nat.mul_div_cancel_left _ (Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hm0))]
    rw [hdiv_eq, ArithmeticFunction.vonMangoldt_apply_pow (by omega : a2 + 1 - i ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.totient_mul hcop_i]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum_pow : ∑ i ∈ Finset.range (a2 + 1), (2 ^ i).totient = 2 ^ a2 := by
    rw [← Nat.sum_divisors_prime_pow Nat.prime_two]
    exact Nat.sum_totient (2 ^ a2)
  have hsum_pow_real : ∑ i ∈ Finset.range (a2 + 1), ((2 ^ i).totient : ℝ) = (2 ^ a2 : ℝ) := by
    rw [← Nat.cast_sum, hsum_pow]
    push_cast
    rfl
  rw [hsum_pow_real, htot]
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (a2 - 1) = (2 : ℝ) ^ a2 := by
    have : 2 * 2 ^ (a2 - 1) = 2 ^ a2 := by
      conv_rhs => rw [show a2 = (a2 - 1) + 1 by omega, pow_succ, mul_comm]
    exact_mod_cast this
  push_cast
  linear_combination (mOdd.totient : ℝ) * Real.log 2 * h2pow.symm

private lemma gcd_two_mul_add_two {N : ℕ} (hN : 8 ≤ N) (hEven : Even N) :
    Nat.gcd (2 * N) (N + 2) = if N.factorization 2 = 1 then 4 else 2 := by
  obtain ⟨ha2_pos, hmul, hodd, _, _⟩ := odd_part_props hN hEven
  set a2 := N.factorization 2
  set mOdd := N / 2 ^ a2
  set g := Nat.gcd (2 * N) (N + 2)
  have hg_dvd_4 : g ∣ 4 := by
    have h1 : g ∣ 2 * N := Nat.gcd_dvd_left _ _
    have h2 : g ∣ 2 * (N + 2) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
    have hadd : 2 * (N + 2) = 2 * N + 4 := by ring
    rw [hadd] at h2
    exact (Nat.dvd_add_right h1).mp h2
  have h2_dvd_g : 2 ∣ g := Nat.dvd_gcd (dvd_mul_right 2 N)
    (dvd_add (even_iff_two_dvd.mp hEven) (dvd_refl 2))
  have h4_dvd_2N : 4 ∣ 2 * N := by
    rcases even_iff_two_dvd.mp hEven with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  split_ifs with ha1
  · have hN2 : N = 2 * mOdd := by simpa [ha1] using hmul.symm
    have hm_odd : mOdd % 2 = 1 := by
      rw [Nat.dvd_iff_mod_eq_zero] at hodd
      omega
    have h4_dvd_N2 : 4 ∣ N + 2 := by
      set q := mOdd / 2
      have hm_eq : mOdd = 2 * q + 1 := by
        have hdiv := Nat.div_add_mod mOdd 2
        omega
      refine ⟨q + 1, ?_⟩
      rw [hN2, hm_eq]
      ring
    have h4_dvd_g : 4 ∣ g := Nat.dvd_gcd h4_dvd_2N h4_dvd_N2
    exact Nat.dvd_antisymm hg_dvd_4 h4_dvd_g
  · have ha2_ge : 2 ≤ a2 := by omega
    have h4_dvd_N : 4 ∣ N := by
      rw [← hmul]
      exact dvd_mul_of_dvd_left (by
        calc 4 = 2 ^ 2 := by norm_num
          _ ∣ 2 ^ a2 := Nat.pow_dvd_pow 2 ha2_ge) mOdd
    have hnot4 : ¬ (4 ∣ N + 2) := by
      intro h4
      have : 4 ∣ 2 := (Nat.dvd_add_right h4_dvd_N).mp h4
      omega
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (N + 2) (by omega)
    have hg_ne4 : g ≠ 4 := fun h => hnot4 (h ▸ Nat.gcd_dvd_right _ _)
    have hg_le : g ≤ 4 := Nat.le_of_dvd (by omega) hg_dvd_4
    rcases h2_dvd_g with ⟨q, hq⟩
    omega

private lemma not_isPrimePow_two_pow_mul_odd {r m : ℕ} (hr : 1 ≤ r) (hm : 1 < m)
    (hodd : ¬ (2 ∣ m)) : ¬ IsPrimePow (2 ^ r * m) := by
  intro hpp
  obtain ⟨p, k, hp, hk, heq⟩ := (isPrimePow_nat_iff _).mp hpp
  have h2dvd : 2 ∣ p ^ k := by
    rw [heq]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : r ≠ 0)) m
  have hp2 : p = 2 :=
    ((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h2dvd)).resolve_left (by omega) |>.symm
  rw [hp2] at heq
  have hm_dvd : m ∣ 2 ^ k := ⟨2 ^ r, by rw [mul_comm, heq]⟩
  have hmin_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : m.minFac ∣ 2 ^ k := dvd_trans (Nat.minFac_dvd m) hm_dvd
  have hmin2 : m.minFac = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp (hmin_prime.dvd_of_dvd_pow hmin_dvd)).resolve_left
      hmin_prime.ne_one
  exact hodd (hmin2 ▸ Nat.minFac_dvd m)

private lemma sum_S2_eq {N : ℕ} (hN : 8 ≤ N) (hEven : Even N) :
    let a2 := N.factorization 2
    let mOdd := N / 2 ^ a2
    (1 / (N.totient : ℝ)) *
        ∑ t ∈ (Nat.gcd (2 * N) (N + 2)).divisors, (t.totient : ℝ) * Λ ((2 * N) / t) =
      if mOdd = 1 then (4 / ((2 : ℝ) ^ a2)) * Real.log 2
      else if a2 = 1 ∧ IsPrimePow mOdd then
        2 * Real.log (mOdd.minFac : ℝ) / (mOdd.totient : ℝ)
      else 0 := by
  dsimp only
  obtain ⟨ha2_pos, hmul, hodd, hm0, htot⟩ := odd_part_props hN hEven
  set a2 := N.factorization 2
  set mOdd := N / 2 ^ a2
  rw [gcd_two_mul_add_two hN hEven]
  by_cases hm1 : mOdd = 1
  · rw [if_pos hm1]
    have hN_pow : N = 2 ^ a2 := by simpa [hm1] using hmul.symm
    have ha2_ge : 3 ≤ a2 := by
      by_contra hlt
      have : a2 ≤ 2 := by omega
      have : 2 ^ a2 ≤ 4 := by
        calc 2 ^ a2 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) this
          _ = 4 := by norm_num
      omega
    have ha2_ne1 : a2 ≠ 1 := by omega
    rw [if_neg ha2_ne1]
    have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hdiv2, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
    have hdiv_1 : (2 * N) / 1 = 2 ^ (a2 + 1) := by
      rw [Nat.div_one, hN_pow, pow_succ, mul_comm]
    have hdiv_2 : (2 * N) / 2 = 2 ^ a2 := by
      rw [Nat.mul_div_cancel_left N (by omega), hN_pow]
    rw [hdiv_1, hdiv_2,
      ArithmeticFunction.vonMangoldt_apply_pow (by omega : a2 + 1 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_pow (by omega : a2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    have htotN : (N.totient : ℝ) = (2 : ℝ) ^ a2 / 2 := by
      rw [htot, hm1, Nat.totient_one, mul_one]
      have h2pow : (2 : ℝ) * ((2 ^ (a2 - 1) : ℕ) : ℝ) = (2 : ℝ) ^ a2 := by
        have : 2 * 2 ^ (a2 - 1) = 2 ^ a2 := by
          conv_rhs => rw [show a2 = (a2 - 1) + 1 by omega, pow_succ, mul_comm]
        exact_mod_cast this
      linarith
    rw [htotN]
    have h1tot : (1 : ℕ).totient = 1 := by decide
    have h2tot : (2 : ℕ).totient = 1 := by decide
    rw [h1tot, h2tot]
    have hpow_ne : (2 : ℝ) ^ a2 ≠ 0 := by positivity
    field_simp [hpow_ne]
    ring
  · rw [ite_eq_right hm1]
    have hm_gt : 1 < mOdd := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm1⟩
    by_cases ha1 : a2 = 1
    · rw [if_pos ha1]
      have hdiv4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
      rw [hdiv4]
      rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
        Finset.sum_pair (by omega : (2 : ℕ) ≠ 4)]
      have h2N : 2 * N = 2 ^ 2 * mOdd := by
        rw [← hmul, ha1]
        ring
      have hq1 : (2 * N) / 1 = 2 ^ 2 * mOdd := by rw [Nat.div_one, h2N]
      have hq2 : (2 * N) / 2 = 2 ^ 1 * mOdd := by
        rw [Nat.mul_div_cancel_left N (by omega), ← hmul, ha1]
      have hq4 : (2 * N) / 4 = mOdd := by
        rw [h2N]
        exact Nat.mul_div_cancel_left mOdd (by omega : 0 < 4)
      rw [hq1, hq2, hq4,
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
          (not_isPrimePow_two_pow_mul_odd (by omega) hm_gt hodd),
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
          (not_isPrimePow_two_pow_mul_odd (by omega) hm_gt hodd)]
      have h4tot : (4 : ℕ).totient = 2 := by decide
      have htotN : N.totient = mOdd.totient := by
        simpa [ha1] using htot
      rw [h4tot, htotN, ArithmeticFunction.vonMangoldt_apply]
      by_cases hpp : IsPrimePow mOdd
      · rw [if_pos hpp, if_pos ⟨ha1, hpp⟩]
        ring
      · rw [if_neg hpp, if_neg (fun h => hpp h.2)]
        ring
    · rw [if_neg ha1, if_neg (fun h => ha1 h.1)]
      have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
      rw [hdiv2, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
      have hq1 : (2 * N) / 1 = 2 ^ (a2 + 1) * mOdd := by
        rw [Nat.div_one, ← hmul, pow_succ]
        ring
      have hq2 : (2 * N) / 2 = 2 ^ a2 * mOdd := by
        rw [Nat.mul_div_cancel_left N (by omega), ← hmul]
      rw [hq1, hq2,
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
          (not_isPrimePow_two_pow_mul_odd (by omega) hm_gt hodd),
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
          (not_isPrimePow_two_pow_mul_odd (by omega) hm_gt hodd)]
      ring

theorem Conjectures.Goldbach.RoughTwoConductorParityLogGap : (by
  classical
  exact
    ∀ (N : ℕ), 8 ≤ N → Even N →
      let u : ZMod (2 * N) := ((1 + N : ℕ) : ZMod (2 * N))
      let Fp : Finset (DirichletCharacter ℂ (2 * N)) :=
        Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ u = -1)
      let Fm : Finset (DirichletCharacter ℂ (2 * N)) :=
        Finset.univ.filter (fun χ => χ (-1) = -1 ∧ χ u = 1)
      let a2 : ℕ := N.factorization 2
      let mOdd : ℕ := N / (2 ^ a2)
      (u * u = 1 ∧ u ≠ 1 ∧ u ≠ -1 ∧
        2 * Fp.card = Nat.totient N ∧ 2 * Fm.card = Nat.totient N ∧
        (∀ χ ∈ Fm, χ.conductor ∣ N)) ∧
      (∀ (a b : ℕ), Nat.Coprime a (2 * N) → Nat.Coprime b (2 * N) →
        (∑ χ ∈ Fp, χ a * starRingEnd ℂ (χ b)) - (∑ χ ∈ Fm, χ a * starRingEnd ℂ (χ b)) =
          (Nat.totient N : ℂ) *
            ((if (a + b) % (2 * N) = N then (1 : ℂ) else 0) -
              (if (a + N) % (2 * N) = b % (2 * N) then (1 : ℂ) else 0))) ∧
      (∀ (w : ℕ → ℝ),
        (2 / (Nat.totient N : ℝ)) *
          ((∑ χ ∈ Fp, ‖∑ n ∈ Finset.Ioo 0 N, (w n : ℂ) * χ n‖ ^ 2) -
            (∑ χ ∈ Fm, ‖∑ n ∈ Finset.Ioo 0 N, (w n : ℂ) * χ n‖ ^ 2)) =
          2 * ∑ n ∈ (Finset.Ioo 0 N).filter (fun n => Nat.Coprime n N), w n * w (N - n)) ∧
      (∀ d ∈ (2 * N).divisors,
        let Cs : ℝ → ℕ → ℝ := fun s t =>
          ((Nat.totient t : ℝ) / 4) *
            ((1 - if t ∣ 2 then (1 : ℝ) else 0) +
              s * ((if t ∣ N then (1 : ℝ) else 0) - (if t ∣ (N + 2) then (1 : ℝ) else 0)))
        ((Fp.filter (fun χ => χ.conductor ∣ d)).card : ℝ) = Cs (-1) d ∧
        ((Fm.filter (fun χ => χ.conductor ∣ d)).card : ℝ) = Cs 1 d ∧
        ((Fp.filter (fun χ => χ.conductor = d)).card : ℝ) =
          ∑ t ∈ d.divisors, (ArithmeticFunction.moebius (d / t) : ℝ) * Cs (-1) t ∧
        ((Fm.filter (fun χ => χ.conductor = d)).card : ℝ) =
          ∑ t ∈ d.divisors, (ArithmeticFunction.moebius (d / t) : ℝ) * Cs 1 t) ∧
      ((2 / (Nat.totient N : ℝ)) * (∑ χ ∈ Fp, Real.log (χ.conductor : ℝ)) -
        (2 / (Nat.totient N : ℝ)) * (∑ χ ∈ Fm, Real.log (χ.conductor : ℝ)) =
        if mOdd = 1 then (2 - 4 / ((2 : ℝ) ^ a2)) * Real.log 2
        else if a2 = 1 ∧ IsPrimePow mOdd then
          2 * Real.log 2 - 2 * Real.log (mOdd.minFac : ℝ) / (Nat.totient mOdd : ℝ)
        else 2 * Real.log 2)) := by
  classical
  intro N hN hEven
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hFp, hFm⟩ := card_Fp_Fm hN hEven
    refine ⟨u_sq_eq_one hEven, u_ne_one hN, u_ne_neg_one hN, hFp, hFm, ?_⟩
    intro χ hχ
    exact conductor_dvd_N_of_apply_u_eq_one hN χ (Finset.mem_filter.mp hχ).2.2
  · intro a b ha hb
    exact char_pair_diff_eq hN hEven ha hb
  · intro w
    exact weighted_sq_diff_eq hN hEven w
  · intro d hd
    have hd_dvd : d ∣ 2 * N := Nat.dvd_of_mem_divisors hd
    have hfilt_p :
        (Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * N) =>
            χ (-1) = -1 ∧ χ ((1 + N : ℕ) : ZMod (2 * N)) = -1)).filter
          (fun χ => χ.conductor ∣ d) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * N) =>
          (χ (-1) = -1 ∧ χ ((1 + N : ℕ) : ZMod (2 * N)) = ((-1 : ℝ) : ℂ)) ∧
            χ.conductor ∣ d) := by
      ext χ
      simp
    have hfilt_m :
        (Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * N) =>
            χ (-1) = -1 ∧ χ ((1 + N : ℕ) : ZMod (2 * N)) = 1)).filter
          (fun χ => χ.conductor ∣ d) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * N) =>
          (χ (-1) = -1 ∧ χ ((1 + N : ℕ) : ZMod (2 * N)) = ((1 : ℝ) : ℂ)) ∧
            χ.conductor ∣ d) := by
      ext χ
      simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfilt_p]
      exact card_filter_conductor_dvd hN hEven hd_dvd (-1) (Or.inl rfl)
    · rw [hfilt_m]
      exact card_filter_conductor_dvd hN hEven hd_dvd 1 (Or.inr rfl)
    · simpa using card_filter_conductor_eq hN hEven hd (-1) (Or.inl rfl)
    · simpa using card_filter_conductor_eq hN hEven hd 1 (Or.inr rfl)
  · rw [log_sum_diff_eq_S1_sub_S2 hN hEven, mul_sub, sum_S1_eq hN hEven, sum_S2_eq hN hEven]
    have htot_ne : (N.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < N)).ne'
    have h1 : (1 / (N.totient : ℝ)) * (2 * (N.totient : ℝ) * Real.log 2) = 2 * Real.log 2 := by
      field_simp [htot_ne]
    rw [h1]
    split_ifs <;> ring
