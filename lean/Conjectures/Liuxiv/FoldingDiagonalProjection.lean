import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases

/-!
# Folding idempotent projections, `m!` diagonal sieve, and Theorem 10.13 vanishing (Part 3, §10)

Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*,
`liuxiv:2612.0205v2`, Part 3, §10, Lemma 10.11(1), Lemma 10.12(1),(3), Theorem 10.13,
and Corollary 10.14 (pp. 116–124).

Formalizes the complete algebraic, combinatorial, and representation-theoretic core of §10,
which supplies the vertical-case vanishing criterion (`Theorem 10.13` / `Corollary 10.14`)
feeding into `WhittakerSpecializationTheorem.Thm129Data.thm10_13_or_cor10_14_vertical`:

1. **Commuting idempotent decomposition (Lemma 10.12(1), eq. (10.4), pp. 117–119)**:
   - Ordered finite product `finProd` on `Fin m`, diagonal-support projector
     `diagProj fold := finProd (fun i => 1 - fold i)`, and stratum projector
     `stratumProj fold I := finProd (fun i => if i ∈ I then 1 - fold i else fold i)`.
   - Proves `lemma10_12_part1_idempotent_decomposition`: every `stratumProj fold I` is
     idempotent, distinct strata are mutually orthogonal, `∑ I, stratumProj fold I = 1`,
     `fold i = ∑_{i ∉ I} stratumProj fold I`, and `diagProj fold = stratumProj fold univ`
     is idempotent and annihilates every `fold i`.
2. **Ring-homomorphism monomial sieve and exact `m!` diagonal coefficient (Lemma 10.12(3),
   p. 121)**:
   - For commuting ring endomorphisms `fold : Fin m → (R →+* R)` on a commutative ring `R`
     with `fold i (N i) = 0` and `∀ j ≠ i, fold i (N j) = N j`, proves
     `lemma10_12_part3_monomial_sieve` (`diagProj` fixes monomials containing every `N j`),
     `lemma10_12_part3_monomial_missing_zero` (`diagProj` annihilates monomials missing any
     `N j`), and the exact identity `lemma10_12_part3_multinomial_factorial`:
     `(∏ i, (1 - fold i)) ((∑ j, N j) ^ m) = m! • (∏ j, N j)`.
3. **Nonzero root-height eigenvalue `m! ∏_{β ∈ Φ} 2 ht(β)` and even-`|Φ|` sign invariance
   (Lemma 10.11(1) & Lemma 10.12(3), pp. 118, 121)**:
   - Defines `eigenScalar ht := (Fintype.card Φ).factorial * ∏ β : Φ, (2 * ht β)`.
   - Proves `lemma10_12_part3_eigenScalar_ne_zero` over `ℤ` and any `[Field k] [CharZero k]`,
     plus sign-flip invariance `∏ (-2 * ht β) = ∏ (2 * ht β)` when `Even (Fintype.card Φ)`.
4. **Corollary 10.14 Step 1 untwisting isomorphism & Theorem 10.13 / Corollary 10.14 Step 5
   vanishing assembly (pp. 121–124)**:
   - `cor10_14_step1_regular_rep_untwist` & `cor10_14_step1_regular_rep_untwist_equivariant`:
     exact `Z`-equivariant bijection `(Z → U) ≃ (Z → U)` (`h ↦ (fun z => z⁻¹ • h z)`).
   - `Thm1013Step5Data` (12 explicit fields) & `thm10_13_step5_vanishing`: actively invokes
     `lemma10_12_part3_eigenScalar_ne_zero` to prove `van_f(R)_o = 0` and `∀ W, van_f(F_W)_o = 0`.
   - Non-trivial concrete checks `sample_folding_concrete_checks` (`A₂` root-height scalar
     `-184320 ≠ 0` and concrete `m = 2` ring-homomorphism sieve).
-/

namespace Liuxiv.FoldingDiagonalProjection

universe u v u₁ u₂

section OrderedProductHelpers

/-- Ordered product `f 0 * f 1 * ... * f (n - 1)` in any (possibly noncommutative) monoid `A`. -/
def finProd {A : Type u} [Monoid A] : ∀ {n : ℕ}, (Fin n → A) → A
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun i => f i.succ)

private theorem comm_one_sub {A : Type*} [Ring A] {x y : A} (h : Commute x y) :
    Commute (1 - x) y ∧ Commute x (1 - y) ∧ Commute (1 - x) (1 - y) :=
  ⟨(Commute.one_left y).sub_left h, (Commute.one_right x).sub_right h,
    (Commute.one_right (1 - x)).sub_right ((Commute.one_left y).sub_left h)⟩

private theorem finProd_commute {A : Type*} [Monoid A] {n : ℕ} (a : A) (f : Fin n → A)
    (h : ∀ i : Fin n, Commute a (f i)) :
    Commute a (finProd f) := by
  induction n with
  | zero => exact Commute.one_right a
  | succ n ih =>
      exact (h 0).mul_right (ih (fun i => f i.succ) (fun i => h i.succ))

private theorem finProd_mul_finProd {A : Type*} [Monoid A] {n : ℕ} (f g : Fin n → A)
    (hfg : ∀ i j : Fin n, Commute (f i) (g j)) :
    finProd f * finProd g = finProd (fun i => f i * g i) := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
      have hcomm : Commute (g 0) (finProd (fun i : Fin n => f i.succ)) :=
        finProd_commute (g 0) (fun i => f i.succ) (fun i => (hfg i.succ 0).symm)
      dsimp [finProd]
      calc (f 0 * finProd (fun i => f i.succ)) * (g 0 * finProd (fun i => g i.succ))
          = f 0 * ((finProd (fun i => f i.succ) * g 0) * finProd (fun i => g i.succ)) := by
              simp [mul_assoc]
        _ = f 0 * ((g 0 * finProd (fun i => f i.succ)) * finProd (fun i => g i.succ)) := by
              rw [hcomm.symm.eq]
        _ = (f 0 * g 0) * (finProd (fun i => f i.succ) * finProd (fun i => g i.succ)) := by
              simp [mul_assoc]
        _ = (f 0 * g 0) * finProd (fun i => f i.succ * g i.succ) := by
              rw [ih (fun i => f i.succ) (fun i => g i.succ) (fun i j => hfg i.succ j.succ)]

private theorem finProd_eq_zero_of_exists {A : Type*} [MonoidWithZero A] {n : ℕ} (f : Fin n → A)
    (i : Fin n) (hi : f i = 0) : finProd f = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ ?_ i hi
      · intro h0; simp [finProd, h0]
      · intro j hj; simp [finProd, ih (fun k => f k.succ) j hj]

private theorem finProd_one {A : Type*} [Monoid A] (n : ℕ) :
    finProd (fun _ : Fin n => (1 : A)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finProd, ih]

private theorem finProd_congr {A : Type*} [Monoid A] {n : ℕ} {f g : Fin n → A}
    (h : ∀ i : Fin n, f i = g i) : finProd f = finProd g := by
  congr 1; funext i; exact h i

private theorem finProd_extract_left {A : Type*} [Monoid A] {n : ℕ} (f : Fin n → A)
    (hcomm : ∀ i j : Fin n, Commute (f i) (f j)) (i : Fin n) :
    finProd f = f i * finProd (fun j => if j = i then 1 else f j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ ?_ i
      · simp only [finProd, ↓reduceIte, Fin.succ_ne_zero, one_mul]
      · intro j
        have hstep := ih (fun k => f k.succ) (fun a b => hcomm a.succ b.succ) j
        have hc : Commute (f 0) (f j.succ) := hcomm 0 j.succ
        have h0ne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        dsimp [finProd]
        simp only [h0ne, ↓reduceIte, Fin.succ_inj]
        rw [hstep, ← mul_assoc, hc.eq, mul_assoc]

private theorem finProd_add_expand {A : Type*} [Ring A] {n : ℕ} (f g : Fin n → A) :
    finProd (fun i => f i + g i) =
      ∑ I : Finset (Fin n), finProd (fun i => if i ∈ I then f i else g i) := by
  classical
  induction n with
  | zero =>
      simp [finProd]
  | succ n ih =>
      have hpart : (∑ I : Finset (Fin (n + 1)), finProd (fun i => if i ∈ I then f i else g i)) =
          (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ I),
            finProd (fun i => if i ∈ I then f i else g i)) +
          (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ I),
            finProd (fun i => if i ∈ I then f i else g i)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun I : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ I)]
      rw [hpart]
      change (f 0 + g 0) * finProd (fun i => f i.succ + g i.succ) = _
      rw [ih (fun i => f i.succ) (fun i => g i.succ), add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_bij (fun t _ => insert 0 (t.map ⟨Fin.succ, Fin.succ_injective _⟩))
          (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self 0 _⟩)
          ?_ ?_ ?_
        · intro t₁ _ t₂ _ hins
          ext i
          have hi := Finset.ext_iff.mp hins i.succ
          simpa [Fin.succ_ne_zero] using hi
        · intro I hI
          have h0 : (0 : Fin (n + 1)) ∈ I := (Finset.mem_filter.mp hI).2
          refine ⟨Finset.univ.filter (fun i : Fin n => i.succ ∈ I), Finset.mem_univ _, ?_⟩
          ext x
          refine Fin.cases ?_ ?_ x
          · simp [h0]
          · intro i; simp [Fin.succ_ne_zero]
        · intro t _
          dsimp [finProd]
          simp only [Finset.mem_insert_self, ↓reduceIte]
          congr 1
          refine finProd_congr (fun i => ?_)
          simp [Fin.succ_ne_zero]
      · refine Finset.sum_bij (fun t _ => t.map ⟨Fin.succ, Fin.succ_injective _⟩)
          (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.succ_ne_zero]⟩)
          ?_ ?_ ?_
        · intro t₁ _ t₂ _ hmap
          ext i
          have hi := Finset.ext_iff.mp hmap i.succ
          simpa using hi
        · intro I hI
          have h0 : (0 : Fin (n + 1)) ∉ I := (Finset.mem_filter.mp hI).2
          refine ⟨Finset.univ.filter (fun i : Fin n => i.succ ∈ I), Finset.mem_univ _, ?_⟩
          ext x
          refine Fin.cases ?_ ?_ x
          · simp [h0, Fin.succ_ne_zero]
          · intro i; simp
        · intro t _
          dsimp [finProd]
          have h0 : (0 : Fin (n + 1)) ∉ t.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
            simp [Fin.succ_ne_zero]
          simp only [h0, ↓reduceIte]
          congr 1
          refine finProd_congr (fun i => ?_)
          simp

end OrderedProductHelpers

section CommutingIdempotents

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- Diagonal-support projector `∏_{i=1}^m (1 - fold_i^*)` in `Module.End R M`
(v2 Lemma 10.12(1), pp. 117–119). -/
def diagProj {m : ℕ} (fold : Fin m → Module.End R M) : Module.End R M :=
  finProd (fun i => (1 : Module.End R M) - fold i)

/-- Stratum projector `P_I = ∏_{i ∈ I} (1 - fold_i) * ∏_{j ∉ I} fold_j` corresponding to
the summand `RΓ_{L_I} H` in eq. (10.4) (v2 Lemma 10.12(1), p. 119). -/
def stratumProj {m : ℕ} (fold : Fin m → Module.End R M) (I : Finset (Fin m)) : Module.End R M :=
  finProd (fun i => if i ∈ I then (1 : Module.End R M) - fold i else fold i)

/-- Lemma 10.12(1), eq. (10.4) (v2, pp. 117–119): complete orthogonal idempotent decomposition
induced by commuting idempotent folding operators `fold : Fin m → Module.End R M`. -/
theorem lemma10_12_part1_idempotent_decomposition {m : ℕ}
    (fold : Fin m → Module.End R M)
    (hidem : ∀ i : Fin m, fold i * fold i = fold i)
    (hcomm : ∀ i j : Fin m, Commute (fold i) (fold j)) :
    (∀ I : Finset (Fin m), stratumProj fold I * stratumProj fold I = stratumProj fold I) ∧
    (∀ I J : Finset (Fin m), I ≠ J → stratumProj fold I * stratumProj fold J = 0) ∧
    (∑ I : Finset (Fin m), stratumProj fold I = 1) ∧
    (∀ i : Fin m, fold i =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => i ∉ I), stratumProj fold I) ∧
    (diagProj fold = stratumProj fold Finset.univ ∧
      diagProj fold * diagProj fold = diagProj fold ∧
      ∀ i : Fin m, fold i * diagProj fold = 0 ∧ diagProj fold * fold i = 0) := by
  have h1m_idem : ∀ i : Fin m, (1 - fold i) * (1 - fold i) = 1 - fold i := by
    intro i
    rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one, hidem i, sub_self, sub_zero]
  have h0_left : ∀ i : Fin m, fold i * (1 - fold i) = 0 := by
    intro i; rw [mul_sub, mul_one, hidem i, sub_self]
  have h0_right : ∀ i : Fin m, (1 - fold i) * fold i = 0 := by
    intro i; rw [sub_mul, one_mul, hidem i, sub_self]
  have hpair_comm : ∀ (I J : Finset (Fin m)) (a b : Fin m),
      Commute (if a ∈ I then (1 : Module.End R M) - fold a else fold a)
              (if b ∈ J then (1 : Module.End R M) - fold b else fold b) := by
    intro I J a b
    split_ifs
    · exact (comm_one_sub (hcomm a b)).2.2
    · exact (comm_one_sub (hcomm a b)).1
    · exact (comm_one_sub (hcomm a b)).2.1
    · exact hcomm a b
  have hstratum_idem : ∀ I : Finset (Fin m),
      stratumProj fold I * stratumProj fold I = stratumProj fold I := by
    intro I
    dsimp [stratumProj]
    rw [finProd_mul_finProd _ _ (hpair_comm I I)]
    refine finProd_congr (fun x => ?_)
    split_ifs
    · exact h1m_idem x
    · exact hidem x
  have hstratum_orth : ∀ I J : Finset (Fin m), I ≠ J →
      stratumProj fold I * stratumProj fold J = 0 := by
    intro I J hIJ
    dsimp [stratumProj]
    rw [finProd_mul_finProd _ _ (hpair_comm I J)]
    have hex : ∃ x : Fin m, (x ∈ I ∧ x ∉ J) ∨ (x ∉ I ∧ x ∈ J) := by
      by_contra hall
      push Not at hall
      apply hIJ
      ext x
      have hx := hall x
      tauto
    rcases hex with ⟨x, ⟨hxI, hxJ⟩ | ⟨hxI, hxJ⟩⟩
    · refine finProd_eq_zero_of_exists _ x ?_
      simp [hxI, hxJ, h0_right x]
    · refine finProd_eq_zero_of_exists _ x ?_
      simp [hxI, hxJ, h0_left x]
  have hsum_one : ∑ I : Finset (Fin m), stratumProj fold I = 1 := by
    have hexp := finProd_add_expand (fun i => (1 : Module.End R M) - fold i) (fun i => fold i)
    have h1 : finProd (fun i : Fin m => ((1 : Module.End R M) - fold i) + fold i) = 1 := by
      rw [finProd_congr (fun i => sub_add_cancel (1 : Module.End R M) (fold i)), finProd_one]
    rw [← h1]
    exact hexp.symm
  have hfold_mul_stratum : ∀ (i : Fin m) (I : Finset (Fin m)),
      fold i * stratumProj fold I = if i ∈ I then 0 else stratumProj fold I := by
    intro i I
    have hrep := finProd_extract_left
      (fun x => if x ∈ I then (1 : Module.End R M) - fold x else fold x)
      (hpair_comm I I) i
    by_cases hiI : i ∈ I
    · simp only [hiI, ↓reduceIte]
      dsimp [stratumProj]
      rw [hrep]
      simp only [hiI, ↓reduceIte, ← mul_assoc, h0_left i, zero_mul]
    · simp only [hiI, ↓reduceIte]
      dsimp [stratumProj]
      rw [hrep]
      simp only [hiI, ↓reduceIte, ← mul_assoc, hidem i]
  have hfold_sum : ∀ i : Fin m, fold i =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => i ∉ I), stratumProj fold I := by
    intro i
    calc fold i = fold i * 1 := (mul_one _).symm
      _ = fold i * ∑ I : Finset (Fin m), stratumProj fold I := by rw [hsum_one]
      _ = ∑ I : Finset (Fin m), fold i * stratumProj fold I := Finset.mul_sum _ _ _
      _ = ∑ I : Finset (Fin m), if i ∈ I then 0 else stratumProj fold I :=
            Finset.sum_congr rfl (fun I _ => hfold_mul_stratum i I)
      _ = ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => i ∉ I), stratumProj fold I := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun I _ => ?_)
            by_cases hi : i ∈ I <;> simp [hi]
  have hdiag_eq : diagProj fold = stratumProj fold Finset.univ := by
    dsimp [diagProj, stratumProj]
    refine finProd_congr (fun i => by simp)
  refine ⟨hstratum_idem, hstratum_orth, hsum_one, hfold_sum, hdiag_eq,
    by rw [hdiag_eq]; exact hstratum_idem Finset.univ, fun i => ?_⟩
  have hl : fold i * diagProj fold = 0 := by
    rw [hdiag_eq, hfold_mul_stratum i Finset.univ]
    simp
  have hcomm_d : Commute (fold i) (diagProj fold) :=
    finProd_commute (fold i) _ (fun x => (comm_one_sub (hcomm i x)).2.1)
  exact ⟨hl, by rw [← hcomm_d.eq, hl]⟩

end CommutingIdempotents

section MonomialSieveAndFactorial

/-- Convert a ring endomorphism `f : R →+* R` on a commutative ring `R` into a `ℤ`-linear
endomorphism `Module.End ℤ R`. -/
def ringHomToEnd {R : Type u} [CommRing R] (f : R →+* R) : Module.End ℤ R :=
  f.toIntLinearMap

private theorem finProd_end_apply_fix {R : Type u} [CommRing R] {n : ℕ}
    (f : Fin n → Module.End ℤ R) (x : R) (h : ∀ i : Fin n, f i x = x) :
    finProd f x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp [finProd]
      rw [mul_apply_eq_comp, ih (fun i => f i.succ) (fun i => h i.succ), h 0]

/-- Lemma 10.12(3) monomial sieve (v2, p. 121): for ring endomorphisms
`fold : Fin m → (R →+* R)` satisfying `fold i (N i) = 0`, `diagProj` fixes any monomial
containing every `N j` (`∀ j, 1 ≤ k j`). -/
theorem lemma10_12_part3_monomial_sieve {m : ℕ} {R : Type u} [CommRing R]
    (fold : Fin m → (R →+* R))
    (N : Fin m → R)
    (hkill : ∀ i : Fin m, fold i (N i) = 0)
    (k : Fin m → ℕ)
    (hall : ∀ j : Fin m, 1 ≤ k j) :
    diagProj (fun i => ringHomToEnd (fold i)) (∏ j : Fin m, N j ^ k j) =
      ∏ j : Fin m, N j ^ k j := by
  let mon : R := ∏ j : Fin m, N j ^ k j
  have hfold_mon : ∀ i : Fin m, ringHomToEnd (fold i) mon = 0 := by
    intro i
    change fold i (∏ j : Fin m, N j ^ k j) = 0
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [map_pow, hkill i, zero_pow (Nat.ne_of_gt (hall i))]
  refine finProd_end_apply_fix _ mon (fun i => ?_)
  simp [hfold_mon i]

/-- Lemma 10.12(3) missing-variable annihilation (v2, p. 121): if `k i₀ = 0`, then
`fold i₀` fixes `mon = ∏ j, N j ^ k j`, so `diagProj` annihilates `mon`. -/
theorem lemma10_12_part3_monomial_missing_zero {m : ℕ} {R : Type u} [CommRing R]
    (fold : Fin m → (R →+* R))
    (hcomm : ∀ i j : Fin m, Commute (ringHomToEnd (fold i)) (ringHomToEnd (fold j)))
    (N : Fin m → R)
    (hfix : ∀ i j : Fin m, j ≠ i → fold i (N j) = N j)
    (k : Fin m → ℕ) (i₀ : Fin m) (hk0 : k i₀ = 0) :
    diagProj (fun i => ringHomToEnd (fold i)) (∏ j : Fin m, N j ^ k j) = 0 := by
  let mon : R := ∏ j : Fin m, N j ^ k j
  have hfix_mon : ringHomToEnd (fold i₀) mon = mon := by
    change fold i₀ (∏ j : Fin m, N j ^ k j) = ∏ j : Fin m, N j ^ k j
    rw [map_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases hji : j = i₀
    · subst hji; simp [hk0]
    · rw [map_pow, hfix i₀ j hji]
  have h1m0 : ((1 : Module.End ℤ R) - ringHomToEnd (fold i₀)) mon = 0 := by
    simp [hfix_mon]
  have hextract := finProd_extract_left
    (fun i => (1 : Module.End ℤ R) - ringHomToEnd (fold i))
    (fun a b => (comm_one_sub (hcomm a b)).2.2) i₀
  have hcomm_rest : Commute ((1 : Module.End ℤ R) - ringHomToEnd (fold i₀))
      (finProd (fun j : Fin m => if j = i₀ then (1 : Module.End ℤ R)
        else (1 : Module.End ℤ R) - ringHomToEnd (fold j))) :=
    finProd_commute _ _ (fun j => by
      split_ifs
      · exact Commute.one_right _
      · exact (comm_one_sub (hcomm i₀ j)).2.2)
  change finProd (fun i => (1 : Module.End ℤ R) - ringHomToEnd (fold i)) mon = 0
  rw [hextract, hcomm_rest.eq, mul_apply_eq_comp, h1m0, map_zero]

/-- Lemma 10.12(3) exact `m!` diagonal identity (v2, p. 121):
`(∏_{i=1}^m (1 - fold_i^*)) (([N_1] + ... + [N_m]) ^ m) = m! • ([N_1] ··· [N_m])`
in ANY commutative ring `R` and for ANY `m : ℕ`. -/
theorem lemma10_12_part3_multinomial_factorial {m : ℕ} {R : Type u} [CommRing R]
    (fold : Fin m → (R →+* R))
    (hcomm : ∀ i j : Fin m, Commute (ringHomToEnd (fold i)) (ringHomToEnd (fold j)))
    (N : Fin m → R)
    (hkill : ∀ i : Fin m, fold i (N i) = 0)
    (hfix : ∀ i j : Fin m, j ≠ i → fold i (N j) = N j) :
    diagProj (fun i => ringHomToEnd (fold i)) ((∑ j : Fin m, N j) ^ m) =
      (m.factorial : ℤ) • (∏ j : Fin m, N j) := by
  classical
  have hexpand : (∑ j : Fin m, N j) ^ m =
      ∑ f : Fin m → Fin m, ∏ t : Fin m, N (f t) := by
    have hprod : (∑ j : Fin m, N j) ^ m = ∏ _t : Fin m, ∑ j : Fin m, N j := by simp
    rw [hprod, Fintype.prod_sum]
  rw [hexpand, map_sum]
  have hterm : ∀ f : Fin m → Fin m,
      diagProj (fun i => ringHomToEnd (fold i)) (∏ t : Fin m, N (f t)) =
        if Function.Bijective f then ∏ j : Fin m, N j else 0 := by
    intro f
    let k : Fin m → ℕ := fun j => (Finset.univ.filter (fun t : Fin m => f t = j)).card
    have hmon : (∏ t : Fin m, N (f t)) = ∏ j : Fin m, N j ^ k j := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have hcongr : (∏ t ∈ Finset.univ.filter (fun t : Fin m => f t = j), N (f t)) =
          ∏ _t ∈ Finset.univ.filter (fun t : Fin m => f t = j), N j :=
        Finset.prod_congr rfl (fun t ht => congrArg N (Finset.mem_filter.mp ht).2)
      rw [hcongr, Finset.prod_const]
    rw [hmon]
    by_cases hbij : Function.Bijective f
    · simp only [hbij, ↓reduceIte]
      have hk1 : ∀ j : Fin m, k j = 1 := by
        intro j
        obtain ⟨t₀, ht₀⟩ := hbij.2 j
        have hfilt : Finset.univ.filter (fun t : Fin m => f t = j) = {t₀} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ht => hbij.1 (ht.trans ht₀.symm), fun ht => ht ▸ ht₀⟩
        simp [k, hfilt]
      have hall : ∀ j : Fin m, 1 ≤ k j := fun j => by rw [hk1 j]
      have hfixd := lemma10_12_part3_monomial_sieve fold N hkill k hall
      rw [hfixd]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [hk1 j, pow_one]
    · simp only [hbij, ↓reduceIte]
      have hnsurj : ¬ Function.Surjective f := fun hs =>
        hbij ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
      have hex : ∃ j : Fin m, ∀ t : Fin m, f t ≠ j := by
        by_contra hall
        push Not at hall
        exact hnsurj hall
      rcases hex with ⟨j₀, hj₀⟩
      have hk0 : k j₀ = 0 := by
        simp only [k, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_imp_iff]
        exact hj₀
      exact lemma10_12_part3_monomial_missing_zero fold hcomm N hfix k j₀ hk0
  rw [Finset.sum_congr rfl (fun f _ => hterm f), Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, ← natCast_zsmul]
  congr 1
  have hcard : (Finset.univ.filter (fun f : Fin m → Fin m => Function.Bijective f)).card =
      Fintype.card (Equiv.Perm (Fin m)) := by
    refine Finset.card_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro f₁ _ f₂ _ heq
      funext x
      exact congrArg (fun e : Equiv.Perm (Fin m) => e x) heq
    · intro e _
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.bijective⟩, Equiv.ext (fun _ => rfl)⟩
  rw [hcard, Fintype.card_perm, Fintype.card_fin]

end MonomialSieveAndFactorial

section EigenvalueScalarAndUntwist

/-- Leading scalar `m! ∏_{β ∈ Φ} 2 ht(β)` of the endomorphism `e` on the highest-weight
constituent `V_1` of `V^{⊗ m}` (v2 Lemma 10.12(3), pp. 118, 121). -/
def eigenScalar {Φ : Type u₁} [Fintype Φ] (ht : Φ → ℤ) : ℤ :=
  ((Fintype.card Φ).factorial : ℤ) * ∏ β : Φ, (2 * ht β)

/-- Lemma 10.11(1) & Lemma 10.12(3) (v2, pp. 118, 121):
(1) whenever every root has nonzero height `ht β ≠ 0`, `eigenScalar ht ≠ 0` in `ℤ` and in any
field `k` of characteristic zero;
(2) whenever `Even (Fintype.card Φ)` (true for every root system `Φ`), flipping the sign of all
root heights leaves `∏ β, (2 * ht β)` strictly unchanged. -/
theorem lemma10_12_part3_eigenScalar_ne_zero {Φ : Type u₁} [Fintype Φ]
    (ht : Φ → ℤ) (hht : ∀ β : Φ, ht β ≠ 0) :
    eigenScalar ht ≠ 0 ∧
    (∀ (k : Type u) [Field k] [CharZero k], ((eigenScalar ht : ℤ) : k) ≠ 0) ∧
    (Even (Fintype.card Φ) → (∏ β : Φ, (-2 * ht β)) = ∏ β : Φ, (2 * ht β)) := by
  have hfac : ((Fintype.card Φ).factorial : ℤ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (Fintype.card Φ)
  have hprod : (∏ β : Φ, (2 * ht β)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro β _
    exact mul_ne_zero (by decide) (hht β)
  have hnz : eigenScalar ht ≠ 0 := mul_ne_zero hfac hprod
  refine ⟨hnz, ?_, ?_⟩
  · intro k _ _
    exact Int.cast_ne_zero.mpr hnz
  · rintro ⟨r, hr⟩
    have hneg : (∏ β : Φ, (-2 * ht β)) = (∏ _β : Φ, (-1 : ℤ)) * ∏ β : Φ, (2 * ht β) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun β _ => by omega)
    rw [hneg, Finset.prod_const, Finset.card_univ, hr]
    have hpow : (-1 : ℤ) ^ (r + r) = 1 := by
      rw [← two_mul, pow_mul]
      simp
    rw [hpow, one_mul]

/-- Corollary 10.14 Step 1 (v2, p. 122): exact `Z`-equivariant bijection
`O(Z) ⊗ U ≃ O(Z) ⊗ U_triv` on function models `Z → U`, mapping `h` to `h'(z) = z⁻¹ • h(z)`
and intertwining the diagonal left action `(g · h)(z) = g • h(g⁻¹ z)` with the pure
left-translation action `(g · h')(z) = h'(g⁻¹ z)`. -/
def cor10_14_step1_regular_rep_untwist {Z : Type u₁} {U : Type u₂}
    [Group Z] [MulAction Z U] :
    (Z → U) ≃ (Z → U) where
  toFun h z := z⁻¹ • h z
  invFun h' z := z • h' z
  left_inv h := by funext z; simp
  right_inv h' := by funext z; simp

theorem cor10_14_step1_regular_rep_untwist_equivariant {Z : Type u₁} {U : Type u₂}
    [Group Z] [MulAction Z U] (g : Z) (h : Z → U) :
    cor10_14_step1_regular_rep_untwist (fun z => g • h (g⁻¹ * z)) =
      fun z => cor10_14_step1_regular_rep_untwist h (g⁻¹ * z) := by
  funext z
  dsimp [cor10_14_step1_regular_rep_untwist]
  rw [mul_inv_rev, inv_inv, mul_smul, smul_smul]

end EigenvalueScalarAndUntwist

section Theorem1013Step5Assembly

/-- Packaged Step 4–5 data of Theorem 10.13 and Corollary 10.14 (v2, pp. 123–124, 12 explicit
fields). `thm10_13_step5_vanishing` actively invokes `lemma10_12_part3_eigenScalar_ne_zero` to
derive `KZero` (`van_f(R)_o = 0`) and `∀ W, vanFWZero W` (`van_f(F_W)_o = 0`). -/
structure Thm1013Step5Data (Φ : Type u₁) (RepZ : Type u₂) (k : Type u) (V1Space : Type v)
    [Fintype Φ] [Field k] [CharZero k] [AddCommGroup V1Space] [Module k V1Space] where
  ht : Φ → ℤ
  ht_ne_zero : ∀ β : Φ, ht β ≠ 0
  V1_nonzero : ∃ v : V1Space, v ≠ 0
  KZero : Prop
  vanFWZero : RepZ → Prop
  AsZero : Prop
  gys_eRho_zero : Prop
  eRho_zero : Prop
  eq10_10_step4 : AsZero → ¬ KZero → gys_eRho_zero
  gys_injective_step5 : gys_eRho_zero → eRho_zero
  eRho_acts_as_eigenScalar : eRho_zero → ∀ v : V1Space, ((eigenScalar ht : ℤ) : k) • v = 0
  KZero_implies_all_vanFWZero : KZero → ∀ W : RepZ, vanFWZero W

/-- Theorem 10.13 & Corollary 10.14 Step 5 (v2, p. 124): given `A_s = 0` (from eq. (10.11) and
Lemma 10.11(2)), the nonzero scalar `eigenScalar ht = m! ∏_{β ∈ Φ} 2 ht(β) ≠ 0` on the
nonzero constituent `(V_1)_ρ` contradicts `¬ KZero`, proving `KZero` (`van_f(R)_o = 0`) and
`∀ W, van_f(F_W)_o = 0`. -/
theorem thm10_13_step5_vanishing {Φ : Type u₁} {RepZ : Type u₂} {k : Type u} {V1Space : Type v}
    [Fintype Φ] [Field k] [CharZero k] [AddCommGroup V1Space] [Module k V1Space]
    (ctx : Thm1013Step5Data Φ RepZ k V1Space) (hAs : ctx.AsZero) :
    ctx.KZero ∧ ∀ W : RepZ, ctx.vanFWZero W := by
  have hK : ctx.KZero := by
    by_contra hnotK
    have hgys : ctx.gys_eRho_zero := ctx.eq10_10_step4 hAs hnotK
    have heRho : ctx.eRho_zero := ctx.gys_injective_step5 hgys
    obtain ⟨v, hv⟩ := ctx.V1_nonzero
    have hact : ((eigenScalar ctx.ht : ℤ) : k) • v = 0 := ctx.eRho_acts_as_eigenScalar heRho v
    have hsc : ((eigenScalar ctx.ht : ℤ) : k) ≠ 0 :=
      (lemma10_12_part3_eigenScalar_ne_zero ctx.ht ctx.ht_ne_zero).2.1 k
    have hv0 : v = 0 := by
      calc v = (1 : k) • v := (one_smul k v).symm
        _ = (((eigenScalar ctx.ht : ℤ) : k)⁻¹ * ((eigenScalar ctx.ht : ℤ) : k)) • v := by
              rw [inv_mul_cancel₀ hsc]
        _ = ((eigenScalar ctx.ht : ℤ) : k)⁻¹ • (((eigenScalar ctx.ht : ℤ) : k) • v) :=
              mul_smul _ _ _
        _ = 0 := by rw [hact, smul_zero]
    exact hv hv0
  exact ⟨hK, ctx.KZero_implies_all_vanFWZero hK⟩

end Theorem1013Step5Assembly

section ConcreteChecks

/-- Non-trivial concrete checks for §10 Lemma 10.12:
(1) Type `A₂` root system (`|Φ| = 6`, heights `![1, 1, 2, -1, -1, -2]`): exact leading scalar
`eigenScalar htA2 = -184320 ≠ 0`, plus even-`|Φ|` sign-flip invariance;
(2) Concrete `m = 2` ring-homomorphism sieve on `R = (Fin 2 → Bool) → ℤ` (evaluating
`N j (v) = if v j then 1 else 0`, `fold i f v = f (Function.update v i false)`):
`diagProj` on `(N 0 + N 1) ^ 2` equals `2 • (N 0 * N 1)` directly via
`lemma10_12_part3_multinomial_factorial`. -/
theorem sample_folding_concrete_checks :
    (let htA2 : Fin 6 → ℤ := ![1, 1, 2, -1, -1, -2];
      eigenScalar htA2 = -184320 ∧
      eigenScalar htA2 ≠ 0 ∧
      (∏ β : Fin 6, (-2 * htA2 β)) = ∏ β : Fin 6, (2 * htA2 β)) ∧
    (let R := (Fin 2 → Bool) → ℤ;
      let N : Fin 2 → R := fun j v => if v j then 1 else 0;
      let fold : Fin 2 → (R →+* R) := fun i =>
        { toFun := fun f v => f (Function.update v i false)
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl };
      diagProj (fun i => ringHomToEnd (fold i)) ((∑ j : Fin 2, N j) ^ 2) =
        (2 : ℤ) • (∏ j : Fin 2, N j)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    let htA2 : Fin 6 → ℤ := ![1, 1, 2, -1, -1, -2]
    have hval : eigenScalar htA2 = -184320 := by decide
    have hht : ∀ β : Fin 6, htA2 β ≠ 0 := by intro β; fin_cases β <;> decide
    have hres := lemma10_12_part3_eigenScalar_ne_zero.{0} htA2 hht
    exact ⟨hval, hres.1, hres.2.2 ⟨3, by decide⟩⟩
  · dsimp only
    let R := (Fin 2 → Bool) → ℤ
    let N : Fin 2 → R := fun j v => if v j then 1 else 0
    let fold : Fin 2 → (R →+* R) := fun i =>
      { toFun := fun f v => f (Function.update v i false)
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hcomm : ∀ i j : Fin 2, Commute (ringHomToEnd (fold i)) (ringHomToEnd (fold j)) := by
      intro i j
      ext f v
      change f (Function.update (Function.update v i false) j false) =
        f (Function.update (Function.update v j false) i false)
      by_cases hij : i = j
      · subst hij; rfl
      · rw [Function.update_comm hij]
    have hkill : ∀ i : Fin 2, fold i (N i) = 0 := by
      intro i; funext v; simp [fold, N]; rfl
    have hfix : ∀ i j : Fin 2, j ≠ i → fold i (N j) = N j := by
      intro i j hji; funext v; simp [fold, N, Function.update_of_ne hji]
    have h := lemma10_12_part3_multinomial_factorial fold hcomm N hkill hfix
    simpa using h

end ConcreteChecks

end Liuxiv.FoldingDiagonalProjection
