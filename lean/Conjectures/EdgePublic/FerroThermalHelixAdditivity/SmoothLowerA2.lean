import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.Bridge

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroPermCmp

/-!
Window lower bound Case A, Part 2: complex spin-ladder operators (`LpC`, `LmC`, `TC`,
`ZC`, `UC`, `twistC`), exact commutator `TC LmC^h`, top-chain norm formula, `(Ex6)`
estimate, and exact average twist energy bound `twistC_energy_avg`,
following Chapter 30 §2 of LUOLINGc325/EDGE-Public
papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section LowerA2

abbrev CState (l : ℕ) := Config (torus l) → ℂ

noncomputable def cdot {l : ℕ} (ψ φ : CState l) : ℂ :=
  ∑ A : Config (torus l), star (ψ A) * φ A

noncomputable def cnormSq {l : ℕ} (ψ : CState l) : ℝ :=
  ∑ A : Config (torus l), ‖ψ A‖ ^ 2

lemma cdot_self_eq {l : ℕ} (ψ : CState l) : cdot ψ ψ = (cnormSq ψ : ℂ) := by
  unfold cdot cnormSq; push_cast
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma cdot_symm {l : ℕ} (ψ φ : CState l) : star (cdot ψ φ) = cdot φ ψ := by
  unfold cdot; simp [star_sum, mul_comm]

lemma cnormSq_nonneg {l : ℕ} (ψ : CState l) : 0 ≤ cnormSq ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma cnormSq_add_le {l : ℕ} (ψ φ : CState l) :
    cnormSq (ψ + φ) ≤ 2 * cnormSq ψ + 2 * cnormSq φ := by
  unfold cnormSq
  calc ∑ A, ‖ψ A + φ A‖ ^ 2
      ≤ ∑ A, (2 * ‖ψ A‖ ^ 2 + 2 * ‖φ A‖ ^ 2) := Finset.sum_le_sum fun A _ => by
          have h := norm_add_le (ψ A) (φ A)
          nlinarith [sq_nonneg (‖ψ A‖ - ‖φ A‖), norm_nonneg (ψ A), norm_nonneg (φ A), norm_nonneg (ψ A + φ A)]
    _ = 2 * ∑ A, ‖ψ A‖ ^ 2 + 2 * ∑ A, ‖φ A‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma cnormSq_sub_le {l : ℕ} (ψ φ : CState l) :
    cnormSq (ψ - φ) ≤ 2 * cnormSq ψ + 2 * cnormSq φ := by
  simpa [sub_eq_add_neg, cnormSq] using cnormSq_add_le ψ (-φ)

lemma cnormSq_smul {l : ℕ} (a : ℂ) (ψ : CState l) :
    cnormSq (a • ψ) = ‖a‖ ^ 2 * cnormSq ψ := by
  unfold cnormSq; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- Raising operator `L_+`: removes a particle (`|A| = p+1 ↦ |A| = p`). -/
noncomputable def LpC {l : ℕ} (ψ : CState l) : CState l :=
  fun A => ∑ x : X (torus l), if x ∈ A then 0 else ψ (insert x A)

/-- Lowering operator `L_-`: adds a particle (`|A| = p ↦ |A| = p+1`). -/
noncomputable def LmC {l : ℕ} (ψ : CState l) : CState l :=
  fun A => ∑ x ∈ A, ψ (A.erase x)

/-- Weighted raising `T ω = ∑ ω_x S_x^+`. -/
noncomputable def TC {l : ℕ} (ω : X (torus l) → ℂ) (ψ : CState l) : CState l :=
  fun A => ∑ x : X (torus l), if x ∈ A then 0 else ω x * ψ (insert x A)

/-- Weighted `Z ω = (1/2) ∑ ω_x (1 - 2 n_x)`. -/
noncomputable def ZC {l : ℕ} (ω : X (torus l) → ℂ) (ψ : CState l) : CState l :=
  fun A => ((∑ x : X (torus l), ω x * (if x ∈ A then (-1 : ℂ) else 1)) / 2) * ψ A

/-- Weighted lowering `U ω = ∑ ω_x S_x^-`. -/
noncomputable def UC {l : ℕ} (ω : X (torus l) → ℂ) (ψ : CState l) : CState l :=
  fun A => ∑ x ∈ A, ω x * ψ (A.erase x)

/-- Gauge twist `U_ω ψ A = (∏_{x ∈ A} ω x) * ψ A`. -/
noncomputable def twistC {l : ℕ} (ω : X (torus l) → ℂ) (ψ : CState l) : CState l :=
  fun A => (∏ x ∈ A, ω x) * ψ A

/-- Complex energy quadratic form `⟨ψ, H ψ⟩`. -/
noncomputable def hFormC {l : ℕ} (ψ : CState l) : ℝ :=
  (1 / 4 : ℝ) * ∑ e : E (torus l), ∑ A : Config (torus l), ‖ψ (exchange e A) - ψ A‖ ^ 2

lemma LpC_eq_TC_one {l : ℕ} (ψ : CState l) : LpC ψ = TC (fun _ => 1) ψ := by
  funext A; unfold LpC TC; simp

lemma LmC_eq_UC_one {l : ℕ} (ψ : CState l) : LmC ψ = UC (fun _ => 1) ψ := by
  funext A; unfold LmC UC; simp

lemma cdot_TC_UC {l : ℕ} (ω : X (torus l) → ℂ) (ψ φ : CState l) :
    cdot (TC (fun x => star (ω x)) ψ) φ = cdot ψ (UC ω φ) := by
  unfold cdot TC UC
  calc ∑ A, star (∑ x, if x ∈ A then 0 else star (ω x) * ψ (insert x A)) * φ A
      = ∑ A, ∑ x, if x ∉ A then ω x * star (ψ (insert x A)) * φ A else 0 :=
          Finset.sum_congr rfl fun A _ => by
            rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
            by_cases h : x ∈ A <;> simp [h]
    _ = ∑ x, ∑ A ∈ Finset.univ.filter (fun A => x ∉ A), ω x * star (ψ (insert x A)) * φ A := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
    _ = ∑ x, ∑ B ∈ Finset.univ.filter (fun B => x ∈ B), ω x * star (ψ B) * φ (B.erase x) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_bij (fun A _ => insert x A)
            (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x A⟩)
            (fun A1 h1 A2 h2 he => by
              have := congrArg (fun S => S.erase x) he
              rwa [Finset.erase_insert (Finset.mem_filter.mp h1).2,
                Finset.erase_insert (Finset.mem_filter.mp h2).2] at this)
            (fun B hB => ⟨B.erase x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase x B⟩,
              Finset.insert_erase (Finset.mem_filter.mp hB).2⟩)
            (fun A hA => by rw [Finset.erase_insert (Finset.mem_filter.mp hA).2])
    _ = ∑ B, ∑ x ∈ B, star (ψ B) * (ω x * φ (B.erase x)) := by
          simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [← Finset.sum_filter]; simp_rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ B, star (ψ B) * ∑ x ∈ B, ω x * φ (B.erase x) :=
          Finset.sum_congr rfl fun B _ => (Finset.mul_sum _ _ _).symm

lemma cdot_LpC_LmC {l : ℕ} (ψ φ : CState l) : cdot (LpC ψ) φ = cdot ψ (LmC φ) := by
  simpa [LpC_eq_TC_one, LmC_eq_UC_one] using cdot_TC_UC (fun _ => 1) ψ φ

lemma cdot_LmC_LpC {l : ℕ} (φ ψ : CState l) : cdot (LmC φ) ψ = cdot φ (LpC ψ) := by
  have h := congrArg star (cdot_LpC_LmC ψ φ)
  rw [cdot_symm, cdot_symm] at h; exact h.symm

lemma LpC_twistC {l : ℕ} (ω : X (torus l) → ℂ) (ψ : CState l) :
    LpC (twistC ω ψ) = twistC ω (TC ω ψ) := by
  funext A; unfold LpC twistC TC
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ A
  · simp [h]
  · simp only [h, ite_false, Finset.prod_insert h]; ring

lemma LmC_add {l : ℕ} (u v : CState l) : LmC (u + v) = LmC u + LmC v :=
  funext fun _ => by unfold LmC; simp [Finset.sum_add_distrib]

lemma LmC_sub {l : ℕ} (u v : CState l) : LmC (u - v) = LmC u - LmC v :=
  funext fun _ => by unfold LmC; simp [Finset.sum_sub_distrib]

lemma LmC_smul {l : ℕ} (a : ℂ) (u : CState l) : LmC (a • u) = a • LmC u :=
  funext fun _ => by unfold LmC; simp [Finset.mul_sum]

lemma LmC_zero {l : ℕ} : LmC (0 : CState l) = 0 :=
  funext fun _ => by unfold LmC; simp

lemma LmC_pow_add {l : ℕ} (k : ℕ) (u v : CState l) : LmC^[k] (u + v) = LmC^[k] u + LmC^[k] v := by
  induction k with
  | zero => simp
  | succ k' ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, LmC_add]

lemma LmC_pow_sub {l : ℕ} (k : ℕ) (u v : CState l) : LmC^[k] (u - v) = LmC^[k] u - LmC^[k] v := by
  induction k with
  | zero => simp
  | succ k' ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, LmC_sub]

lemma LmC_pow_smul {l : ℕ} (k : ℕ) (a : ℂ) (u : CState l) : LmC^[k] (a • u) = a • LmC^[k] u := by
  induction k with
  | zero => simp
  | succ k' ih => rw [Function.iterate_succ_apply', ih, LmC_smul, Function.iterate_succ_apply']

lemma TC_LmC_comm {l : ℕ} (ω : X (torus l) → ℂ) (ψ : CState l) :
    TC ω (LmC ψ) = LmC (TC ω ψ) + (2 : ℂ) • ZC ω ψ := by
  funext A; unfold TC LmC ZC
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hL : ∑ x : X (torus l), (if x ∈ A then 0 else ω x * ∑ y ∈ insert x A, ψ ((insert x A).erase y)) =
      (∑ x : X (torus l), if x ∈ A then 0 else ω x * ψ A) +
      (∑ x : X (torus l), ∑ y ∈ A, if x ∈ A then 0 else ω x * ψ (insert x (A.erase y))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A
    · simp [hx]
    · simp only [hx, ite_false, Finset.sum_insert hx, Finset.erase_insert hx, mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.erase_insert_of_ne (by intro e; exact hx (e ▸ hy))]
  have hR : ∑ y ∈ A, ∑ x : X (torus l), (if x ∈ A.erase y then 0 else ω x * ψ (insert x (A.erase y))) =
      (∑ y ∈ A, ω y * ψ A) +
      (∑ y ∈ A, ∑ x : X (torus l), if x ∈ A then 0 else ω x * ψ (insert x (A.erase y))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
    simp only [Finset.notMem_erase, ite_false, Finset.insert_erase hy, hy, ite_true, zero_add]
    rw [← Finset.add_sum_erase Finset.univ (fun x => if x ∈ A then 0 else ω x * ψ (insert x (A.erase y))) (Finset.mem_univ y)]
    simp only [hy, ite_true, zero_add]
    refine congrArg (ω y * ψ A + ·) (Finset.sum_congr rfl fun x hx => ?_)
    have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
    simp only [show x ∈ A.erase y ↔ x ∈ A by simp [hxy]]
  have hZ : 2 * ((∑ x : X (torus l), ω x * (if x ∈ A then (-1 : ℂ) else 1)) / 2 * ψ A) =
      (∑ x : X (torus l), if x ∈ A then 0 else ω x * ψ A) - ∑ y ∈ A, ω y * ψ A := by
    rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), Finset.sum_mul]
    rw [← Finset.sum_add_sum_compl A (fun x => ω x * (if x ∈ A then (-1 : ℂ) else 1) * ψ A)]
    have h1 : ∑ x ∈ A, ω x * (if x ∈ A then (-1 : ℂ) else 1) * ψ A = -∑ y ∈ A, ω y * ψ A := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y hy => by simp [hy]
    have h2 : ∑ x ∈ Aᶜ, ω x * (if x ∈ A then (-1 : ℂ) else 1) * ψ A =
        ∑ x : X (torus l), if x ∈ A then 0 else ω x * ψ A := by
      rw [show (∑ x : X (torus l), if x ∈ A then 0 else ω x * ψ A) =
          ∑ x ∈ Aᶜ, ω x * ψ A by
        rw [show Aᶜ = Finset.univ.filter (fun x => x ∉ A) by ext x; simp, Finset.sum_filter]
        exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ A <;> simp [hx]]
      exact Finset.sum_congr rfl fun x hx => by simp [Finset.mem_compl.mp hx]
    rw [h1, h2]; ring
  rw [hL, hR, Finset.sum_comm]; linear_combination -hZ

lemma ZC_LmC_comm {l : ℕ} (ω : X (torus l) → ℂ) (ψ : CState l) :
    ZC ω (LmC ψ) = LmC (ZC ω ψ) - UC ω ψ := by
  funext A; unfold ZC LmC UC
  simp only [Pi.sub_apply]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hdiff : ∑ x : X (torus l), ω x * (if x ∈ A then (-1 : ℂ) else 1) -
      ∑ x : X (torus l), ω x * (if x ∈ A.erase y then (-1 : ℂ) else 1) = -2 * ω y := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single y (fun x _ hxy => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · simp [show x ∈ A.erase y ↔ x ∈ A by simp [hxy]]
    · simp [hy]; ring
  linear_combination (ψ (A.erase y) / 2) * hdiff

lemma UC_LmC_comm {l : ℕ} (ω : X (torus l) → ℂ) (ψ : CState l) :
    UC ω (LmC ψ) = LmC (UC ω ψ) := by
  funext A; unfold UC LmC
  have h1 : ∀ y ∈ A, ω y * ∑ x ∈ A.erase y, ψ ((A.erase y).erase x) =
      ∑ x ∈ A, if x = y then 0 else ω y * ψ ((A.erase y).erase x) := fun y _ => by
    rw [Finset.mul_sum, show (∑ x ∈ A, if x = y then 0 else ω y * ψ ((A.erase y).erase x)) =
        ∑ x ∈ A.filter (fun x => x ≠ y), ω y * ψ ((A.erase y).erase x) by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ => by by_cases h : x = y <;> simp [h]]
    exact Finset.sum_congr (by ext x; simp [and_comm]) fun _ _ => rfl
  have h2 : ∀ x ∈ A, ∑ y ∈ A.erase x, ω y * ψ ((A.erase x).erase y) =
      ∑ y ∈ A, if x = y then 0 else ω y * ψ ((A.erase y).erase x) := fun x _ => by
    rw [show (∑ y ∈ A, if x = y then 0 else ω y * ψ ((A.erase y).erase x)) =
        ∑ y ∈ A.filter (fun y => x ≠ y), ω y * ψ ((A.erase y).erase x) by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun y _ => by by_cases h : x = y <;> simp [h]]
    refine Finset.sum_congr (by ext y; simp only [Finset.mem_erase, Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, Ne.symm h1⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h2, h1⟩⟩) fun y _ => ?_
    rw [Finset.erase_right_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

lemma UC_LmC_pow {l : ℕ} (ω : X (torus l) → ℂ) (k : ℕ) (ψ : CState l) :
    UC ω (LmC^[k] ψ) = LmC^[k] (UC ω ψ) := by
  induction k with
  | zero => simp
  | succ k' ih => rw [Function.iterate_succ_apply', UC_LmC_comm, ih, Function.iterate_succ_apply']

/-- Exact commutator `T Lm^h = Lm^h T + 2 h Lm^{h-1} Z - h (h - 1) Lm^{h-2} U`. -/
lemma TC_LmC_pow {l : ℕ} (ω : X (torus l) → ℂ) (h : ℕ) (ψ : CState l) :
    TC ω (LmC^[h] ψ) =
      LmC^[h] (TC ω ψ) +
      ((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] (ZC ω ψ)) -
      ((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] (UC ω ψ)) := by
  have hZC_pow : ∀ k (u : CState l),
      ZC ω (LmC^[k] u) = LmC^[k] (ZC ω u) - (k : ℂ) • (if k = 0 then 0 else LmC^[k - 1] (UC ω u)) := by
    intro k u; induction k with
    | zero => simp
    | succ k' ih =>
      rw [Function.iterate_succ_apply', ZC_LmC_comm, ih, LmC_sub, LmC_smul, UC_LmC_pow]
      cases k' with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        funext A; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]; ring
  induction h with
  | zero => simp
  | succ h' ih =>
    rw [Function.iterate_succ_apply', TC_LmC_comm, ih, LmC_sub, LmC_add, LmC_smul, LmC_smul, hZC_pow]
    cases h' with
    | zero => simp
    | succ m =>
      cases m with
      | zero =>
        simp only [Nat.succ_ne_zero, ite_false, show (1 : ℕ) < 2 by decide, ite_true,
          show ¬(2 < 2) by decide, Nat.add_sub_cancel, show (2 : ℕ) - 2 = 0 by decide,
          Function.iterate_zero_apply]
        funext A; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Function.iterate_succ_apply', Function.iterate_zero_apply]; push_cast; ring
      | succ r =>
        simp only [Nat.succ_ne_zero, ite_false, show ¬(r + 2 < 2) by omega,
          show ¬(r + 3 < 2) by omega, Nat.add_sub_cancel,
          show r + 2 - 2 = r by omega, show r + 3 - 2 = r + 1 by omega,
          show r + 2 - 1 = r + 1 by omega]
        funext A; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Function.iterate_succ_apply']
        push_cast; ring

lemma TC_UC_comm_id {l p : ℕ} (ω : X (torus l) → ℂ) (hω : ∀ x, ‖ω x‖ = 1)
    {φ : CState l} (hsupp : ∀ A, A.card ≠ p → φ A = 0) :
    cnormSq (UC ω φ) = cnormSq (TC (fun x => star (ω x)) φ) + ((V (torus l) : ℝ) - 2 * p) * cnormSq φ := by
  have hcomm : TC (fun x => star (ω x)) (UC ω φ) =
      UC ω (TC (fun x => star (ω x)) φ) + (((V (torus l) : ℝ) - 2 * p : ℝ) : ℂ) • φ := by
    funext A; unfold TC UC
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hcard : A.card = p
    · have hL : ∑ x : X (torus l), (if x ∈ A then 0 else star (ω x) * ∑ y ∈ insert x A, ω y * φ ((insert x A).erase y)) =
          (∑ x : X (torus l), if x ∈ A then 0 else φ A) +
          ∑ x : X (torus l), ∑ y ∈ A, if x ∈ A then 0 else star (ω x) * ω y * φ (insert x (A.erase y)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ A
        · simp [hx]
        · simp only [hx, ite_false, Finset.sum_insert hx, Finset.erase_insert hx, mul_add, Finset.mul_sum]
          have h1 : star (ω x) * (ω x * φ A) = φ A := by
            rw [← mul_assoc, Complex.star_def, Complex.conj_mul', hω x]; simp
          rw [h1]; congr 1; refine Finset.sum_congr rfl fun y hy => ?_
          rw [Finset.erase_insert_of_ne (by intro e; exact hx (e ▸ hy))]; ring
      have hR : ∑ y ∈ A, ω y * ∑ x : X (torus l), (if x ∈ A.erase y then 0 else star (ω x) * φ (insert x (A.erase y))) =
          (∑ _y ∈ A, φ A) +
          ∑ y ∈ A, ∑ x : X (torus l), if x ∈ A then 0 else star (ω x) * ω y * φ (insert x (A.erase y)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y hy => ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
        simp only [Finset.notMem_erase, ite_false, Finset.insert_erase hy, hy, ite_true, zero_add, mul_add, Finset.mul_sum]
        have h1 : ω y * (star (ω y) * φ A) = φ A := by
          rw [← mul_assoc, Complex.star_def, Complex.mul_conj', hω y]; simp
        rw [h1]
        rw [← Finset.add_sum_erase Finset.univ (fun x => if x ∈ A then 0 else star (ω x) * ω y * φ (insert x (A.erase y))) (Finset.mem_univ y)]
        simp only [hy, ite_true, zero_add]
        refine congrArg (φ A + ·) (Finset.sum_congr rfl fun x hx => ?_)
        have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
        simp only [show x ∈ A.erase y ↔ x ∈ A by simp [hxy]]; split_ifs <;> ring
      have hcnt : (∑ x : X (torus l), if x ∈ A then (0 : ℂ) else φ A) - ∑ _y ∈ A, φ A =
          (((V (torus l) : ℝ) - 2 * p : ℝ) : ℂ) * φ A := by
        rw [show (∑ x : X (torus l), if x ∈ A then (0 : ℂ) else φ A) =
            ∑ _x ∈ Finset.univ.filter (fun x : X (torus l) => x ∉ A), φ A by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ A <;> simp [hx],
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hfc : (Finset.univ.filter fun x : X (torus l) => x ∉ A).card = V (torus l) - p := by
          rw [show (Finset.univ.filter fun x : X (torus l) => x ∉ A) = Aᶜ by ext; simp,
            Finset.card_compl, hcard, card_X]
        have hple : p ≤ V (torus l) := by
          have := Finset.card_le_univ A; rwa [hcard, card_X] at this
        rw [hfc, hcard, Nat.cast_sub hple]; push_cast; ring
      rw [hL, hR, Finset.sum_comm]; linear_combination hcnt
    · have h0 : φ A = 0 := hsupp A hcard
      have hL0 : ∑ x : X (torus l), (if x ∈ A then (0 : ℂ) else star (ω x) * ∑ y ∈ insert x A, ω y * φ ((insert x A).erase y)) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          by_cases hx : x ∈ A
          · simp [hx]
          · simp only [hx, ite_false]; rw [Finset.sum_eq_zero fun y hy => by
              rw [hsupp _ (by rw [Finset.card_erase_of_mem hy, Finset.card_insert_of_notMem hx]; omega), mul_zero], mul_zero]
      have hR0 : ∑ y ∈ A, ω y * ∑ x : X (torus l), (if x ∈ A.erase y then 0 else star (ω x) * φ (insert x (A.erase y))) = 0 :=
        Finset.sum_eq_zero fun y hy => by
          rw [Finset.sum_eq_zero fun x _ => by
            by_cases hx : x ∈ A.erase y
            · simp [hx]
            · simp only [hx, ite_false, hsupp _ (by
                rw [Finset.card_insert_of_notMem hx, Finset.card_erase_of_mem hy]
                have := Finset.card_pos.mpr ⟨y, hy⟩; omega), mul_zero], mul_zero]
      rw [hL0, hR0, h0]; simp
  have h1 : cdot (UC ω φ) (UC ω φ) = cdot φ (TC (fun x => star (ω x)) (UC ω φ)) := by
    have := cdot_TC_UC ω (UC ω φ) φ
    have h2 := congrArg star this
    rw [cdot_symm, cdot_symm] at h2; exact h2.symm
  rw [hcomm] at h1
  have h2 : cdot φ (UC ω (TC (fun x => star (ω x)) φ) + (((V (torus l) : ℝ) - 2 * p : ℝ) : ℂ) • φ) =
      cdot (TC (fun x => star (ω x)) φ) (TC (fun x => star (ω x)) φ) +
      (((V (torus l) : ℝ) - 2 * p : ℝ) : ℂ) * cdot φ φ := by
    rw [show cdot φ (UC ω (TC (fun x => star (ω x)) φ) + (((V (torus l) : ℝ) - 2 * p : ℝ) : ℂ) • φ) =
        cdot φ (UC ω (TC (fun x => star (ω x)) φ)) + (((V (torus l) : ℝ) - 2 * p : ℝ) : ℂ) * cdot φ φ by
      unfold cdot; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [← cdot_TC_UC]
  rw [h2, cdot_self_eq, cdot_self_eq, cdot_self_eq] at h1
  exact_mod_cast h1

lemma LpC_LmC_comm_sec {l p : ℕ} (ψ : CState l) (hsupp : ∀ A, A.card ≠ p → ψ A = 0) :
    LpC (LmC ψ) = (if p = 0 then 0 else LmC (LpC ψ)) + (((V (torus l) : ℝ) - 2 * p : ℝ) : ℂ) • ψ := by
  funext A; unfold LpC LmC
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hcard : A.card = p
  · have hL : ∑ x : X (torus l), (if x ∈ A then (0 : ℂ) else ∑ y ∈ insert x A, ψ ((insert x A).erase y)) =
        (((V (torus l) : ℝ) - p : ℝ) : ℂ) * ψ A +
        ∑ x : X (torus l), ∑ y ∈ A, if x ∈ A then 0 else ψ (insert x (A.erase y)) := by
      have h1 : (∑ x : X (torus l), if x ∈ A then (0 : ℂ) else ψ A) = (((V (torus l) : ℝ) - p : ℝ) : ℂ) * ψ A := by
        rw [show (∑ x : X (torus l), if x ∈ A then (0 : ℂ) else ψ A) =
            ∑ _x ∈ Finset.univ.filter (fun x : X (torus l) => x ∉ A), ψ A by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ A <;> simp [hx],
          Finset.sum_const, nsmul_eq_mul]; congr 1
        have hfc : (Finset.univ.filter fun x : X (torus l) => x ∉ A).card = V (torus l) - p := by
          rw [show (Finset.univ.filter fun x : X (torus l) => x ∉ A) = Aᶜ by ext; simp, Finset.card_compl, hcard, card_X]
        have hple : p ≤ V (torus l) := by have := Finset.card_le_univ A; rwa [hcard, card_X] at this
        rw [hfc, Nat.cast_sub hple]; push_cast; rfl
      rw [← h1, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A
      · simp [hx]
      · simp only [hx, ite_false, Finset.sum_insert hx, Finset.erase_insert hx]
        congr 1; exact Finset.sum_congr rfl fun y hy => by
          rw [show (insert x A).erase y = insert x (A.erase y) from Finset.erase_insert_of_ne (fun e => hx (e ▸ hy))]
    have hR : (if p = 0 then 0 else ∑ y ∈ A, ∑ x : X (torus l),
          if x ∈ A.erase y then 0 else ψ (insert x (A.erase y))) =
        (p : ℂ) * ψ A + ∑ y ∈ A, ∑ x : X (torus l), if x ∈ A then 0 else ψ (insert x (A.erase y)) := by
      by_cases hp0 : p = 0
      · subst hp0; simp [Finset.card_eq_zero.mp hcard]
      · rw [ite_eq_right hp0]
        rw [show (p : ℂ) * ψ A = ∑ _y ∈ A, ψ A by simp [hcard], ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
        simp only [Finset.notMem_erase, ite_false, Finset.insert_erase hy, hy, ite_true, zero_add]
        rw [← Finset.add_sum_erase Finset.univ (fun x => if x ∈ A then 0 else ψ (insert x (A.erase y))) (Finset.mem_univ y)]
        simp only [hy, ite_true, zero_add]
        refine congrArg (ψ A + ·) (Finset.sum_congr rfl fun x hx => ?_)
        simp only [show x ∈ A.erase y ↔ x ∈ A by simp [(Finset.mem_erase.mp hx).1]]
    have hif_apply : (if p = 0 then (0 : CState l) else fun A => ∑ y ∈ A, ∑ x : X (torus l),
          if x ∈ A.erase y then 0 else ψ (insert x (A.erase y))) A =
        (if p = 0 then 0 else ∑ y ∈ A, ∑ x : X (torus l),
          if x ∈ A.erase y then 0 else ψ (insert x (A.erase y))) := by
      by_cases hp0 : p = 0 <;> simp [hp0]
    rw [hL, hif_apply, hR, Finset.sum_comm]; push_cast; ring
  · have hL0 : ∑ x : X (torus l), (if x ∈ A then (0 : ℂ) else ∑ y ∈ insert x A, ψ ((insert x A).erase y)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        by_cases hx : x ∈ A
        · simp [hx]
        · simp only [hx, ite_false]; exact Finset.sum_eq_zero fun y hy => hsupp _ (by
            rw [Finset.card_erase_of_mem hy, Finset.card_insert_of_notMem hx]; omega)
    have hR0 : (if p = 0 then 0 else ∑ y ∈ A, ∑ x : X (torus l),
          if x ∈ A.erase y then 0 else ψ (insert x (A.erase y))) = 0 := by
      by_cases hp0 : p = 0
      · simp [hp0]
      · rw [ite_eq_right hp0]; exact Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun x _ => by
          by_cases hx : x ∈ A.erase y
          · simp [hx]
          · simp only [hx, ite_false]; exact hsupp _ (by
              rw [Finset.card_insert_of_notMem hx, Finset.card_erase_of_mem hy]
              have := Finset.card_pos.mpr ⟨y, hy⟩; omega)
    have hif_apply : (if p = 0 then (0 : CState l) else fun A => ∑ y ∈ A, ∑ x : X (torus l),
          if x ∈ A.erase y then 0 else ψ (insert x (A.erase y))) A =
        (if p = 0 then 0 else ∑ y ∈ A, ∑ x : X (torus l),
          if x ∈ A.erase y then 0 else ψ (insert x (A.erase y))) := by
      by_cases hp0 : p = 0 <;> simp [hp0]
    rw [hL0, hif_apply, hR0, hsupp A hcard]; simp

lemma LmC_supp {l p : ℕ} {ψ : CState l} (hsupp : ∀ A, A.card ≠ p → ψ A = 0) :
    ∀ A, A.card ≠ p + 1 → LmC ψ A = 0 := fun A hA =>
  Finset.sum_eq_zero fun x hx => hsupp _ (by
    rw [Finset.card_erase_of_mem hx]; have := Finset.card_pos.mpr ⟨x, hx⟩; omega)

lemma LmC_pow_supp {l p r : ℕ} {ψ : CState l} (hsupp : ∀ A, A.card ≠ p → ψ A = 0) :
    ∀ A, A.card ≠ p + r → LmC^[r] ψ A = 0 := by
  induction r with
  | zero => simpa using hsupp
  | succ r' ih => rw [Function.iterate_succ_apply']; exact LmC_supp ih

lemma TC_supp {l p : ℕ} (ω : X (torus l) → ℂ) {ψ : CState l} (hsupp : ∀ A, A.card ≠ p → ψ A = 0) :
    ∀ A, A.card ≠ p - 1 → TC ω ψ A = 0 := fun A hA =>
  Finset.sum_eq_zero fun x _ => by
    by_cases hx : x ∈ A
    · simp [hx]
    · simp only [hx, ite_false, hsupp _ (by rw [Finset.card_insert_of_notMem hx]; omega), mul_zero]

lemma ZC_supp {l p : ℕ} (ω : X (torus l) → ℂ) {ψ : CState l} (hsupp : ∀ A, A.card ≠ p → ψ A = 0) :
    ∀ A, A.card ≠ p → ZC ω ψ A = 0 := fun A hA => by unfold ZC; rw [hsupp A hA, mul_zero]

lemma UC_supp {l p : ℕ} (ω : X (torus l) → ℂ) {ψ : CState l} (hsupp : ∀ A, A.card ≠ p → ψ A = 0) :
    ∀ A, A.card ≠ p + 1 → UC ω ψ A = 0 := fun A hA =>
  Finset.sum_eq_zero fun x hx => by
    rw [hsupp _ (by rw [Finset.card_erase_of_mem hx]; have := Finset.card_pos.mpr ⟨x, hx⟩; omega), mul_zero]

lemma LpC_LmC_pow_top {l p r : ℕ} {φ : CState l}
    (hsupp : ∀ A, A.card ≠ p → φ A = 0) (htop : LpC φ = 0) :
    LpC (LmC^[r] φ) =
      ((r : ℝ) * ((V (torus l) : ℝ) - 2 * p - (r - 1 : ℕ)) : ℂ) •
        (if r = 0 then 0 else LmC^[r - 1] φ) := by
  induction r with
  | zero => simpa using htop
  | succ r' ih =>
    rw [Function.iterate_succ_apply', LpC_LmC_comm_sec _ (LmC_pow_supp hsupp), ih]
    cases r' with
    | zero => simp [LmC_zero]
    | succ m =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, LmC_smul,
        Nat.add_eq_zero_iff, and_false]
      funext A
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.iterate_succ_apply']
      push_cast; ring

noncomputable def chainNormSq (N p r : ℕ) : ℝ :=
  ∏ j ∈ Finset.range r, ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * p - j)

lemma chainNormSq_pos {N p r : ℕ} (hr : 2 * p + r ≤ N) : 0 < chainNormSq N p r :=
  Finset.prod_pos fun j hj => by
    rw [Finset.mem_range] at hj
    have : (2 * p + j : ℝ) < N := by exact_mod_cast (by omega : 2 * p + j < N)
    exact mul_pos (by positivity) (by linarith)

lemma cnormSq_LmC_pow {l p r : ℕ} {φ : CState l}
    (hsupp : ∀ A, A.card ≠ p → φ A = 0) (htop : LpC φ = 0) :
    cnormSq (LmC^[r] φ) = chainNormSq (V (torus l)) p r * cnormSq φ := by
  induction r with
  | zero => simp [chainNormSq]
  | succ r' ih =>
    have h1 : cdot (LmC^[r' + 1] φ) (LmC^[r' + 1] φ) =
        ((((r' + 1 : ℕ) : ℝ) * ((V (torus l) : ℝ) - 2 * p - (r' : ℕ)) : ℝ) : ℂ) *
          cdot (LmC^[r'] φ) (LmC^[r'] φ) := by
      rw [Function.iterate_succ_apply', cdot_LmC_LpC, ← Function.iterate_succ_apply' LmC r' φ,
        LpC_LmC_pow_top hsupp htop]
      simp only [Nat.succ_ne_zero, ite_false]
      unfold cdot; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [cdot_self_eq, cdot_self_eq] at h1
    have hr' : cnormSq (LmC^[r' + 1] φ) =
        ((r' + 1 : ℕ) : ℝ) * ((V (torus l) : ℝ) - 2 * p - (r' : ℕ)) * cnormSq (LmC^[r'] φ) := by
      have : (cnormSq (LmC^[r' + 1] φ) : ℂ) =
          ((((r' + 1 : ℕ) : ℝ) * ((V (torus l) : ℝ) - 2 * p - (r' : ℕ)) * cnormSq (LmC^[r'] φ) : ℝ) : ℂ) := by
        rw [h1]; push_cast; ring
      exact_mod_cast this
    rw [hr', ih, show chainNormSq (V (torus l)) p (r' + 1) =
        chainNormSq (V (torus l)) p r' * (((r' + 1 : ℕ) : ℝ) * ((V (torus l) : ℝ) - 2 * p - (r' : ℕ))) from
      Finset.prod_range_succ _ r']; ring

private lemma LpC_TC_comm {l : ℕ} (ω : X (torus l) → ℂ) (u : CState l) :
    LpC (TC ω u) = TC ω (LpC u) := funext fun A => by
  unfold LpC TC
  have h1 : ∀ x : X (torus l), (if x ∈ A then (0 : ℂ) else ∑ y, if y ∈ insert x A then 0 else ω y * u (insert y (insert x A))) =
      ∑ y, if x ∈ A ∨ y ∈ A ∨ x = y then 0 else ω y * u (insert y (insert x A)) := fun x => by
    by_cases hx : x ∈ A
    · simp [hx]
    · simp only [hx, ite_false, false_or]; refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ A
      · simp [hy]
      · by_cases hxy : x = y <;> simp [hxy, hy, eq_comm]
  have h2 : ∀ y : X (torus l), (if y ∈ A then (0 : ℂ) else ω y * ∑ x, if x ∈ insert y A then 0 else u (insert x (insert y A))) =
      ∑ x, if x ∈ A ∨ y ∈ A ∨ x = y then 0 else ω y * u (insert y (insert x A)) := fun y => by
    by_cases hy : y ∈ A
    · simp [hy]
    · simp only [hy, ite_false, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A
      · simp [hx]
      · by_cases hxy : x = y
        · simp [hxy]
        · simp only [hx, hy, hxy, or_self, Finset.mem_insert, Ne.symm hxy, ite_false]
          rw [Finset.insert_comm]
  simp_rw [h1, h2]; exact Finset.sum_comm

private lemma LpC_ZC_of_top {l : ℕ} (ω : X (torus l) → ℂ) {φ : CState l} (htop : LpC φ = 0) :
    LpC (ZC ω φ) = -TC ω φ := funext fun A => by
  unfold LpC ZC TC; simp only [Pi.neg_apply]
  have h1 : ∀ x : X (torus l), (if x ∈ A then (0 : ℂ) else
      (∑ y, ω y * (if y ∈ insert x A then (-1 : ℂ) else 1)) / 2 * φ (insert x A)) =
      ((∑ y, ω y * (if y ∈ A then (-1 : ℂ) else 1)) / 2) * (if x ∈ A then 0 else φ (insert x A)) -
      (if x ∈ A then 0 else ω x * φ (insert x A)) := fun x => by
    by_cases hx : x ∈ A
    · simp [hx]
    · simp only [hx, ite_false]
      have hdiff : ∑ y : X (torus l), ω y * (if y ∈ insert x A then (-1 : ℂ) else 1) -
          ∑ y : X (torus l), ω y * (if y ∈ A then (-1 : ℂ) else 1) = -2 * ω x := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.sum_eq_single x (fun y _ hyx => ?_) (fun hm => absurd (Finset.mem_univ _) hm)).trans ?_
        · simp [Finset.mem_insert, hyx]
        · simp [hx]; ring
      linear_combination (φ (insert x A) / 2) * hdiff
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hLp0 : ∑ x : X (torus l), (if x ∈ A then 0 else φ (insert x A)) = 0 := congr_fun htop A
  rw [hLp0, mul_zero, zero_sub]

private lemma LpC_UC_of_top {l : ℕ} (ω : X (torus l) → ℂ) {φ : CState l} (htop : LpC φ = 0) :
    LpC (UC ω φ) = (2 : ℂ) • ZC ω φ := funext fun A => by
  unfold LpC UC ZC; simp only [Pi.smul_apply, smul_eq_mul]
  have hL : ∑ x : X (torus l), (if x ∈ A then (0 : ℂ) else ∑ y ∈ insert x A, ω y * φ ((insert x A).erase y)) =
      (∑ x : X (torus l), if x ∈ A then 0 else ω x * φ A) +
      (∑ x : X (torus l), ∑ y ∈ A, if x ∈ A then 0 else ω y * φ (insert x (A.erase y))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A
    · simp [hx]
    · simp only [hx, ite_false, Finset.sum_insert hx, Finset.erase_insert hx, mul_add]
      congr 1; exact Finset.sum_congr rfl fun y hy => by
        rw [show (insert x A).erase y = insert x (A.erase y) from Finset.erase_insert_of_ne (fun e => hx (e ▸ hy))]
  have h2 : ∑ x : X (torus l), ∑ y ∈ A, (if x ∈ A then (0 : ℂ) else ω y * φ (insert x (A.erase y))) =
      -∑ y ∈ A, ω y * φ A := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun y hy => ?_
    have h0 : ∑ x : X (torus l), (if x ∈ A.erase y then (0 : ℂ) else φ (insert x (A.erase y))) = 0 :=
      congr_fun htop (A.erase y)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)] at h0
    simp only [Finset.notMem_erase, ite_false, Finset.insert_erase hy] at h0
    have hsum_eq : ∑ x : X (torus l), (if x ∈ A then (0 : ℂ) else φ (insert x (A.erase y))) =
        ∑ x ∈ Finset.univ.erase y, (if x ∈ A.erase y then (0 : ℂ) else φ (insert x (A.erase y))) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y), ite_eq_left hy, zero_add]
      exact Finset.sum_congr rfl fun x hx => by
        simp only [show x ∈ A.erase y ↔ x ∈ A by simp [(Finset.mem_erase.mp hx).1]]
    have hfact : ∑ x : X (torus l), (if x ∈ A then (0 : ℂ) else ω y * φ (insert x (A.erase y))) =
        ω y * ∑ x : X (torus l), (if x ∈ A then (0 : ℂ) else φ (insert x (A.erase y))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hfact]
    calc ω y * ∑ x : X (torus l), (if x ∈ A then 0 else φ (insert x (A.erase y)))
        = ω y * (-φ A) := by rw [hsum_eq]; congr 1; linear_combination h0
      _ = -(ω y * φ A) := by ring
  rw [hL, h2, ← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), Finset.sum_mul,
    ← Finset.sum_add_sum_compl A (fun x => ω x * (if x ∈ A then (-1 : ℂ) else 1) * φ A)]
  have hA : ∑ x ∈ A, ω x * (if x ∈ A then (-1 : ℂ) else 1) * φ A = -∑ y ∈ A, ω y * φ A := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y hy => by simp [hy]
  have hAc : ∑ x ∈ Aᶜ, ω x * (if x ∈ A then (-1 : ℂ) else 1) * φ A =
      ∑ x : X (torus l), if x ∈ A then 0 else ω x * φ A := by
    rw [show (∑ x : X (torus l), if x ∈ A then 0 else ω x * φ A) = ∑ x ∈ Aᶜ, ω x * φ A by
      rw [show Aᶜ = Finset.univ.filter (fun x => x ∉ A) by ext x; simp, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ A <;> simp [hx]]
    exact Finset.sum_congr rfl fun x hx => by simp [Finset.mem_compl.mp hx]
  rw [hA, hAc]; ring

private lemma chainNormSq_ratio_T {N d h : ℕ} (hp4 : 4 * (d + h) ≤ N) (hN8 : 8 ≤ N) :
    chainNormSq N (d - 1) h / chainNormSq N d h ≤ 4 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hCpos : 0 < chainNormSq N d h := chainNormSq_pos (by omega)
  have hN8' : (8 : ℝ) ≤ N := by exact_mod_cast hN8
  have hM0 : (N : ℝ) / 2 ≤ (N : ℝ) - 2 * d := by
    have h4 : 4 * (d + h : ℝ) ≤ N := by exact_mod_cast hp4
    linarith
  have hM0_h : (N : ℝ) / 2 ≤ (N : ℝ) - 2 * d - h := by
    have h4 : 4 * (d + h : ℝ) ≤ N := by exact_mod_cast hp4
    linarith
  by_cases hd0 : d = 0
  · subst hd0; simp [div_self hCpos.ne']
  rw [div_le_iff₀ hCpos]
  have htelesc : ∀ r, r ≤ h →
      chainNormSq N (d - 1) r * (((N : ℝ) - 2 * d + 2 - r) * ((N : ℝ) - 2 * d + 1 - r)) =
      chainNormSq N d r * (((N : ℝ) - 2 * d + 2) * ((N : ℝ) - 2 * d + 1)) := by
    intro r hr; induction r with
    | zero => simp [chainNormSq]
    | succ r' ih =>
      have hc : (N : ℝ) - 2 * ((d - 1 : ℕ) : ℝ) - (r' : ℕ) = (N : ℝ) - 2 * d + 2 - r' := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hd0)]; push_cast; ring
      have hstep1 : chainNormSq N (d - 1) (r' + 1) =
          chainNormSq N (d - 1) r' * (((r' + 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d + 2 - r')) := by
        unfold chainNormSq; rw [Finset.prod_range_succ, hc]
      have hstep2 : chainNormSq N d (r' + 1) =
          chainNormSq N d r' * (((r' + 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d - r')) := by
        unfold chainNormSq; rw [Finset.prod_range_succ]
      rw [hstep1, hstep2]
      have hih := ih (by omega)
      have h1 : (N : ℝ) - 2 * d + 2 - ((r' + 1 : ℕ) : ℝ) = (N : ℝ) - 2 * d + 1 - r' := by push_cast; ring
      have h2 : (N : ℝ) - 2 * d + 1 - ((r' + 1 : ℕ) : ℝ) = (N : ℝ) - 2 * d - r' := by push_cast; ring
      rw [h1, h2]
      calc chainNormSq N (d - 1) r' * (((r' + 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d + 2 - r')) *
            (((N : ℝ) - 2 * d + 1 - r') * ((N : ℝ) - 2 * d - r'))
          = (chainNormSq N (d - 1) r' * (((N : ℝ) - 2 * d + 2 - r') * ((N : ℝ) - 2 * d + 1 - r'))) *
            (((r' + 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d - r')) := by ring
        _ = _ := by rw [hih]; ring
  have hfin := htelesc h le_rfl
  have hden_pos : 0 < ((N : ℝ) - 2 * d + 2 - h) * ((N : ℝ) - 2 * d + 1 - h) :=
    mul_pos (by linarith only [hM0_h, hN8']) (by linarith only [hM0_h, hN8'])
  have hmul_c := mul_le_mul (show (N : ℝ) - 2 * d + 2 ≤ 2 * ((N : ℝ) - 2 * d + 2 - h) by linarith only [hM0_h, hN8'])
    (show (N : ℝ) - 2 * d + 1 ≤ 2 * ((N : ℝ) - 2 * d + 1 - h) by linarith only [hM0_h, hN8'])
    (by linarith only [hM0, hN8']) (by linarith only [hM0_h, hN8'])
  exact le_of_mul_le_mul_right (by rw [hfin]; nlinarith only [hCpos, hmul_c]) hden_pos

private lemma chainNormSq_ratio_U0 {N d h : ℕ} (hh2 : 2 ≤ h) (hp4 : 4 * (d + h) ≤ N) :
    (((h : ℝ) * ((h - 1 : ℕ) : ℝ)) ^ 2 * chainNormSq N (d + 1) (h - 2)) / chainNormSq N d h ≤
      4 * ((h : ℝ) / N) ^ 2 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hCpos : 0 < chainNormSq N d h := chainNormSq_pos (by omega)
  have hM0 : (N : ℝ) / 2 ≤ (N : ℝ) - 2 * d := by
    have h4 : 4 * (d + h : ℝ) ≤ N := by exact_mod_cast hp4
    linarith
  have hM0_h : (N : ℝ) / 2 ≤ (N : ℝ) - 2 * d - h := by
    have h4 : 4 * (d + h : ℝ) ≤ N := by exact_mod_cast hp4
    linarith
  have hrat : chainNormSq N (d + 1) (h - 2) *
      (((h : ℝ) * ((h - 1 : ℕ) : ℝ)) * ((N : ℝ) - 2 * d) * ((N : ℝ) - 2 * d - 1)) =
      chainNormSq N d h := by
    have ht : ∀ r, chainNormSq N (d + 1) r *
        (((N : ℝ) - 2 * d) * ((N : ℝ) - 2 * d - 1)) * (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) =
        chainNormSq N d (r + 2) := by
      intro r; induction r with
      | zero =>
        simp only [chainNormSq, Finset.prod_range_zero, one_mul, Finset.prod_range_succ,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add]; push_cast; ring
      | succ r' ih =>
        rw [chainNormSq, Finset.prod_range_succ]
        have hR : chainNormSq N d (r' + 3) = chainNormSq N d (r' + 2) *
            (((r' + 3 : ℕ) : ℝ) * ((N : ℝ) - 2 * d - (r' + 2 : ℕ))) := by
          unfold chainNormSq; rw [Finset.prod_range_succ]
        rw [hR, ← ih]
        change (chainNormSq N (d + 1) r' * _) * _ * _ = _
        push_cast; ring
    have hres := ht (h - 2)
    rw [show h - 2 + 2 = h by omega, show h - 2 + 1 = h - 1 by omega] at hres
    calc chainNormSq N (d + 1) (h - 2) *
          ((h : ℝ) * ((h - 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d) * ((N : ℝ) - 2 * d - 1))
        = chainNormSq N (d + 1) (h - 2) * (((N : ℝ) - 2 * d) * ((N : ℝ) - 2 * d - 1)) *
          (((h - 1 : ℕ) : ℝ) * (h : ℝ)) := by ring
      _ = chainNormSq N d h := hres
  rw [div_le_iff₀ hCpos, ← hrat]
  have hCU : 0 ≤ chainNormSq N (d + 1) (h - 2) := (chainNormSq_pos (by omega)).le
  have hh1_le : ((h - 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
  have hM_prod : (N : ℝ) ^ 2 / 4 ≤ ((N : ℝ) - 2 * d) * ((N : ℝ) - 2 * d - 1) := by
    have h2 : (N : ℝ) / 2 ≤ (N : ℝ) - 2 * d - 1 := by linarith only [hM0_h, show (1 : ℝ) ≤ h by exact_mod_cast (by omega : 1 ≤ h)]
    nlinarith only [hM0, h2, hNp]
  have hscale : 4 * ((h : ℝ) / N) ^ 2 * (((N : ℝ) - 2 * d) * ((N : ℝ) - 2 * d - 1)) ≥ (h : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hM_prod (show 0 ≤ 4 * ((h : ℝ) / N) ^ 2 by positivity)
    have heq : 4 * ((h : ℝ) / N) ^ 2 * ((N : ℝ) ^ 2 / 4) = (h : ℝ) ^ 2 := by field_simp [hNp.ne']
    linarith only [hmul, heq]
  have hhh : ((h : ℝ) * ((h - 1 : ℕ) : ℝ)) ^ 2 ≤ (h : ℝ) ^ 2 * ((h : ℝ) * ((h - 1 : ℕ) : ℝ)) := by
    have hp_nn : 0 ≤ (h : ℝ) * ((h - 1 : ℕ) : ℝ) := by positivity
    have hle : (h : ℝ) * ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hh1_le (Nat.cast_nonneg _)
    rw [sq]; exact mul_le_mul_of_nonneg_right hle hp_nn
  have h1 : ((h : ℝ) * ((h - 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * ((h : ℝ) / N) ^ 2 *
      ((h : ℝ) * ((h - 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d) * ((N : ℝ) - 2 * d - 1)) := by
    calc ((h : ℝ) * ((h - 1 : ℕ) : ℝ)) ^ 2
        ≤ (h : ℝ) ^ 2 * ((h : ℝ) * ((h - 1 : ℕ) : ℝ)) := hhh
      _ ≤ (4 * ((h : ℝ) / N) ^ 2 * (((N : ℝ) - 2 * d) * ((N : ℝ) - 2 * d - 1))) *
          ((h : ℝ) * ((h - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = _ := by ring
  calc ((h : ℝ) * ((h - 1 : ℕ) : ℝ)) ^ 2 * chainNormSq N (d + 1) (h - 2)
      ≤ (4 * ((h : ℝ) / N) ^ 2 *
          ((h : ℝ) * ((h - 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d) * ((N : ℝ) - 2 * d - 1))) *
          chainNormSq N (d + 1) (h - 2) := mul_le_mul_of_nonneg_right h1 hCU
    _ = 4 * ((h : ℝ) / N) ^ 2 * (chainNormSq N (d + 1) (h - 2) *
          ((h : ℝ) * ((h - 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d) * ((N : ℝ) - 2 * d - 1))) := by ring

private lemma ex6_ZU_bounds {l d : ℕ} (ω : X (torus l) → ℂ) {φ : CState l}
    (hsupp : ∀ A, A.card ≠ d → φ A = 0) (htop : LpC φ = 0)
    (hN2d : (0 : ℝ) < (V (torus l) : ℝ) - 2 * d) :
    let N := V (torus l)
    let Z1 : CState l := if d = 0 then 0 else (((N : ℝ) - 2 * d + 2)⁻¹ : ℂ) • LmC (TC ω φ)
    let Z0 : CState l := ZC ω φ + Z1
    let U1 : CState l := ((2 / ((N : ℝ) - 2 * d) : ℝ) : ℂ) • LmC Z0
    let U2 : CState l := (-(2 / (2 * ((N : ℝ) - 2 * d + 1)) : ℝ) : ℂ) • LmC Z1
    let U0 : CState l := UC ω φ - U1 - U2
    LpC Z0 = 0 ∧ (∀ A, A.card ≠ d → Z0 A = 0) ∧ cnormSq Z0 ≤ cnormSq (ZC ω φ) ∧
    LpC U0 = 0 ∧ (∀ A, A.card ≠ d + 1 → U0 A = 0) ∧ cnormSq U0 ≤ cnormSq (UC ω φ) := by
  intro N Z1 Z0 U1 U2 U0
  have hT_top : LpC (TC ω φ) = 0 := by rw [LpC_TC_comm ω, htop]; funext A; unfold TC; simp
  have hLp_Z : LpC (ZC ω φ) = -TC ω φ := LpC_ZC_of_top ω htop
  have hLp_U : LpC (UC ω φ) = (2 : ℂ) • ZC ω φ := LpC_UC_of_top ω htop
  have hM1_pos : (0 : ℝ) < (N : ℝ) - 2 * d + 2 := by linarith
  have hM2_pos : (0 : ℝ) < (N : ℝ) - 2 * d := hN2d
  have hZ0_top : LpC Z0 = 0 := by
    have hadd : ∀ u v : CState l, LpC (u + v) = LpC u + LpC v := fun u v =>
      funext fun A => by unfold LpC; simp only [Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    have hsc : ∀ (a : ℂ) (u : CState l), LpC (a • u) = a • LpC u := fun a u =>
      funext fun A => by unfold LpC; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    dsimp [Z0, Z1]; rw [hadd, hLp_Z]
    by_cases hd0 : d = 0
    · subst hd0
      have : TC ω φ = 0 := funext fun A => Finset.sum_eq_zero fun x _ => by
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx, hsupp _ (by rw [Finset.card_insert_of_notMem hx]; omega)]
      simp [this]; funext A; unfold LpC; simp
    · rw [ite_eq_right hd0, hsc, LpC_LmC_comm_sec (TC ω φ) (TC_supp ω hsupp), hT_top, LmC_zero]
      simp only [ite_self, zero_add]
      funext A; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hc_eq : ((N : ℝ) - 2 * ((d - 1 : ℕ) : ℝ)) = (N : ℝ) - 2 * d + 2 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hd0)]; push_cast; ring
      have hcC : (((V (torus l) : ℝ) - 2 * ((d - 1 : ℕ) : ℝ) : ℝ) : ℂ) = (((N : ℝ) - 2 * d + 2 : ℝ) : ℂ) := by
        exact_mod_cast hc_eq
      have hM1C : ((N : ℂ) - 2 * (d : ℂ) + 2) ≠ 0 := by
        rw [show (N : ℂ) - 2 * (d : ℂ) + 2 = (((N : ℝ) - 2 * d + 2 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr hM1_pos.ne'
      rw [hcC, show (((N : ℝ) - 2 * d + 2 : ℝ) : ℂ) = (N : ℂ) - 2 * (d : ℂ) + 2 by push_cast; rfl,
        ← mul_assoc, inv_mul_cancel₀ hM1C, one_mul, neg_add_cancel]
  have hZ0_supp : ∀ A, A.card ≠ d → Z0 A = 0 := fun A hA => by
    dsimp [Z0, Z1]; simp only [ZC_supp ω hsupp A hA, zero_add]
    by_cases hd0 : d = 0
    · simp [hd0]
    · rw [ite_eq_right hd0]; simp only [Pi.smul_apply, smul_eq_mul]
      rw [LmC_supp (TC_supp ω hsupp) A (by omega), mul_zero]
  have hZ_orth : cnormSq (ZC ω φ) = cnormSq Z0 + cnormSq Z1 := by
    have heq : ZC ω φ = Z0 - Z1 := by dsimp [Z0]; abel
    have hcr : cdot Z0 Z1 = 0 := by
      dsimp [Z1]; by_cases hd0 : d = 0
      · simp [hd0, cdot]
      · rw [ite_eq_right hd0]
        have hsc : ∀ (a : ℂ) (x y : CState l), cdot x (a • y) = a * cdot x y := fun a x y => by
          unfold cdot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ => by simp; ring
        rw [hsc, ← cdot_LpC_LmC, hZ0_top]; simp [cdot]
    have hcr' : cdot Z1 Z0 = 0 := by rw [← cdot_symm, hcr, star_zero]
    rw [heq, ← Complex.ofReal_inj, ← cdot_self_eq, Complex.ofReal_add, ← cdot_self_eq, ← cdot_self_eq]
    have h1 : cdot (Z0 - Z1) (Z0 - Z1) = cdot Z0 Z0 + cdot Z1 Z1 - cdot Z0 Z1 - cdot Z1 Z0 := by
      unfold cdot; simp only [Pi.sub_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    rw [h1, hcr, hcr']; ring
  have hZ0_le : cnormSq Z0 ≤ cnormSq (ZC ω φ) := by linarith only [hZ_orth, cnormSq_nonneg Z1]
  have hU0_supp : ∀ A, A.card ≠ d + 1 → U0 A = 0 := fun A hA => by
    dsimp [U0, U1, U2, Z1]; simp only [UC_supp ω hsupp A hA, LmC_supp hZ0_supp A hA, mul_zero, sub_zero, zero_sub]
    by_cases hd0 : d = 0
    · simp [hd0, LmC_zero]
    · rw [ite_eq_right hd0, LmC_smul]; simp only [Pi.smul_apply, smul_eq_mul]
      rw [LmC_supp (LmC_supp (TC_supp ω hsupp)) A (by omega), mul_zero, mul_zero, neg_zero]
  have hU0_top : LpC U0 = 0 := by
    have hsub : ∀ u v : CState l, LpC (u - v) = LpC u - LpC v := fun u v =>
      funext fun A => by unfold LpC; simp only [Pi.sub_apply, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    have hsc : ∀ (a : ℂ) (u : CState l), LpC (a • u) = a • LpC u := fun a u =>
      funext fun A => by unfold LpC; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    have hZ1_lp : LpC (LmC Z1) = (((2 * ((N : ℝ) - 2 * d + 1)) : ℝ) : ℂ) • Z1 := by
      dsimp [Z1]; by_cases hd0 : d = 0
      · simp [hd0, LmC_zero]; funext A; unfold LpC; simp
      · rw [ite_eq_right hd0, LmC_smul, hsc]
        have := LpC_LmC_pow_top (r := 2) (TC_supp ω hsupp) hT_top
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
          Nat.succ_ne_zero, ite_false, show (2 : ℕ) - 1 = 1 by decide] at this
        rw [this]
        have hc : ((2 : ℝ) * ((N : ℝ) - 2 * ((d - 1 : ℕ) : ℝ) - (1 : ℕ))) = 2 * ((N : ℝ) - 2 * d + 1) := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hd0)]; push_cast; ring
        have hfac : ((2 : ℝ) * ((N : ℝ) - 2 * ((d - 1 : ℕ) : ℝ) - (1 : ℕ)) : ℂ) =
            ((2 * ((N : ℝ) - 2 * d + 1) : ℝ) : ℂ) := by exact_mod_cast hc
        funext A; simp only [Pi.smul_apply, smul_eq_mul]
        change (((N : ℝ) - 2 * d + 2)⁻¹ : ℂ) * (((2 : ℝ) * ((N : ℝ) - 2 * ((d - 1 : ℕ) : ℝ) - (1 : ℕ)) : ℂ) * LmC (TC ω φ) A) =
          ((2 * ((N : ℝ) - 2 * d + 1) : ℝ) : ℂ) * ((((N : ℝ) - 2 * d + 2)⁻¹ : ℂ) * LmC (TC ω φ) A)
        rw [hfac]; ring
    dsimp [U0]; rw [hsub, hsub, hLp_U]
    rw [show U1 = ((2 / ((N : ℝ) - 2 * d) : ℝ) : ℂ) • LmC Z0 from rfl,
      show U2 = (-(2 / (2 * ((N : ℝ) - 2 * d + 1)) : ℝ) : ℂ) • LmC Z1 from rfl,
      hsc ((2 / ((N : ℝ) - 2 * d) : ℝ) : ℂ), hsc (-(2 / (2 * ((N : ℝ) - 2 * d + 1)) : ℝ) : ℂ),
      LpC_LmC_comm_sec Z0 hZ0_supp, hZ0_top, hZ1_lp, LmC_zero]
    simp only [ite_self, zero_add]
    funext A; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have he1 : ((2 / ((N : ℝ) - 2 * d) : ℝ) : ℂ) * (((N : ℝ) - 2 * d : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hM2_pos.ne']; norm_num
    have he2 : (-(2 / (2 * ((N : ℝ) - 2 * d + 1)) : ℝ) : ℂ) * (((2 * ((N : ℝ) - 2 * d + 1) : ℝ) : ℂ)) = -2 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, neg_mul,
        div_mul_cancel₀ _ (by positivity : (2 * ((N : ℝ) - 2 * d + 1) : ℝ) ≠ 0)]; norm_num
    have hZ_split : ZC ω φ A = Z0 A - Z1 A := by dsimp [Z0]; simp
    linear_combination 2 * hZ_split - Z0 A * he1 - Z1 A * he2
  have hU_le : cnormSq U0 ≤ cnormSq (UC ω φ) := by
    have hsc : ∀ (a : ℂ) (x y : CState l), cdot x (a • y) = a * cdot x y := fun a x y => by
      unfold cdot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ => by simp; ring
    have hcr01 : cdot U0 U1 = 0 := by
      rw [show U1 = ((2 / ((N : ℝ) - 2 * d) : ℝ) : ℂ) • LmC Z0 from rfl,
        hsc ((2 / ((N : ℝ) - 2 * d) : ℝ) : ℂ), ← cdot_LpC_LmC, hU0_top]; simp [cdot]
    have hcr02 : cdot U0 U2 = 0 := by
      rw [show U2 = (-(2 / (2 * ((N : ℝ) - 2 * d + 1)) : ℝ) : ℂ) • LmC Z1 from rfl,
        hsc (-(2 / (2 * ((N : ℝ) - 2 * d + 1)) : ℝ) : ℂ), ← cdot_LpC_LmC, hU0_top]; simp [cdot]
    have hcr0 : cdot U0 (U1 + U2) = 0 := by
      unfold cdot at *; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] at *; rw [hcr01, hcr02, add_zero]
    have heq : UC ω φ = U0 + (U1 + U2) := by dsimp [U0]; abel
    have h1 : cdot (U0 + (U1 + U2)) (U0 + (U1 + U2)) =
        cdot U0 U0 + cdot (U1 + U2) (U1 + U2) + cdot U0 (U1 + U2) + cdot (U1 + U2) U0 := by
      unfold cdot; simp only [Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib]; ring
    have hcr0' : cdot (U1 + U2) U0 = 0 := by rw [← cdot_symm, hcr0, star_zero]
    rw [heq]
    have hr := congrArg Complex.re (by rw [← cdot_self_eq, h1, hcr0, hcr0', cdot_self_eq, cdot_self_eq] :
      (cnormSq (U0 + (U1 + U2)) : ℂ) = (cnormSq U0 : ℂ) + (cnormSq (U1 + U2) : ℂ) + 0 + 0)
    simp only [add_zero, Complex.ofReal_re, Complex.add_re] at hr
    linarith only [hr, cnormSq_nonneg (U1 + U2)]
  exact ⟨hZ0_top, hZ0_supp, hZ0_le, hU0_top, hU0_supp, hU_le⟩

private lemma ex6_U2_bound {l d h : ℕ} (ω : X (torus l) → ℂ) {φ : CState l}
    (hsupp : ∀ A, A.card ≠ d → φ A = 0) (htop : LpC φ = 0)
    (hp4 : 4 * (d + h) ≤ V (torus l)) (hN8 : 8 ≤ V (torus l)) :
    let N := V (torus l)
    let Z1 : CState l := if d = 0 then 0 else (((N : ℝ) - 2 * d + 2)⁻¹ : ℂ) • LmC (TC ω φ)
    let U2 : CState l := (-(2 / (2 * ((N : ℝ) - 2 * d + 1)) : ℝ) : ℂ) • LmC Z1
    cnormSq (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U2)) / chainNormSq N d h ≤
      16 * cnormSq (TC ω φ) := by
  intro N Z1 U2
  have hCpos : 0 < chainNormSq N d h := chainNormSq_pos (by omega)
  have hM0 : (N : ℝ) / 2 ≤ (N : ℝ) - 2 * d := by
    have h4 : 4 * (d + h : ℝ) ≤ N := by exact_mod_cast hp4
    linarith
  have hN8' : (8 : ℝ) ≤ N := by exact_mod_cast hN8
  have hM1_pos : (0 : ℝ) < (N : ℝ) - 2 * d + 2 := by linarith
  have hT_top : LpC (TC ω φ) = 0 := by rw [LpC_TC_comm ω, htop]; funext A; unfold TC; simp
  have hT1 : cnormSq (LmC^[h] (TC ω φ)) / chainNormSq N d h ≤ 4 * cnormSq (TC ω φ) := by
    rw [cnormSq_LmC_pow (TC_supp ω hsupp) hT_top, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (chainNormSq_ratio_T hp4 hN8) (cnormSq_nonneg _)
  by_cases hh2 : h < 2
  · simp only [hh2, ite_true, smul_zero, show cnormSq (0 : CState l) = 0 by simp [cnormSq], zero_div]
    exact mul_nonneg (by norm_num) (cnormSq_nonneg _)
  by_cases hd0 : d = 0
  · subst hd0
    have hLm0 : ∀ k, LmC^[k] (0 : CState l) = 0 := fun k => by
      induction k with | zero => rfl | succ k' ih => rw [Function.iterate_succ_apply', ih, LmC_zero]
    simp only [U2, Z1, ite_true, LmC_zero, smul_zero, hLm0, ite_self,
      show cnormSq (0 : CState l) = 0 by simp [cnormSq], zero_div]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (cnormSq_nonneg _)
  rw [ite_eq_right hh2]; dsimp [U2, Z1]; rw [ite_eq_right hd0, LmC_smul, LmC_pow_smul, LmC_pow_smul,
    show LmC^[h - 2] (LmC (LmC (TC ω φ))) = LmC^[h] (TC ω φ) by
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, show (h - 2).succ.succ = h by omega],
    cnormSq_smul, cnormSq_smul, cnormSq_smul]
  have hfac : ‖((h * (h - 1) : ℕ) : ℂ)‖ ^ 2 *
      ‖(-(2 / (2 * ((N : ℝ) - 2 * d + 1)) : ℝ) : ℂ)‖ ^ 2 *
      ‖(((N : ℝ) - 2 * d + 2)⁻¹ : ℂ)‖ ^ 2 ≤ 4 := by
    have hM3 : 0 < (N : ℝ) - 2 * d + 1 := by linarith
    rw [show ‖((h * (h - 1) : ℕ) : ℂ)‖ = (h : ℝ) * ((h - 1 : ℕ) : ℝ) by simp,
      show ‖(-(2 / (2 * ((N : ℝ) - 2 * d + 1)) : ℝ) : ℂ)‖ = ((N : ℝ) - 2 * d + 1)⁻¹ by
        rw [show (-(2 / (2 * ((N : ℝ) - 2 * d + 1)) : ℝ) : ℂ) = ((-(2 / (2 * ((N : ℝ) - 2 * d + 1))) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]; field_simp,
      show ‖(((N : ℝ) - 2 * d + 2)⁻¹ : ℂ)‖ = ((N : ℝ) - 2 * d + 2)⁻¹ by
        rw [show (((N : ℝ) - 2 * d + 2)⁻¹ : ℂ) = ((((N : ℝ) - 2 * d + 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM1_pos.le)]]
    have h1 : (h : ℝ) * ((N : ℝ) - 2 * d + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hM3]
      have h4 : 4 * (d + h : ℝ) ≤ N := by exact_mod_cast hp4
      linarith
    have h2 : ((h - 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d + 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hM1_pos]
      have hsub : ((h - 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
      have h4 : 4 * (d + h : ℝ) ≤ N := by exact_mod_cast hp4
      linarith
    have hprod := mul_le_mul h1 h2 (by positivity) zero_le_one
    have hsq1 : ((h : ℝ) * ((h - 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d + 1)⁻¹ * ((N : ℝ) - 2 * d + 2)⁻¹) ^ 2 ≤ 1 := by
      have hnn : 0 ≤ (h : ℝ) * ((h - 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d + 1)⁻¹ * ((N : ℝ) - 2 * d + 2)⁻¹ := by positivity
      have hle1 : (h : ℝ) * ((h - 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d + 1)⁻¹ * ((N : ℝ) - 2 * d + 2)⁻¹ ≤ 1 := by
        calc _ = ((h : ℝ) * ((N : ℝ) - 2 * d + 1)⁻¹) * (((h - 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d + 2)⁻¹) := by ring
          _ ≤ 1 * 1 := hprod
          _ = 1 := one_mul 1
      nlinarith only [hnn, hle1]
    linarith only [hsq1, show ((h : ℝ) * ((h - 1 : ℕ) : ℝ)) ^ 2 * ((N : ℝ) - 2 * d + 1)⁻¹ ^ 2 *
        ((N : ℝ) - 2 * d + 2)⁻¹ ^ 2 = ((h : ℝ) * ((h - 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d + 1)⁻¹ *
        ((N : ℝ) - 2 * d + 2)⁻¹) ^ 2 by ring]
  calc _ = (‖((h * (h - 1) : ℕ) : ℂ)‖ ^ 2 * ‖(-(2 / (2 * ((N : ℝ) - 2 * d + 1)) : ℝ) : ℂ)‖ ^ 2 *
        ‖(((N : ℝ) - 2 * d + 2)⁻¹ : ℂ)‖ ^ 2) * (cnormSq (LmC^[h] (TC ω φ)) / chainNormSq N d h) := by
          push_cast; ring
    _ ≤ 4 * (4 * cnormSq (TC ω φ)) := mul_le_mul hfac hT1 (div_nonneg (cnormSq_nonneg _) hCpos.le) (by norm_num)
    _ = 16 * cnormSq (TC ω φ) := by ring

private lemma ex6_ZU_p_bounds {l d h : ℕ} (ω : X (torus l) → ℂ) {φ : CState l}
    (hsupp : ∀ A, A.card ≠ d → φ A = 0) (htop : LpC φ = 0)
    (hp4 : 4 * (d + h) ≤ V (torus l)) (hN8 : 8 ≤ V (torus l)) :
    let N := V (torus l)
    let Z1 : CState l := if d = 0 then 0 else (((N : ℝ) - 2 * d + 2)⁻¹ : ℂ) • LmC (TC ω φ)
    let Z0 : CState l := ZC ω φ + Z1
    let U1 : CState l := ((2 / ((N : ℝ) - 2 * d) : ℝ) : ℂ) • LmC Z0
    let U2 : CState l := (-(2 / (2 * ((N : ℝ) - 2 * d + 1)) : ℝ) : ℂ) • LmC Z1
    let U0 : CState l := UC ω φ - U1 - U2
    cnormSq (LmC^[h] (TC ω φ)) / chainNormSq N d h ≤ 4 * cnormSq (TC ω φ) ∧
    cnormSq (((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z0)) / chainNormSq N d h ≤
      8 * ((h : ℝ) / N) * cnormSq (ZC ω φ) ∧
    cnormSq (((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z1)) / chainNormSq N d h ≤
      16 * cnormSq (TC ω φ) ∧
    cnormSq (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U0)) / chainNormSq N d h ≤
      4 * ((h : ℝ) / N) ^ 2 * cnormSq (UC ω φ) ∧
    cnormSq (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U1)) / chainNormSq N d h ≤
      8 * ((h : ℝ) / N) * cnormSq (ZC ω φ) := by
  intro N Z1 Z0 U1 U2 U0
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hCpos : 0 < chainNormSq N d h := chainNormSq_pos (by omega)
  have hN8' : (8 : ℝ) ≤ N := by exact_mod_cast hN8
  have hM0 : (N : ℝ) / 2 ≤ (N : ℝ) - 2 * d := by
    have h4 : 4 * (d + h : ℝ) ≤ N := by exact_mod_cast hp4
    linarith
  have hM0_h : (N : ℝ) / 2 ≤ (N : ℝ) - 2 * d - h := by
    have h4 : 4 * (d + h : ℝ) ≤ N := by exact_mod_cast hp4
    linarith
  have hT_top : LpC (TC ω φ) = 0 := by rw [LpC_TC_comm ω, htop]; funext A; unfold TC; simp
  have hM1_pos : (0 : ℝ) < (N : ℝ) - 2 * d + 2 := by linarith
  have hM2_pos : (0 : ℝ) < (N : ℝ) - 2 * d := by linarith
  obtain ⟨hZ0_top, hZ0_supp, hZ0_le, hU0_top, hU0_supp, hU_le⟩ := ex6_ZU_bounds ω hsupp htop hM2_pos
  have hrat_T : chainNormSq N (d - 1) h / chainNormSq N d h ≤ 4 := chainNormSq_ratio_T hp4 hN8
  have hT1 : cnormSq (LmC^[h] (TC ω φ)) / chainNormSq N d h ≤ 4 * cnormSq (TC ω φ) := by
    rw [cnormSq_LmC_pow (TC_supp ω hsupp) hT_top, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hrat_T (cnormSq_nonneg _)
  have hZ0_p : cnormSq (((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z0)) /
      chainNormSq N d h ≤ 8 * ((h : ℝ) / N) * cnormSq (ZC ω φ) := by
    by_cases hh0 : h = 0
    · subst hh0; simp [cnormSq]
    rw [ite_eq_right hh0, cnormSq_smul, cnormSq_LmC_pow hZ0_supp hZ0_top]
    have hstep : chainNormSq N d h =
        chainNormSq N d (h - 1) * ((h : ℝ) * ((N : ℝ) - 2 * d - (h - 1 : ℕ))) := by
      conv_lhs => rw [show h = (h - 1) + 1 by omega, chainNormSq, Finset.prod_range_succ]
      change chainNormSq N d (h - 1) * (((h - 1 + 1 : ℕ) : ℝ) * ((N : ℝ) - 2 * d - (h - 1 : ℕ))) = _
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hh0)]
    have hC1 : 0 < chainNormSq N d (h - 1) := chainNormSq_pos (by omega)
    have hrat : (‖((2 * h : ℕ) : ℂ)‖ ^ 2 * chainNormSq N d (h - 1)) / chainNormSq N d h ≤ 8 * ((h : ℝ) / N) := by
      rw [hstep, show ‖((2 * h : ℕ) : ℂ)‖ = 2 * (h : ℝ) by simp]
      have hden_lb : (N : ℝ) / 2 ≤ (N : ℝ) - 2 * d - (h - 1 : ℕ) := by
        have : ((h - 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
        linarith only [hM0_h, this]
      have hhp : (0 : ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero hh0
      have hsimp : (2 * (h : ℝ)) ^ 2 * chainNormSq N d (h - 1) /
          (chainNormSq N d (h - 1) * ((h : ℝ) * ((N : ℝ) - 2 * d - (h - 1 : ℕ)))) =
          4 * (h : ℝ) / ((N : ℝ) - 2 * d - (h - 1 : ℕ)) := by field_simp [hC1.ne', hhp.ne']; ring
      rw [hsimp, div_le_iff₀ (by linarith only [hden_lb, hNp])]
      have heq : 8 * ((h : ℝ) / N) * ((N : ℝ) / 2) = 4 * (h : ℝ) := by field_simp [hNp.ne']; ring
      linarith only [mul_le_mul_of_nonneg_left hden_lb (show 0 ≤ 8 * ((h : ℝ) / N) by positivity), heq]
    calc _ = (‖((2 * h : ℕ) : ℂ)‖ ^ 2 * chainNormSq N d (h - 1)) / chainNormSq N d h * cnormSq Z0 := by ring
      _ ≤ 8 * ((h : ℝ) / N) * cnormSq (ZC ω φ) := mul_le_mul hrat hZ0_le (cnormSq_nonneg _) (by positivity)
  have hZ1_p : cnormSq (((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z1)) /
      chainNormSq N d h ≤ 16 * cnormSq (TC ω φ) := by
    by_cases hh0 : h = 0
    · subst hh0; simp only [Nat.mul_zero, Nat.cast_zero, zero_smul, ite_true]
      rw [show cnormSq (0 : CState l) = 0 by simp [cnormSq], zero_div]
      exact mul_nonneg (by norm_num) (cnormSq_nonneg _)
    by_cases hd0 : d = 0
    · subst hd0
      have hLm0 : ∀ k, LmC^[k] (0 : CState l) = 0 := fun k => by
        induction k with | zero => rfl | succ k' ih => rw [Function.iterate_succ_apply', ih, LmC_zero]
      simp only [Z1, ite_true, hLm0, ite_self, smul_zero]
      rw [show cnormSq (0 : CState l) = 0 by simp [cnormSq], zero_div]
      exact mul_nonneg (by norm_num) (cnormSq_nonneg _)
    rw [ite_eq_right hh0]; dsimp [Z1]; rw [ite_eq_right hd0, LmC_pow_smul,
      show LmC^[h - 1] (LmC (TC ω φ)) = LmC^[h] (TC ω φ) by
        conv_rhs => rw [show h = (h - 1) + 1 by omega, Function.iterate_succ_apply],
      cnormSq_smul, cnormSq_smul]
    have hfac : ‖((2 * h : ℕ) : ℂ)‖ ^ 2 * ‖(((N : ℝ) - 2 * d + 2)⁻¹ : ℂ)‖ ^ 2 ≤ 4 := by
      rw [show ‖((2 * h : ℕ) : ℂ)‖ = 2 * (h : ℝ) by simp,
        show ‖(((N : ℝ) - 2 * d + 2)⁻¹ : ℂ)‖ = ((N : ℝ) - 2 * d + 2)⁻¹ by
          rw [show (((N : ℝ) - 2 * d + 2)⁻¹ : ℂ) = ((((N : ℝ) - 2 * d + 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM1_pos.le)]]
      have hle : 2 * (h : ℝ) ≤ 2 * ((N : ℝ) - 2 * d + 2) := by
        have h4 : 4 * (d + h : ℝ) ≤ N := by exact_mod_cast hp4
        linarith
      have : 2 * (h : ℝ) * ((N : ℝ) - 2 * d + 2)⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hM1_pos]; exact hle
      nlinarith [mul_nonneg (show 0 ≤ 2 * (h : ℝ) by positivity) (inv_nonneg.mpr hM1_pos.le)]
    calc _ = (‖((2 * h : ℕ) : ℂ)‖ ^ 2 * ‖(((N : ℝ) - 2 * d + 2)⁻¹ : ℂ)‖ ^ 2) *
          (cnormSq (LmC^[h] (TC ω φ)) / chainNormSq N d h) := by push_cast; ring
      _ ≤ 4 * (4 * cnormSq (TC ω φ)) := mul_le_mul hfac hT1 (div_nonneg (cnormSq_nonneg _) hCpos.le) (by norm_num)
      _ = 16 * cnormSq (TC ω φ) := by ring
  have hU0_p : cnormSq (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U0)) /
      chainNormSq N d h ≤ 4 * ((h : ℝ) / N) ^ 2 * cnormSq (UC ω φ) := by
    by_cases hh2 : h < 2
    · simp only [hh2, ite_true, smul_zero, show cnormSq (0 : CState l) = 0 by simp [cnormSq], zero_div]
      exact mul_nonneg (by positivity) (cnormSq_nonneg _)
    rw [ite_eq_right hh2, cnormSq_smul, cnormSq_LmC_pow hU0_supp hU0_top]
    have hU_rat : (‖((h * (h - 1) : ℕ) : ℂ)‖ ^ 2 * chainNormSq N (d + 1) (h - 2)) /
        chainNormSq N d h ≤ 4 * ((h : ℝ) / N) ^ 2 := by
      rw [show ‖((h * (h - 1) : ℕ) : ℂ)‖ = (h : ℝ) * ((h - 1 : ℕ) : ℝ) by simp]
      exact chainNormSq_ratio_U0 (by omega) hp4
    calc _ = (‖((h * (h - 1) : ℕ) : ℂ)‖ ^ 2 * chainNormSq N (d + 1) (h - 2)) / chainNormSq N d h * cnormSq U0 := by ring
      _ ≤ 4 * ((h : ℝ) / N) ^ 2 * cnormSq (UC ω φ) := mul_le_mul hU_rat hU_le (cnormSq_nonneg _) (by positivity)
  have hU1_p : cnormSq (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U1)) /
      chainNormSq N d h ≤ 8 * ((h : ℝ) / N) * cnormSq (ZC ω φ) := by
    by_cases hh2 : h < 2
    · simp only [hh2, ite_true, smul_zero, show cnormSq (0 : CState l) = 0 by simp [cnormSq], zero_div]
      exact mul_nonneg (by positivity) (cnormSq_nonneg _)
    rw [ite_eq_right hh2]
    rw [show U1 = ((2 / ((N : ℝ) - 2 * d) : ℝ) : ℂ) • LmC Z0 from rfl, LmC_pow_smul,
      show LmC^[h - 2] (LmC Z0) = LmC^[h - 1] Z0 by
        rw [← Function.iterate_succ_apply, show (h - 2).succ = h - 1 by omega],
      cnormSq_smul, cnormSq_smul]
    have hfac : ‖((h * (h - 1) : ℕ) : ℂ)‖ ^ 2 * ‖((2 / ((N : ℝ) - 2 * d) : ℝ) : ℂ)‖ ^ 2 ≤
        ‖((2 * h : ℕ) : ℂ)‖ ^ 2 := by
      rw [show ‖((h * (h - 1) : ℕ) : ℂ)‖ = (h : ℝ) * ((h - 1 : ℕ) : ℝ) by simp,
        show ‖((2 / ((N : ℝ) - 2 * d) : ℝ) : ℂ)‖ = 2 / ((N : ℝ) - 2 * d) by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)],
        show ‖((2 * h : ℕ) : ℂ)‖ = 2 * (h : ℝ) by simp]
      have h1 : ((h - 1 : ℕ) : ℝ) / ((N : ℝ) - 2 * d) ≤ 1 := by
        rw [div_le_one hM2_pos]
        have hsub : ((h - 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
        have h4 : 4 * (d + h : ℝ) ≤ N := by exact_mod_cast hp4
        linarith
      have : ((h : ℝ) * ((h - 1 : ℕ) : ℝ)) * (2 / ((N : ℝ) - 2 * d)) ≤ 2 * (h : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (h : ℝ) by positivity)
        calc ((h : ℝ) * ((h - 1 : ℕ) : ℝ)) * (2 / ((N : ℝ) - 2 * d))
            = 2 * (h : ℝ) * (((h - 1 : ℕ) : ℝ) / ((N : ℝ) - 2 * d)) := by ring
          _ ≤ 2 * (h : ℝ) * 1 := hm
          _ = 2 * (h : ℝ) := mul_one _
      nlinarith [mul_nonneg (show 0 ≤ (h : ℝ) * ((h - 1 : ℕ) : ℝ) by positivity) (show 0 ≤ 2 / ((N : ℝ) - 2 * d) by positivity)]
    have hZ0' : cnormSq (((2 * h : ℕ) : ℂ) • LmC^[h - 1] Z0) / chainNormSq N d h ≤
        8 * ((h : ℝ) / N) * cnormSq (ZC ω φ) := by
      simpa only [show h ≠ 0 by omega, ite_false] using hZ0_p
    rw [cnormSq_smul] at hZ0'
    calc _ = (‖((h * (h - 1) : ℕ) : ℂ)‖ ^ 2 * ‖((2 / ((N : ℝ) - 2 * d) : ℝ) : ℂ)‖ ^ 2) *
          (cnormSq (LmC^[h - 1] Z0) / chainNormSq N d h) := by ring
      _ ≤ ‖((2 * h : ℕ) : ℂ)‖ ^ 2 * (cnormSq (LmC^[h - 1] Z0) / chainNormSq N d h) :=
          mul_le_mul_of_nonneg_right hfac (div_nonneg (cnormSq_nonneg _) hCpos.le)
      _ = _ := by ring
      _ ≤ _ := hZ0'
  exact ⟨hT1, hZ0_p, hZ1_p, hU0_p, hU1_p⟩

/-- Key `(Ex6)` estimate for `ψ = (chainNormSq N d h)^{-1/2} • Lm^h φ`. -/
lemma ex6_bound {l d h : ℕ} (ω : X (torus l) → ℂ) {φ : CState l}
    (hsupp : ∀ A, A.card ≠ d → φ A = 0) (htop : LpC φ = 0)
    (hp4 : 4 * (d + h) ≤ V (torus l)) (hN8 : 8 ≤ V (torus l)) :
    let N := V (torus l)
    let ψ := ((Real.sqrt (chainNormSq N d h))⁻¹ : ℂ) • LmC^[h] φ
    cnormSq (TC ω ψ) / (N : ℝ) ≤
      256 * (cnormSq (TC ω φ) / (N : ℝ) +
        ((h : ℝ) / N) * (cnormSq (ZC ω φ) / (N : ℝ)) +
        ((h : ℝ) / N) ^ 2 * (cnormSq (UC ω φ) / (N : ℝ))) := by
  intro N ψ
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hCpos : 0 < chainNormSq N d h := chainNormSq_pos (by omega)
  let Z1 : CState l := if d = 0 then 0 else (((N : ℝ) - 2 * d + 2)⁻¹ : ℂ) • LmC (TC ω φ)
  let Z0 : CState l := ZC ω φ + Z1
  let U1 : CState l := ((2 / ((N : ℝ) - 2 * d) : ℝ) : ℂ) • LmC Z0
  let U2 : CState l := (-(2 / (2 * ((N : ℝ) - 2 * d + 1)) : ℝ) : ℂ) • LmC Z1
  let U0 : CState l := UC ω φ - U1 - U2
  obtain ⟨hT1, hZ0_p, hZ1_p, hU0_p, hU1_p⟩ := ex6_ZU_p_bounds ω hsupp htop hp4 hN8
  have hU2_p : cnormSq (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U2)) /
      chainNormSq N d h ≤ 16 * cnormSq (TC ω φ) := ex6_U2_bound ω hsupp htop hp4 hN8
  -- Combine all 6 pieces!
  have hTC_eq : TC ω ψ =
      ((Real.sqrt (chainNormSq N d h))⁻¹ : ℂ) •
        (LmC^[h] (TC ω φ) +
         (((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z0) -
          ((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z1)) -
         (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U0) +
          ((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U1) +
          ((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U2))) := by
    dsimp [ψ]
    have hTC_sc : ∀ (a : ℂ) (u : CState l), TC ω (a • u) = a • TC ω u := fun a u =>
      funext fun A => by unfold TC; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp [mul_left_comm]
    rw [hTC_sc, TC_LmC_pow]
    congr 1
    have hz : ZC ω φ = Z0 - Z1 := by dsimp [Z0]; abel
    have hu : UC ω φ = U0 + U1 + U2 := by dsimp [U0]; abel
    rw [hz, hu]
    by_cases hh0 : h = 0
    · simp [hh0]
    · by_cases hh2 : h < 2
      · simp [hh0, hh2, LmC_pow_sub, smul_sub]
      · simp [hh0, hh2, LmC_pow_sub, LmC_pow_add, smul_sub, smul_add]
  have hnorm_inv : ‖((Real.sqrt (chainNormSq N d h))⁻¹ : ℂ)‖ ^ 2 = (chainNormSq N d h)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hCpos.le]
  have hcomb := cnormSq_sub_le
    (LmC^[h] (TC ω φ) +
      (((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z0) -
       ((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z1)))
    (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U0) +
      ((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U1) +
      ((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U2))
  have hc1 := cnormSq_add_le (LmC^[h] (TC ω φ))
    (((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z0) -
     ((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z1))
  have hc2 := cnormSq_sub_le
    (((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z0))
    (((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z1))
  have hc3 := cnormSq_add_le
    (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U0) +
     ((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U1))
    (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U2))
  have hc4 := cnormSq_add_le
    (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U0))
    (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U1))
  have htot : cnormSq (TC ω ψ) ≤
      cnormSq (LmC^[h] (TC ω φ)) / chainNormSq N d h * 4 +
      cnormSq (((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z0)) / chainNormSq N d h * 8 +
      cnormSq (((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z1)) / chainNormSq N d h * 8 +
      cnormSq (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U0)) / chainNormSq N d h * 8 +
      cnormSq (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U1)) / chainNormSq N d h * 8 +
      cnormSq (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U2)) / chainNormSq N d h * 4 := by
    rw [hTC_eq, cnormSq_smul, hnorm_inv, inv_mul_eq_div]
    have hnum : cnormSq (LmC^[h] (TC ω φ) +
          (((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z0) -
           ((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z1)) -
          (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U0) +
           ((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U1) +
           ((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U2))) ≤
        4 * cnormSq (LmC^[h] (TC ω φ)) +
        8 * cnormSq (((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z0)) +
        8 * cnormSq (((2 * h : ℕ) : ℂ) • (if h = 0 then 0 else LmC^[h - 1] Z1)) +
        8 * cnormSq (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U0)) +
        8 * cnormSq (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U1)) +
        4 * cnormSq (((h * (h - 1) : ℕ) : ℂ) • (if h < 2 then 0 else LmC^[h - 2] U2)) := by
      linarith only [hcomb, hc1, hc2, hc3, hc4]
    exact (div_le_div_of_nonneg_right hnum hCpos.le).trans_eq (by ring)
  have hfin : cnormSq (TC ω ψ) ≤
      256 * (cnormSq (TC ω φ) + ((h : ℝ) / N) * cnormSq (ZC ω φ) + ((h : ℝ) / N) ^ 2 * cnormSq (UC ω φ)) := by
    have ht0 := cnormSq_nonneg (TC ω φ)
    have hz0 := mul_nonneg (show 0 ≤ (h : ℝ) / N by positivity) (cnormSq_nonneg (ZC ω φ))
    have hu0 := mul_nonneg (sq_nonneg ((h : ℝ) / N)) (cnormSq_nonneg (UC ω φ))
    linarith only [htot, hT1, hZ0_p, hZ1_p, hU0_p, hU1_p, hU2_p, ht0, hz0, hu0]
  calc cnormSq (TC ω ψ) / (N : ℝ)
      ≤ (256 * (cnormSq (TC ω φ) + ((h : ℝ) / N) * cnormSq (ZC ω φ) +
          ((h : ℝ) / N) ^ 2 * cnormSq (UC ω φ))) / (N : ℝ) :=
        div_le_div_of_nonneg_right hfin hNp.le
    _ = 256 * (cnormSq (TC ω φ) / (N : ℝ) +
          ((h : ℝ) / N) * (cnormSq (ZC ω φ) / (N : ℝ)) +
          ((h : ℝ) / N) ^ 2 * (cnormSq (UC ω φ) / (N : ℝ))) := by ring

/-- Exact average twist energy bound:
`(hFormC (twistC ω+ ψ) + hFormC (twistC ω- ψ)) / 2 ≤ hFormC ψ + gap l * p * cnormSq ψ`! -/
lemma twistC_energy_avg {l p : ℕ} {ψ : CState l} (hsupp : ∀ A, A.card ≠ p → ψ A = 0) :
    let ωp : X (torus l) → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * ((x 0).val : ℂ) / R l)
    let ωm : X (torus l) → ℂ := fun x => Complex.exp (-(2 * Real.pi * Complex.I * ((x 0).val : ℂ) / R l))
    (hFormC (twistC ωp ψ) + hFormC (twistC ωm ψ)) / 2 ≤
      hFormC ψ + FerroSpinGap.gap l * (p : ℝ) * cnormSq ψ := by
  intro ωp ωm
  have hnorm_p : ∀ x, ‖ωp x‖ = 1 := fun x => by
    dsimp [ωp]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((x 0).val : ℂ) / (R l : ℂ) =
        Complex.I * ((2 * Real.pi * ((x 0).val : ℝ) / R l : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  have hnorm_m : ∀ x, ‖ωm x‖ = 1 := fun x => by
    dsimp [ωm]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I * ((x 0).val : ℂ) / (R l : ℂ)) =
        Complex.I * ((-(2 * Real.pi * ((x 0).val : ℝ) / R l) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  have hpn_p : ∀ A : Config (torus l), ‖∏ x ∈ A, ωp x‖ = 1 := fun A => by
    rw [norm_prod]; exact Finset.prod_eq_one fun x _ => hnorm_p x
  have hpn_m : ∀ A : Config (torus l), ‖∏ x ∈ A, ωm x‖ = 1 := fun A => by
    rw [norm_prod]; exact Finset.prod_eq_one fun x _ => hnorm_m x
  set θ : ℝ := 2 * Real.pi / R l
  have havg_ph : ∀ (a b : ℂ),
      (‖Complex.exp (Complex.I * θ) * a - b‖ ^ 2 + ‖Complex.exp (-(Complex.I * θ)) * a - b‖ ^ 2) / 2 ≤
      ‖a - b‖ ^ 2 + (1 - Real.cos θ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b => by
    have hsq : ∀ (φ : ℝ), ‖Complex.exp (Complex.I * φ) * a - b‖ ^ 2 =
        ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * ((Complex.exp (Complex.I * φ) * a) * star b).re := fun φ => by
      have hns : ∀ u v : ℂ, Complex.normSq (u - v) = Complex.normSq u + Complex.normSq v - 2 * (u * star v).re :=
        fun u v => by rw [Complex.normSq_sub]; simp [Complex.mul_re, Complex.normSq_apply]
      rw [← Complex.normSq_eq_norm_sq, hns, Complex.normSq_mul,
        Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_I_mul_ofReal, one_pow, one_mul,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have hcos : ((Complex.exp (Complex.I * θ) * a) * star b).re +
        ((Complex.exp (-(Complex.I * θ)) * a) * star b).re = 2 * Real.cos θ * (a * star b).re := by
      rw [← Complex.add_re, ← add_mul, ← add_mul]
      have he : Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)) = (2 * Real.cos θ : ℝ) := by
        rw [show Complex.I * θ = (θ : ℂ) * Complex.I by ring,
          show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I,
          show ((-θ : ℝ) : ℂ) = -(θ : ℂ) by push_cast; rfl,
          Complex.cos_neg, Complex.sin_neg]; push_cast; ring
      rw [he, mul_assoc, Complex.re_ofReal_mul]
    have hsq_ab : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * star b).re := by
      have := hsq 0; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at this; exact this
    have hre_bd : (a * star b).re ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
      have h1 : (a * star b).re ≤ ‖a * star b‖ := Complex.re_le_norm _
      rw [norm_mul, Complex.star_def, Complex.norm_conj] at h1
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have hsq_m := hsq (-θ)
    rw [show Complex.I * ((-θ : ℝ) : ℂ) = -(Complex.I * θ) by push_cast; ring] at hsq_m
    rw [hsq θ, hsq_m]
    nlinarith only [hcos, hsq_ab, hre_bd, sub_nonneg.mpr (Real.cos_le_one θ)]
  have hω_step : ∀ (x : X (torus l)) (i : Fin 3),
      (ωp (tip (l := torus l) (x, i)) = (if i = 0 then Complex.exp (Complex.I * θ) else 1) * ωp x ∧
       ωm (tip (l := torus l) (x, i)) = (if i = 0 then Complex.exp (-(Complex.I * θ)) else 1) * ωm x) := by
    intro x i; by_cases hi : i = 0
    · subst hi; simp only [ite_true]
      have hval : ((tip (l := torus l) (x, 0) 0).val : ℂ) = ((x 0).val : ℂ) + 1 ∨
          ((tip (l := torus l) (x, 0) 0).val : ℂ) = ((x 0).val : ℂ) + 1 - R l := by
        have htip0 : tip (l := torus l) (x, 0) 0 = x 0 + (1 : ZMod (l + 3)) := rfl
        rw [htip0]
        have hlt : (x 0).val < l + 3 := ZMod.val_lt (x 0)
        by_cases hlast : (x 0).val + 1 < l + 3
        · left
          have h1 : x 0 + (1 : ZMod (l + 3)) = (((x 0).val + 1 : ℕ) : ZMod (l + 3)) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          rw [h1, ZMod.val_natCast_of_lt hlast]; push_cast; rfl
        · right
          have h1 : x 0 + (1 : ZMod (l + 3)) = 0 := by
            have he : ((x 0).val + 1 : ℕ) = l + 3 := by omega
            have hc : x 0 + (1 : ZMod (l + 3)) = (((x 0).val + 1 : ℕ) : ZMod (l + 3)) := by
              rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
            rw [hc, he, ZMod.natCast_self]
          rw [h1, ZMod.val_zero]; unfold R; push_cast
          have hlast' : ((x 0).val : ℂ) + 1 = (l : ℂ) + 3 := by
            exact_mod_cast (by omega : (x 0).val + 1 = l + 3)
          linear_combination -hlast'
      have hRne : (R l : ℂ) ≠ 0 := by exact_mod_cast (R_pos l).ne'
      constructor
      · dsimp [ωp, θ]; rw [← Complex.exp_add]
        rcases hval with h | h <;> rw [h]
        · congr 1; push_cast; ring
        · rw [show 2 * (Real.pi : ℂ) * Complex.I * (((x 0).val : ℂ) + 1 - R l) / R l =
              2 * Real.pi * Complex.I * (((x 0).val : ℂ) + 1) / R l - 2 * Real.pi * Complex.I by
                field_simp [hRne],
            Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]; congr 1; push_cast; ring
      · dsimp [ωm, θ]; rw [← Complex.exp_add]
        rcases hval with h | h <;> rw [h]
        · congr 1; push_cast; ring
        · rw [show -(2 * (Real.pi : ℂ) * Complex.I * (((x 0).val : ℂ) + 1 - R l) / R l) =
              -(2 * Real.pi * Complex.I * (((x 0).val : ℂ) + 1) / R l) + 2 * Real.pi * Complex.I by
                field_simp [hRne]; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; congr 1; push_cast; ring
    · have h0 : tip (l := torus l) (x, i) 0 = x 0 := by change x 0 + (if 0 = i then 1 else 0) = x 0; simp [Ne.symm hi]
      simp [ωp, ωm, hi, h0]
  have hterm_le : ∀ (e : E (torus l)) (A : Config (torus l)),
      (‖twistC ωp ψ (exchange e A) - twistC ωp ψ A‖ ^ 2 +
       ‖twistC ωm ψ (exchange e A) - twistC ωm ψ A‖ ^ 2) / 2 ≤
      ‖ψ (exchange e A) - ψ A‖ ^ 2 +
        (if e.2 = 0 ∧ ((e.1 ∈ A ∧ tip e ∉ A) ∨ (e.1 ∉ A ∧ tip e ∈ A)) then
          FerroSpinGap.gap l * (‖ψ (exchange e A)‖ ^ 2 + ‖ψ A‖ ^ 2) else 0) := by
    rintro ⟨ex, ei⟩ A
    dsimp only
    have hpull : ∀ (ω : X (torus l) → ℂ) (hA : ‖∏ z ∈ A, ω z‖ = 1) (u : ℂ),
        (∏ z ∈ exchange (ex, ei) A, ω z) = u * (∏ z ∈ A, ω z) →
        ‖twistC ω ψ (exchange (ex, ei) A) - twistC ω ψ A‖ = ‖u * ψ (exchange (ex, ei) A) - ψ A‖ := fun ω hA u hu => by
      unfold twistC
      rw [hu, show u * (∏ z ∈ A, ω z) * ψ (exchange (ex, ei) A) - (∏ z ∈ A, ω z) * ψ A =
          (∏ z ∈ A, ω z) * (u * ψ (exchange (ex, ei) A) - ψ A) by ring, norm_mul, hA, one_mul]
    have hnorm_ex_p := hnorm_p ex
    have hnorm_ex_m := hnorm_m ex
    by_cases hsame : (ex ∈ A ∧ tip (ex, ei) ∈ A) ∨ (ex ∉ A ∧ tip (ex, ei) ∉ A)
    · have hex : exchange (ex, ei) A = A := by
        ext z; simp only [exchange, Finset.mem_image, Equiv.swap_apply_def]
        rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · constructor
          · rintro ⟨w, hw, rfl⟩; split_ifs <;> assumption
          · intro hz
            by_cases hze : z = ex
            · exact ⟨tip (ex, ei), h2, by rw [hze]; by_cases ht : tip (ex, ei) = ex <;> simp [ht]⟩
            · by_cases hzt : z = tip (ex, ei)
              · exact ⟨ex, h1, by rw [hzt]; simp⟩
              · exact ⟨z, hz, by simp [hze, hzt]⟩
        · constructor
          · rintro ⟨w, hw, rfl⟩; split_ifs with hwe hwt
            · exact absurd (hwe ▸ hw) h1
            · exact absurd (hwt ▸ hw) h2
            · exact hw
          · intro hz
            exact ⟨z, hz, by simp [show z ≠ ex from fun he => h1 (he ▸ hz),
              show z ≠ tip (ex, ei) from fun ht => h2 (ht ▸ hz)]⟩
      rw [hex]
      have hno : ¬(ei = 0 ∧ ((ex ∈ A ∧ tip (ex, ei) ∉ A) ∨ (ex ∉ A ∧ tip (ex, ei) ∈ A))) := by
        rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · rcases hsame with ⟨_, ht⟩ | ⟨hne, _⟩
          · exact h2 ht
          · exact hne h1
        · rcases hsame with ⟨he, _⟩ | ⟨_, hnt⟩
          · exact h1 he
          · exact hnt h2
      rw [ite_eq_right hno, add_zero, show (‖twistC ωp ψ A - twistC ωp ψ A‖ ^ 2 +
          ‖twistC ωm ψ A - twistC ωm ψ A‖ ^ 2) / 2 = 0 by simp,
        show ‖ψ A - ψ A‖ ^ 2 = 0 by simp]
    · have hcase : (ex ∈ A ∧ tip (ex, ei) ∉ A) ∨ (ex ∉ A ∧ tip (ex, ei) ∈ A) := by
        by_cases h1 : ex ∈ A <;> by_cases h2 : tip (ex, ei) ∈ A
        · exact absurd (Or.inl ⟨h1, h2⟩) hsame
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (Or.inr ⟨h1, h2⟩) hsame
      have hrat_in : ∀ (ω : X (torus l) → ℂ) (c : ℂ), ω (tip (ex, ei)) = c * ω ex →
          ex ∈ A → tip (ex, ei) ∉ A → (∏ z ∈ exchange (ex, ei) A, ω z) = c * (∏ z ∈ A, ω z) := by
        intro ω c hc h1 h2
        have hex : exchange (ex, ei) A = insert (tip (ex, ei)) (A.erase ex) := by
          ext z; simp only [exchange, Finset.mem_image, Finset.mem_insert, Finset.mem_erase, Equiv.swap_apply_def]
          constructor
          · rintro ⟨w, hw, rfl⟩; split_ifs with hwe hwt
            · left; rfl
            · exact absurd (hwt ▸ hw) h2
            · right; exact ⟨hwe, hw⟩
          · rintro (rfl | ⟨hz1, hz2⟩)
            · exact ⟨ex, h1, by simp⟩
            · by_cases hzt : z = tip (ex, ei)
              · exact absurd (hzt ▸ hz2) h2
              · exact ⟨z, hz2, by simp [hz1, hzt]⟩
        rw [hex, Finset.prod_insert (by simp only [Finset.mem_erase, not_and]; intro _; exact h2),
          ← Finset.mul_prod_erase A ω h1, hc]; ring
      have hrat_out : ∀ (ω : X (torus l) → ℂ) (c : ℂ), c ≠ 0 → ω (tip (ex, ei)) = c * ω ex → ‖ω ex‖ = 1 →
          ex ∉ A → tip (ex, ei) ∈ A → (∏ z ∈ exchange (ex, ei) A, ω z) = c⁻¹ * (∏ z ∈ A, ω z) := by
        intro ω c hc0' hc hn h1 h2
        have he0 : ω ex ≠ 0 := by intro h; rw [h, norm_zero] at hn; norm_num at hn
        have hex : exchange (ex, ei) A = insert ex (A.erase (tip (ex, ei))) := by
          ext z; simp only [exchange, Finset.mem_image, Finset.mem_insert, Finset.mem_erase, Equiv.swap_apply_def]
          constructor
          · rintro ⟨w, hw, rfl⟩; split_ifs with hwe hwt
            · exact absurd (hwe ▸ hw) h1
            · left; rfl
            · right; exact ⟨hwt, hw⟩
          · rintro (hze | ⟨hz1, hz2⟩)
            · exact ⟨tip (ex, ei), h2, by rw [hze]; simp⟩
            · by_cases hze : z = ex
              · exact absurd (hze ▸ hz2) h1
              · exact ⟨z, hz2, by simp [hze, hz1]⟩
        have heq_p : (∏ z ∈ A.erase (tip (ex, ei)), ω z) * ω (tip (ex, ei)) = ∏ z ∈ A, ω z := by
          rw [mul_comm]; exact Finset.mul_prod_erase A ω h2
        rw [hex, Finset.prod_insert (by simp only [Finset.mem_erase, not_and]; intro _; exact h1),
          ← heq_p, hc]
        field_simp [he0, hc0']
      by_cases hi : ei = 0
      · rw [ite_eq_left ⟨hi, hcase⟩]
        have hs := hω_step ex ei
        rw [ite_eq_left hi, ite_eq_left hi] at hs
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hup := hrat_in ωp (Complex.exp (Complex.I * θ)) hs.1 h1 h2
          have hum := hrat_in ωm (Complex.exp (-(Complex.I * θ))) hs.2 h1 h2
          rw [hpull ωp (hpn_p A) (Complex.exp (Complex.I * θ)) hup,
            hpull ωm (hpn_m A) (Complex.exp (-(Complex.I * θ))) hum]
          exact havg_ph (ψ (exchange (ex, ei) A)) (ψ A)
        · have hup := hrat_out ωp (Complex.exp (Complex.I * θ)) (Complex.exp_ne_zero _) hs.1 hnorm_ex_p h1 h2
          have hum := hrat_out ωm (Complex.exp (-(Complex.I * θ))) (Complex.exp_ne_zero _) hs.2 hnorm_ex_m h1 h2
          rw [hpull ωp (hpn_p A) (Complex.exp (Complex.I * θ))⁻¹ hup,
            hpull ωm (hpn_m A) (Complex.exp (-(Complex.I * θ)))⁻¹ hum,
            ← Complex.exp_neg, ← Complex.exp_neg, neg_neg, add_comm]
          exact havg_ph (ψ (exchange (ex, ei) A)) (ψ A)
      · rw [ite_eq_right fun hc => hi hc.1, add_zero]
        have hs := hω_step ex ei
        rw [ite_eq_right hi, ite_eq_right hi, one_mul, one_mul] at hs
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hp1 := hrat_in ωp 1 (by rw [one_mul]; exact hs.1) h1 h2
          have hm1 := hrat_in ωm 1 (by rw [one_mul]; exact hs.2) h1 h2
          rw [hpull ωp (hpn_p A) 1 hp1, hpull ωm (hpn_m A) 1 hm1]; simp
        · have hp1 := hrat_out ωp 1 one_ne_zero (by rw [one_mul]; exact hs.1) hnorm_ex_p h1 h2
          have hm1 := hrat_out ωm 1 one_ne_zero (by rw [one_mul]; exact hs.2) hnorm_ex_m h1 h2
          rw [inv_one] at hp1 hm1
          rw [hpull ωp (hpn_p A) 1 hp1, hpull ωm (hpn_m A) 1 hm1]; simp
  have hcnt : ∑ e : E (torus l), ∑ A : Config (torus l),
      (if e.2 = 0 ∧ ((e.1 ∈ A ∧ tip e ∉ A) ∨ (e.1 ∉ A ∧ tip e ∈ A)) then
        FerroSpinGap.gap l * (‖ψ (exchange e A)‖ ^ 2 + ‖ψ A‖ ^ 2) else 0) ≤
      4 * FerroSpinGap.gap l * (p : ℝ) * cnormSq ψ := by
    have hgap_nn : 0 ≤ FerroSpinGap.gap l := le_trans (by positivity) (gap_bounds l).1
    have hdir : ∑ e : E (torus l), ∑ A : Config (torus l),
        (if e.2 = 0 ∧ ((e.1 ∈ A ∧ tip e ∉ A) ∨ (e.1 ∉ A ∧ tip e ∈ A)) then
          FerroSpinGap.gap l * (‖ψ (exchange e A)‖ ^ 2 + ‖ψ A‖ ^ 2) else 0) =
        FerroSpinGap.gap l * ∑ x : X (torus l), ∑ A : Config (torus l),
          if (x ∈ A ∧ tip (l := torus l) (x, 0) ∉ A) ∨ (x ∉ A ∧ tip (l := torus l) (x, 0) ∈ A) then
            ‖ψ (exchange (x, 0) A)‖ ^ 2 + ‖ψ A‖ ^ 2 else 0 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (0 : Fin 3) (fun i _ hi => Finset.sum_eq_zero fun A _ => by simp [hi])
        (fun hm => absurd (Finset.mem_univ _) hm), Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => by
        by_cases h : (x ∈ A ∧ tip (l := torus l) (x, 0) ∉ A) ∨ (x ∉ A ∧ tip (l := torus l) (x, 0) ∈ A) <;> simp [h]
    rw [hdir]
    have hsw : ∀ x : X (torus l), ∑ A : Config (torus l),
        (if (x ∈ A ∧ tip (l := torus l) (x, 0) ∉ A) ∨ (x ∉ A ∧ tip (l := torus l) (x, 0) ∈ A) then
          ‖ψ (exchange (x, 0) A)‖ ^ 2 + ‖ψ A‖ ^ 2 else 0) =
        2 * ∑ A : Config (torus l),
          if (x ∈ A ∧ tip (l := torus l) (x, 0) ∉ A) ∨ (x ∉ A ∧ tip (l := torus l) (x, 0) ∈ A) then
            ‖ψ A‖ ^ 2 else 0 := fun x => by
      have h1 : ∑ A : Config (torus l),
          (if (x ∈ A ∧ tip (l := torus l) (x, 0) ∉ A) ∨ (x ∉ A ∧ tip (l := torus l) (x, 0) ∈ A) then
            ‖ψ (exchange (x, 0) A)‖ ^ 2 else 0) =
          ∑ A : Config (torus l),
          (if (x ∈ A ∧ tip (l := torus l) (x, 0) ∉ A) ∨ (x ∉ A ∧ tip (l := torus l) (x, 0) ∈ A) then
            ‖ψ A‖ ^ 2 else 0) :=
        Fintype.sum_equiv
          { toFun := exchange (x, 0), invFun := exchange (x, 0)
            left_inv := exchange_inv _, right_inv := exchange_inv _ } _ _ fun A => by
          have hm : (x ∈ exchange (x, 0) A ↔ tip (l := torus l) (x, 0) ∈ A) ∧
              (tip (l := torus l) (x, 0) ∈ exchange (x, 0) A ↔ x ∈ A) := by
            constructor
            · simp only [exchange, Finset.mem_image]; constructor
              · rintro ⟨w, hw, hwe⟩
                have hw' : w = tip (l := torus l) (x, 0) := by
                  have := congrArg (Equiv.swap x (tip (l := torus l) (x, 0))) hwe
                  simpa using this
                rwa [← hw']
              · intro ht; exact ⟨tip (l := torus l) (x, 0), ht, by simp⟩
            · simp only [exchange, Finset.mem_image]; constructor
              · rintro ⟨w, hw, hwe⟩
                have hw' : w = x := by
                  have := congrArg (Equiv.swap x (tip (l := torus l) (x, 0))) hwe
                  simpa using this
                rwa [← hw']
              · intro hx; exact ⟨x, hx, by simp⟩
          dsimp only [Equiv.coe_fn_mk]
          have hiff : ((x ∈ exchange (x, 0) A ∧ tip (l := torus l) (x, 0) ∉ exchange (x, 0) A) ∨
              (x ∉ exchange (x, 0) A ∧ tip (l := torus l) (x, 0) ∈ exchange (x, 0) A)) ↔
              ((x ∈ A ∧ tip (l := torus l) (x, 0) ∉ A) ∨ (x ∉ A ∧ tip (l := torus l) (x, 0) ∈ A)) := by
            rw [hm.1, hm.2]; tauto
          exact if_congr hiff.symm rfl rfl
      have hsplit : ∀ A : Config (torus l),
          (if (x ∈ A ∧ tip (l := torus l) (x, 0) ∉ A) ∨ (x ∉ A ∧ tip (l := torus l) (x, 0) ∈ A) then
            ‖ψ (exchange (x, 0) A)‖ ^ 2 + ‖ψ A‖ ^ 2 else 0) =
          (if (x ∈ A ∧ tip (l := torus l) (x, 0) ∉ A) ∨ (x ∉ A ∧ tip (l := torus l) (x, 0) ∈ A) then
            ‖ψ (exchange (x, 0) A)‖ ^ 2 else 0) +
          (if (x ∈ A ∧ tip (l := torus l) (x, 0) ∉ A) ∨ (x ∉ A ∧ tip (l := torus l) (x, 0) ∈ A) then
            ‖ψ A‖ ^ 2 else 0) := fun A => by split_ifs <;> simp
      simp_rw [hsplit, Finset.sum_add_distrib, h1]; ring
    simp_rw [hsw, ← Finset.mul_sum]
    have hocc : ∑ x : X (torus l), ∑ A : Config (torus l),
        (if (x ∈ A ∧ tip (l := torus l) (x, 0) ∉ A) ∨ (x ∉ A ∧ tip (l := torus l) (x, 0) ∈ A) then
          ‖ψ A‖ ^ 2 else 0) ≤ 2 * (p : ℝ) * cnormSq ψ := by
      calc _ ≤ ∑ x : X (torus l), ∑ A : Config (torus l),
              ((if x ∈ A then ‖ψ A‖ ^ 2 else 0) + (if tip (l := torus l) (x, 0) ∈ A then ‖ψ A‖ ^ 2 else 0)) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun A _ => by
              by_cases h1 : x ∈ A <;> by_cases h2 : tip (l := torus l) (x, 0) ∈ A <;> simp [h1, h2]
        _ = (∑ A, (∑ x : X (torus l), if x ∈ A then (1 : ℝ) else 0) * ‖ψ A‖ ^ 2) +
            (∑ A, (∑ x : X (torus l), if tip (l := torus l) (x, 0) ∈ A then (1 : ℝ) else 0) * ‖ψ A‖ ^ 2) := by
            simp_rw [Finset.sum_add_distrib]; congr 1 <;> (rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A _ => ?_; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp)
        _ = 2 * (p : ℝ) * cnormSq ψ := by
            have h1 : ∀ A : Config (torus l), (∑ x : X (torus l), if x ∈ A then (1 : ℝ) else 0) * ‖ψ A‖ ^ 2 = (p : ℝ) * ‖ψ A‖ ^ 2 := fun A => by
              by_cases hA : A.card = p
              · simp [Finset.card_filter, hA]
              · rw [hsupp A hA]; simp
            have h2 : ∀ A : Config (torus l), (∑ x : X (torus l), if tip (l := torus l) (x, 0) ∈ A then (1 : ℝ) else 0) * ‖ψ A‖ ^ 2 = (p : ℝ) * ‖ψ A‖ ^ 2 := fun A => by
              have hbij : (∑ x : X (torus l), if tip (l := torus l) (x, 0) ∈ A then (1 : ℝ) else 0) =
                  ∑ y : X (torus l), if y ∈ A then (1 : ℝ) else 0 :=
                Fintype.sum_equiv
                  { toFun := fun x => tip (l := torus l) (x, 0)
                    invFun := fun y i => if i = 0 then y 0 - 1 else y i
                    left_inv := fun x => funext fun i => by change (if i = 0 then x 0 + (if 0 = 0 then 1 else 0) - 1 else x i + (if i = 0 then 1 else 0)) = x i; by_cases hi : i = 0 <;> simp [hi]
                    right_inv := fun y => funext fun i => by change (if i = 0 then y 0 - 1 else y i) + (if i = 0 then 1 else 0) = y i; by_cases hi : i = 0 <;> simp [hi] }
                  _ _ fun _ => rfl
              rw [hbij]; exact h1 A
            simp_rw [h1, h2, ← Finset.mul_sum]; unfold cnormSq; ring
    nlinarith only [hocc, hgap_nn]
  unfold hFormC
  have hsum' := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => Finset.sum_le_sum fun A (_ : A ∈ Finset.univ) => hterm_le e A
  have hLHS_eq : (1 / 4 * ∑ e : E (torus l), ∑ A : Config (torus l), ‖twistC ωp ψ (exchange e A) - twistC ωp ψ A‖ ^ 2 +
        1 / 4 * ∑ e : E (torus l), ∑ A : Config (torus l), ‖twistC ωm ψ (exchange e A) - twistC ωm ψ A‖ ^ 2) / 2 =
      (1 / 4 : ℝ) * ∑ e : E (torus l), ∑ A : Config (torus l),
        (‖twistC ωp ψ (exchange e A) - twistC ωp ψ A‖ ^ 2 + ‖twistC ωm ψ (exchange e A) - twistC ωm ψ A‖ ^ 2) / 2 := by
    calc _ = (1 / 4 : ℝ) * ((∑ e, ∑ A, ‖twistC ωp ψ (exchange e A) - twistC ωp ψ A‖ ^ 2) +
            (∑ e, ∑ A, ‖twistC ωm ψ (exchange e A) - twistC ωm ψ A‖ ^ 2)) / 2 := by ring
      _ = (1 / 4 : ℝ) * (∑ e, ∑ A, (‖twistC ωp ψ (exchange e A) - twistC ωp ψ A‖ ^ 2 +
            ‖twistC ωm ψ (exchange e A) - twistC ωm ψ A‖ ^ 2)) / 2 := by simp_rw [Finset.sum_add_distrib]
      _ = (1 / 4 : ℝ) * ((∑ e, ∑ A, (‖twistC ωp ψ (exchange e A) - twistC ωp ψ A‖ ^ 2 +
            ‖twistC ωm ψ (exchange e A) - twistC ωm ψ A‖ ^ 2)) / 2) := by ring
      _ = _ := by congr 1; simp_rw [Finset.sum_div]
  rw [hLHS_eq]
  have hRHS_sum : ∑ e : E (torus l), ∑ A : Config (torus l),
        (‖ψ (exchange e A) - ψ A‖ ^ 2 +
          if e.2 = 0 ∧ ((e.1 ∈ A ∧ tip e ∉ A) ∨ (e.1 ∉ A ∧ tip e ∈ A)) then
            FerroSpinGap.gap l * (‖ψ (exchange e A)‖ ^ 2 + ‖ψ A‖ ^ 2) else 0) =
      (∑ e, ∑ A, ‖ψ (exchange e A) - ψ A‖ ^ 2) +
      (∑ e : E (torus l), ∑ A : Config (torus l),
        if e.2 = 0 ∧ ((e.1 ∈ A ∧ tip e ∉ A) ∨ (e.1 ∉ A ∧ tip e ∈ A)) then
          FerroSpinGap.gap l * (‖ψ (exchange e A)‖ ^ 2 + ‖ψ A‖ ^ 2) else 0) := by
    simp_rw [Finset.sum_add_distrib]
  rw [hRHS_sum] at hsum'
  linarith only [hsum', hcnt]

end LowerA2

end FerroHelix
