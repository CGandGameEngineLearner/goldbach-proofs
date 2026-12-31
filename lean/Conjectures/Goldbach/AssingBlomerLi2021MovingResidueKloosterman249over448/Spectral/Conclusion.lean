import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Hecke.Application
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Spectral.Reduction
import Conjectures.Goldbach.BlueHeckeSmallModulusSignPrefixes
-- SPDX-License-Identifier: Apache-2.0

/-! ### StageLift -/

/-!
A continuous frame version of the rational adelic lift. The level, central
character, cusp and finite Hecke arguments need no infinitesimal character.
Adapted from GaussianModel/FiniteCovers/CuspForms/Classical/{Defs,AdelicLift,Hecke}
in the Goldbach Delta port of constantterm/gln, Apache-2.0.

Includes source from constantterm/gln
https://github.com/constantterm/gln
Revision 9924a353b78b2920c20fdf585ae0e302d6206451
Apache License 2.0. See LICENSE. This is a source subset for the Goldbach Delta proofs.
Files adapted for this subset are marked in their headers. Original authors retain their rights.
-/

noncomputable section
namespace FiniteCoverTheory.Rational
open CongruenceSubgroup
open scoped MatrixGroups
structure Framed {N : ℕ} (χ : DirichletCharacter ℂ N) (Φ : Mat → ℂ) (a : ℕ → ℂ) : Prop where
  continuous {g : Mat} : 0 < g.det → ContinuousAt Φ g
  central {g : Mat} {t : ℝ} : 0 < g.det → 0 < t → Φ (t • g) = Φ g
  modular {γ : SL(2, ℤ)} {g : Mat} : γ ∈ Gamma0 N → 0 < g.det → Φ (toReal γ * g) = χ (γ 1 1) * Φ g
  ne_zero : ∃ g : Mat, 0 < g.det ∧ Φ g ≠ 0
  bounded : ∃ C, ∀ g : Mat, 0 < g.det → ‖Φ g‖ ≤ C
  cuspidal (γ : SL(2, ℤ)) {g : Mat} : 0 < g.det → ∫ t in (0 : ℝ)..N, Φ (toReal γ * (!![1, t; 0, 1] * g)) = 0
  hecke (p : ℕ) [Fact p.Prime] {g : Mat} : ¬p ∣ N → 0 < g.det →
    ∑ x : Option (ZMod p), x.elim (χ p) 1 * Φ (toReal (coset x) * g) = √p * a p * Φ g

open NumberField Matrix.GeneralLinearGroup RankTwoForms.Statement Automorphic.Example CongruenceSubgroup
open MeasureTheory hiding integral
open GaussianFoundations.Ideles hiding real level continuous_real
open scoped AdeleRing MatrixGroups
variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {Φ : Mat → ℂ} {φ : GL (Fin 2) 𝔸[ℚ] → ℂ} {a : ℕ → ℂ}
  {u : GL (Fin 2) 𝔸[ℚ]} {x : 𝔸[ℚ]}

theorem Framed.exists_lift (H : Framed χ Φ a) : ∃ φ, Lifts N Φ φ := by
  choose δ w k e using exists_level N
  refine ⟨fun g => Φ (part (w g)), fun γ u h => ?_⟩
  have {δ w} (k : w ∈ level N) (e : map rat γ * u = map rat δ * w) : Φ (part w) = Φ (part u) := by
    obtain rfl : w = map rat (δ⁻¹ * γ) * u := by rw [map_mul, mul_assoc, e, map_inv, inv_mul_cancel_left]
    rw [mul_mem_cancel_right h] at k
    obtain ⟨s, e⟩ := exists_modular k.1
    rw [← e, ← principal] at k ⊢
    obtain ⟨-, c, d⟩ := k
    rw [bar_principal] at c d
    rw [map_mul, part_principal, H.modular (Gamma0_mem.2 c) (det_part h.1), d, map_one, one_mul]
  exact this (k _) (e _)

namespace Lifts
variable (L : Lifts N Φ φ)
include L
variable (H : Framed χ Φ a)
include H

theorem frame_ne_zero : φ ≠ 0 := by
  obtain ⟨g, p, n⟩ := H.ne_zero
  obtain ⟨u, rfl, o⟩ := exists_real p
  rintro rfl
  exact n (L.eq (level_of_real o p)).symm

theorem frame_bounded : ∃ C, ∀ g, ‖φ g‖ ≤ C := H.bounded.imp fun C b g => by
  obtain ⟨δ, u, h, rfl⟩ := exists_level N g
  rw [L _ _ h]; exact b _ (det_part h.1)

theorem frame_continuous : Continuous φ := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨γ, u, h, rfl⟩ := exists_level N g
  have m := continuous_const_mul (map rat γ)⁻¹
  have p : Continuous part := Units.continuous_val.matrix_map continuous_real
  have c : ContinuousAt Φ (part u) := H.continuous (det_part h.1)
  refine (c.comp_of_eq (p.comp m).continuousAt (congrArg part (inv_mul_cancel_left ..))).congr
    (Filter.eventually_of_mem (((isOpen_level (N := N)).preimage m).mem_nhds (by simpa)) fun g k => ?_)
  exact (L γ _ k).symm.trans (congrArg φ (mul_inv_cancel_left ..))

theorem frame_triangular (h : u ∈ reduced) (z : bar N u 1 0 = 0) : χ (bar N u 1 1) * φ u = Φ (part u) := by
  obtain ⟨s, k⟩ := exists_principal N h
  have ⟨_, c, d⟩ := k
  have i := congrArg Matrix.det (bar_inv (N := N) h)
  rw [Matrix.det_one, Matrix.det_mul, Matrix.det_fin_two, z] at i
  simp only [bar_mul (u := principal s) (whole_of (modular_reduced s)) (whole_of h), Matrix.mul_apply, Fin.sum_univ_two, bar_principal, z] at c d
  have o : (s 1 0 : ZMod N) = 0 := by linear_combination bar N u 1 1 * (bar N u⁻¹).det * c - s 1 0 * i
  rw [o, zero_mul, zero_add, mul_comm] at d
  rw [← L.left (s.mapGL ℚ), ← principal, L.eq k, map_mul, part_principal, H.modular (Gamma0_mem.2 o) (det_part h), ← mul_assoc, ← map_mul, d,
    map_one, one_mul]

theorem frame_unit {z : 𝔸[ℚ]ˣ} (n : ∀ v, ‖ev v z.1‖ = 1) (p : 0 < real z) (g) : χ (res N z) * φ (scalar _ z * g) = φ g := by
  have r : scalar (Fin 2) z ∈ reduced := by apply reduced_of_det <;> simp [mem_whole, mem_integral.2 (n · |>.le), n, p]
  obtain ⟨δ, u, h, rfl⟩ := exists_level N g
  have := L.frame_triangular H (mul_mem r h.1)
  simp only [bar_mul (whole_of r) (whole_of h.1), bar_scalar, Matrix.diagonal_mul, h.2, mul_zero, mul_one, forall_const] at this
  rw [L _ _ h, ← mul_assoc, scalar_commute, mul_assoc, L.left, this, part_scalar, H.central (det_part h.1) p]

theorem frame_exists_central : ∃ ω : 𝔸[ℚ]ˣ →ₜ* Circle, ∀ z g, φ (scalar _ z * g) = ω z * φ g := by
  obtain ⟨g, n : φ g ≠ 0⟩ := Function.ne_iff.1 (L.frame_ne_zero H)
  have (z : 𝔸[ℚ]ˣ) : ∃ c : Circle, ∀ g, φ (scalar _ z * g) = c * φ g := by
    obtain ⟨w, rfl⟩ := det_surjective (n := Fin 2) z
    obtain ⟨γ, u, h, rfl⟩ := exists_reduced w
    have e := L.frame_unit H (z := u.det) (norm_det h) (mem_reduced.1 h).2.2
    have z := left_ne_zero_of_mul ((e g).trans_ne n)
    have o : ‖χ (res N u.det)‖ = 1 := χ.unit_norm_eq_one (not_not.1 (mt χ.map_nonunit z)).unit
    refine ⟨(⟨_, mem_sphere_zero_iff_norm.2 o⟩ : Circle)⁻¹, fun g => (eq_inv_mul_iff_mul_eq₀ z).2 ?_⟩
    rw [map_mul, map_mul, Matrix.GeneralLinearGroup.map_det, ← map_scalar, mul_assoc, L.left, e]
  choose ω e using this
  refine ⟨⟨.mk' ω fun z w => Circle.ext (mul_right_cancel₀ n ?_), continuous_induced_rng.2 ?_⟩, e⟩
  · rw [← e, map_mul, mul_assoc, e, e, Circle.coe_mul, mul_assoc]
  · have c : Continuous (scalar (Fin 2) (R := 𝔸[ℚ])) := .units_map _ (continuous_pi fun _ => continuous_id).matrix_diagonal
    exact (((L.frame_continuous H).comp (c.mul_const g)).div_const (φ g)).congr fun z => div_eq_of_eq_mul n (e z g)

theorem frame_horocycle (g) : ∃ r, ∀ x, ∫ t in (0 : ℝ)..N, φ (upperRightHom (r * atInfinity t + x) * g) = 0 := by
  obtain ⟨γ, z, u, h, rfl⟩ := exists_upper g
  obtain ⟨a, d⟩ : γ 0 0 ≠ 0 ∧ γ 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, z] using γ.det_ne_zero
  have swap (x) : upperRightHom x * map rat γ = map rat γ * upperRightHom (rat (γ 1 1 / γ 0 0) * x) := by
    have : rat (γ 0 0) * rat (γ 1 1 / γ 0 0) = rat (γ 1 1) := by rw [← map_mul, mul_div_cancel₀ _ a]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, z, ← mul_assoc, this, add_comm, mul_comm x, -Matrix.cons_mul]
  refine ⟨rat (γ 0 0 / γ 1 1), fun x => ?_⟩
  obtain ⟨b, m⟩ := exists_add_integral (rat (γ 1 1 / γ 0 0) * x)
  have w := mul_mem (upper_reduced (x := _ + rat b) m) h
  obtain ⟨s, k⟩ := exists_principal N w
  refine (intervalIntegral.integral_congr fun t _ => ?_).trans (H.cuspidal s (det_part w))
  have r : principal s ∈ reduced := modular_reduced s
  have n := upper_reduced (atInfinity_mem t)
  have o : bar N (upperRightHom (atInfinity t)) = 1 := by
    have := res_eq (N := N) (x := atInfinity t) (n := 0) fun v => by simp [atInfinity]
    ext i j; fin_cases i <;> fin_cases j <;> simp [bar, this]
  have := L (γ * upperRightHom (-b) * (s.mapGL ℚ)⁻¹) _ ⟨mul_mem r (mul_mem n w), by
    rw [bar_mul (whole_of r) (whole_of (mul_mem n w)), bar_mul (whole_of n) (whole_of w), o, one_mul, ← bar_mul (whole_of r) (whole_of w)]; exact k.2⟩
  rw [map_mul part, map_mul part, part_principal, part_upper, show real (atInfinity t) = t from real_withArch .., map_mul, map_inv, ← principal,
    mul_assoc, inv_mul_cancel_left] at this
  refine .trans (congrArg _ ?_) this
  rw [← mul_assoc, swap, mul_add, ← mul_assoc (rat _), ← map_mul, div_mul_div_cancel₀ a, div_self d, map_one, one_mul, map_mul, map_upper]
  simp only [mul_assoc, ← mul_assoc (upperRightHom _), ← AddChar.map_add_eq_mul]
  congr 3; rw [map_neg]; abel

theorem frame_cuspidal [MeasurableSpace (Solenoid ℚ)] [BorelSpace (Solenoid ℚ)] (μ : Measure (Solenoid ℚ)) [μ.IsAddHaarMeasure] (g) :
    ∫ x, φ (upperRightHom x.out * g) ∂μ = 0 := by
  obtain ⟨r, z⟩ := L.frame_horocycle H g
  have k := continuous_out L.left (L.frame_continuous H) g
  set Ψ := fun x : Solenoid ℚ => φ (upperRightHom x.out * g)
  let s (t : ℝ) : Solenoid ℚ := ↑(r * atInfinity t)
  have : Continuous s := QuotientAddGroup.continuous_mk.comp (continuous_const.mul (continuous_withArch (continuous_algebraMap ..) continuous_const))
  have := integral_integral_swap (μ := volume.restrict (Set.Icc (0 : ℝ) N)) (ν := μ.restrict .univ) (f := fun t x => Ψ (s t + x)) (by
    rw [Measure.prod_restrict]
    exact (k.comp (this.fst'.add continuous_snd)).continuousOn.integrableOn_compact' (isCompact_Icc.prod isCompact_univ) (measurableSet_Icc.prod .univ))
  have z (x) : ∫ t in Set.Icc (0 : ℝ) N, Ψ (s t + x) = 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← z x, intervalIntegral.integral_of_le N.cast_nonneg, integral_Icc_eq_integral_Ioc]
    exact congrArg _ (funext fun t => apply_out L.left (r * atInfinity t + x) g)
  simpa [z, integral_add_left_eq_self, Set.univ_inter, Real.volume_real_Icc_of_le (Nat.cast_nonneg N), NeZero.ne N] using this

end FiniteCoverTheory.Rational.Lifts
end

noncomputable section
namespace FiniteCoverTheory.Rational
open NumberField Matrix.GeneralLinearGroup RankTwoForms.Statement Automorphic.Example Function
open GaussianFoundations.Ideles hiding real level continuous_real
open scoped AdeleRing MatrixGroups
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {Φ : Mat → ℂ} {φ : GL (Fin 2) 𝔸[ℚ] → ℂ} {a : ℕ → ℂ}
  {u k : GL (Fin 2) 𝔸[ℚ]} {x : 𝔸[ℚ]} {v : Place ℚ} {ϖ : (v.adicCompletion ℚ)ˣ}
variable (unif : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ))
include unif
variable (out : ¬pnorm v ∣ N)
include out
variable [NeZero N]
namespace Lifts
variable (L : Lifts N Φ φ) (H : Framed χ Φ a)
include L H

theorem frame_uniformizer (g) : φ (scalar _ (atFin v ϖ) * g) = χ (pnorm v) * φ g := by
  let z := Units.map (rat : ℚ →* 𝔸[ℚ]) (inverse v) * atFin v ϖ
  have e : z.1 = rat (inverse v) * (atFin v ϖ).1 := rfl
  have n (w) : ‖ev w z.1‖ = 1 := by rw [e, map_mul, norm_mul, norm_inverse unif, inv_mul_cancel₀ (norm_ev_pos ..).ne']
  have r : pnorm v * res N z = 1 := by
    rw [← res_nat, ← res_mul (natCast_mem ..) (n · |>.le), e, ← mul_assoc, inverse, Units.val_mk0, mul_rat_inv, one_mul, res_atFin unif out]
  rw [← L.frame_unit H n (by rw [e, map_mul, real_atFin, mul_one]; exact real_inverse) g, ← mul_assoc, ← map_mul, r, map_one, one_mul, map_mul,
    ← map_scalar, mul_assoc, L.left]

theorem frame_step (h : u ∈ level N) {x} (w : (map rat (classical v x) * u * k).1 ∈ whole) (b : k.1.det = (atFin v ϖ).1)
    (s : ∀ i j, ‖ev v ((map rat (classical v x) * u * k).1 i j)‖ < 1) (one : part k = 1) (near : ∀ i j, (k.1 - 1) i j ∈ multiples ℚ N) :
    φ (u * k) = x.elim (χ (pnorm v)) 1 * Φ (toReal (coset x) * part u) := by
  have p := pnorm_pos v
  have n := norm_inverse unif
  have entry (i j) : (map rat (classical v x)).1 i j = coset x i j := by
    cases x <;> fin_cases i <;> fin_cases j <;> simp [classical, coset, -ZMod.natCast_val]
  have δ : (map rat (classical v x)).1 ∈ whole := mem_whole.2 fun i j => entry i j ▸ intCast_mem ..
  obtain ⟨m, e⟩ : ∃ m, m = map rat (scalar _ (inverse v)) * (map rat (classical v x) * u * k) := ⟨_, rfl⟩
  have val (i j) : m.1 i j = rat (inverse v) * (map rat (classical v x) * u * k).1 i j := by
    rw [e, map_scalar, Units.val_mul, coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul]; rfl
  have r : m ∈ reduced := by
    have d : m.1.det = rat (inverse v) ^ 2 * (rat (pnorm v) * u.1.det * (atFin v ϖ).1) := by
      simp only [e, Units.val_mul, Matrix.det_mul, det_map, det_classical, b]; congr 1; simp
    refine reduced_of_det (mem_whole.2 fun i j x => ?_) (fun x => ?_) ?_
    · rw [val, map_mul, norm_mul, n, inv_mul_le_one₀ (norm_ev_pos ..)]
      obtain rfl | e := eq_or_ne x v
      · rw [norm_self unif]; exact norm_lt_one_iff.1 (s i j)
      · rw [ev_other e, norm_one]; exact w i j x
    · have := norm_ev_pos x (atFin v ϖ)
      rw [d]; simp only [map_mul, map_pow, norm_mul, norm_pow, n, norm_prime unif, norm_det h.1]; field_simp
    · have := (mem_reduced.1 h.1).2.2
      have := real_inverse (v := v)
      rw [d]; simp only [map_mul, map_pow, real_atFin, map_natCast]; positivity
  have row (j) : pnorm v * bar N m 1 j = coset x 1 1 * bar N u 1 j := by
    have : pnorm v * bar N m 1 j = bar N (map rat (classical v x) * u * k) 1 j := by
      rw [← res_nat, bar, Matrix.map_apply, ← res_mul (natCast_mem ..) (whole_of r 1 j), val, ← mul_assoc, inverse, Units.val_mk0, mul_rat_inv, one_mul]; rfl
    rw [this, bar_mul (u := _ * u) (mul_mem δ (whole_of h.1)) (bar_eq_one near).1, (bar_eq_one near).2, mul_one, bar_mul δ (whole_of h.1),
      Matrix.mul_apply, bar]
    simp only [Matrix.map_apply, entry]; cases x <;> simp [coset]
  have c : IsUnit (pnorm v : ZMod N) := ZMod.isUnit_prime_of_not_dvd (prime_pnorm v) out
  have t := L.frame_triangular H r (c.mul_right_eq_zero.1 (by rw [row, h.2.1, mul_zero]))
  conv_rhs at t => rw [e, map_scalar, part_scalar, map_mul part, one, mul_one, map_mul part,
    show part (map rat (classical v x)) = toReal (coset x) by ext; rw [part_apply, entry]; simp]
  rw [H.central (by simpa using mul_pos p (det_part h.1)) (by exact real_inverse)] at t
  rw [← t, show φ m = φ (u * k) by rw [e, L.left, mul_assoc, L.left], ← mul_assoc]
  replace row := row 1
  rw [h.2.2] at row
  cases x
  · simp [← map_mul, row, coset]
  · simp [c.mul_left_cancel (c := 1) (row.trans (by simp [coset]))]

theorem frame_hecke (h : u ∈ level N) :
    ∑ᶠ b : 𝓞 ℚ ⧸ v.asIdeal, φ (u * upperRightHom (adeleAt v (digit v b.out)) * diagonalGL (atFin v ϖ) 1) +
      φ (u * diagonalGL 1 (atFin v ϖ)) = √(pnorm v) * a (pnorm v) * φ u := by
  obtain ⟨R, dom, zero⟩ := exists_graph v
  have := Fintype.ofFinite (𝓞 ℚ ⧸ v.asIdeal)
  obtain ⟨B, hB⟩ : ∃ B : 𝓞 ℚ ⧸ v.asIdeal → 𝔸[ℚ], ∀ b, adeleAt v (digit v b.out) = B b := ⟨_, fun _ => rfl⟩
  obtain ⟨n, π0⟩ := (dom _).1 (atFin_mem unif)
  obtain rfl := (zero _ _ π0).2 (norm_lt_one_iff.2 (norm_self unif).le)
  choose M m using fun i j => (dom _).1 (whole_of h.1 i j)
  have B1 (b) : B b ∈ integral ℚ := hB b ▸ adeleAt_mem (by rw [tower]; exact norm_int_le v b.out)
  have BN (b) := multiple_of_local out (B1 b) fun w n => by
    classical exact hB b ▸ Pi.single_eq_of_ne (M := fun w : Place ℚ => w.adicCompletion ℚ) n _
  choose ρ r using fun b => (dom (B b)).1 (B1 b)
  have inj : Injective ρ := fun a b e => by
    have := (zero (B a - B b) _ (sub_mem (r a) (r b))).1 (sub_eq_zero.2 e)
    rw [map_sub, ← hB, ← hB, ev_adeleAt, ev_adeleAt, ← map_sub, tower] at this
    simpa using Ideal.Quotient.eq.2 ((norm_int_lt_iff v _).1 this)
  obtain ⟨e, i, z⟩ := exists_pairing (M := .of M) fun e => (norm_det h.1 v).not_lt (by
    rw [Matrix.det_fin_two] at e ⊢; exact (zero _ _ (sub_mem (mul_mem (m 0 0) (m 1 1)) (mul_mem (m 0 1) (m 1 0)))).1 e)
  have mul {a b : GL (Fin 2) 𝔸[ℚ]} {A B : Matrix _ _ _} (p : ∀ i j, (a i j, A i j) ∈ R) (q : ∀ i j, (b i j, B i j) ∈ R) (i j) :
      ((a * b) i j, (A * B) i j) ∈ R := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; exact add_mem (mul_mem (p i 0) (q 0 j)) (mul_mem (p i 1) (q 1 j))
  have step {k x} := L.frame_step unif out H (k := k) (x := x) h
  have π1 := real_atFin (ϖ := ϖ)
  have πN := atFin_near unif out
  generalize atFin v ϖ = π at π0 π1 πN step ⊢
  let K (y : Option (𝓞 ℚ ⧸ v.asIdeal)) := y.elim (diagonalGL 1 π) fun b => upperRightHom (B b) * diagonalGL π 1
  rw [L.eq h, ← H.hecke _ out (det_part h.1), ← Fintype.sum_bijective _ ((i.comp (Option.map_injective inj)).bijective_of_nat_card_le (by
    rw [Finite.card_option, Finite.card_option, Nat.card_zmod, ← Ideal.absNorm_eq_natCard] <;> exact le_rfl)) (fun y => φ (u * K y)) _ fun y => ?_]
  · simp only [Fintype.sum_option, finsum_eq_sum_of_fintype, hB, K, Option.elim, mul_assoc, add_comm]
  have nat (n : ℕ) : ((n : 𝔸[ℚ]), (n : ZMod (pnorm v))) ∈ R := natCast_mem R n
  obtain ⟨n0, n1, np⟩ : (0, 0) ∈ R ∧ (1, 1) ∈ R ∧ ((pnorm v : 𝔸[ℚ]), 0) ∈ R := ⟨zero_mem R, one_mem R, by simpa only [ZMod.natCast_self] using nat (pnorm v)⟩
  have a (x) : ∀ i j, (map rat (classical v x) i j, row x i j) ∈ R := by
    cases x <;> simp [classical, row, n0, n1, np, -ZMod.natCast_val]
    next b => simpa only [ZMod.natCast_zmod_val] using nat b.val
  have k := mul (mul (a (e (y.map ρ))) (B := .of M) m) (b := K y) (B := column (y.map ρ)) (by cases y <;> simp [K, column, diagonalGL, n0, n1, π0, r])
  rw [z] at k
  refine step (mem_whole.2 fun i j => (dom _).2 ⟨_, k i j⟩) (by cases y <;> simp [K, diagonalGL]) (fun i j => (zero _ _ (k i j)).1 rfl)
    (Matrix.ext fun i j => ?_) fun i j => ?_ <;> cases y <;> fin_cases i <;> fin_cases j <;>
    simp [K, part_apply, diagonalGL, Matrix.mul_apply, π1, πN, BN]
  exact (real_congr (by rw [← hB]; rfl)).trans (map_zero _)

omit unif out in
theorem frame_exists_eigenform : ∃ f : Eigenform ℚ, f.φ = φ ∧ f.level = .span {(N : 𝓞 ℚ)} ∧
    ∀ v, f.α v + f.β v = a (pnorm v) ∧ f.α v * f.β v = χ (pnorm v) := by
  have (t d : ℂ) : ∃ α β, α + β = t ∧ α * β = d := by
    obtain ⟨s, e⟩ := IsAlgClosed.exists_eq_mul_self (t ^ 2 / 4 - d)
    exact ⟨t / 2 + s, t / 2 - s, by ring, by linear_combination e⟩
  choose α β e using fun v : Place ℚ => this (a (pnorm v)) (χ (pnorm v))
  obtain ⟨ω, c⟩ := L.frame_exists_central H
  refine ⟨{
    φ, ω, α, β, level := .span {(N : 𝓞 ℚ)}, ne_zero := L.frame_ne_zero H, continuous := L.frame_continuous H, bounded := L.frame_bounded H
    left := L.left, right := L.right, cuspidal := L.frame_cuspidal H
    central := fun z g => by rw [diagonalGL_self, c]
    level_ne_bot := by simp [NeZero.ne N]
    hecke := fun v ϖ n k g => ?_
    det := fun v ϖ n k => ?_ }, rfl, rfl, e⟩ <;> rw [dvd_level_iff] at n
  · obtain ⟨γ, u, r, rfl⟩ := exists_level N g
    have q := L.frame_hecke k n H r
    simp only [mul_assoc, L.left, e] at q ⊢
    exact q
  · obtain ⟨g, z : φ g ≠ 0⟩ := Function.ne_iff.1 (L.frame_ne_zero H)
    exact (e v).2.trans (mul_right_cancel₀ z ((L.frame_uniformizer k n H g).symm.trans (c _ g)))

end FiniteCoverTheory.Rational.Lifts

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
end

/-! ### StageArch -/

/-! Pass from determinant-one motions to real matrices of positive determinant. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
open FiniteCoverTheory.Rational
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}

def entries (g : Mat) : Chart := ((g 0 0,g 0 1),(g 1 0,g 1 1))

lemma disc_entries (g : Mat) : disc (entries g) = g.det := (Matrix.det_fin_two ..).symm

lemma entries_smul (g : Mat) (t : ℝ) : entries (t • g) = t • entries g := rfl

lemma entries_cont : Continuous entries := by unfold entries; fun_prop

lemma entries_deck (γ : SL(2,ℤ)) (g : Mat) :
    entries (toReal γ * g) = (deck γ).move (entries g) := by
  ext <;> simp [entries,deck,unpack,move,Matrix.mul_apply,Fin.sum_univ_two]

lemma entries_up (t : ℝ) (g : Mat) :
    entries (!![1,t;0,1] * g) = (up t).move (entries g) := by
  ext <;> simp [entries,up,move,Matrix.mul_apply,Fin.sum_univ_two]

lemma entries_coset (x : Option (ZMod p)) (g : Mat) :
    entries (toReal (coset x) * g) = rad p • (arm x).move (entries g) := by
  have h := rad_pos p
  ext <;> simp [entries,arm,move,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp

def extend (F : Motion → ℂ) (g : Mat) := F (reduceFrame (entries g))

lemma extend_exists (hf : F 1 ≠ F halfPoint) : ∃ g : Mat, 0 < g.det ∧ extend F g ≠ 0 := by
  have ha : ∃ g, F g ≠ 0 := by
    by_contra! h
    exact hf ((h 1).trans (h halfPoint).symm)
  obtain ⟨g,hg⟩ := ha
  refine ⟨(toG g).val,by change 0 < (toG g).det.val; rw [toG_det]; exact one_pos,?_⟩
  change F (reduceFrame (coords g)) ≠ 0
  rwa [frame_id]

lemma extend_modular (hm : Automorphic χ F) {γ : SL(2,ℤ)} {g : Mat}
    (hγ : γ ∈ Gamma0 N) (hg : 0 < g.det) :
    extend F (toReal γ * g) = χ (γ 1 1) * extend F g := by
  have h := show 0 < disc (entries g) by rwa [disc_entries]
  rw [extend,entries_deck,frame_equiv _ h]
  exact hm ⟨γ,hγ⟩ _

lemma extend_cuspidal (h : Cuspidal N F) (γ : SL(2,ℤ)) {g : Mat} (hg : 0 < g.det) :
    (∫ t in (0:ℝ)..N, extend F (toReal γ * (!![1,t;0,1] * g))) = 0 := by
  have hh := show 0 < disc (entries g) by rwa [disc_entries]
  refine Eq.trans ?_ (h γ (reduceFrame (entries g)))
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [extend,entries_deck,entries_up,frame_equiv _ (by rw [disc_move]; exact hh),
    frame_equiv _ hh,sectionFn]

lemma extend_prime (he : AtAll χ F a) {g : Mat} (hp : ¬p ∣ N) (hg : 0 < g.det) :
    ∑ x : Option (ZMod p), x.elim (χ p) 1 * extend F (toReal (coset x) * g) =
      (rad p:ℂ) * a p * extend F g := by
  have hh := show 0 < disc (entries g) by rwa [disc_entries]
  conv_rhs => rw [extend,←he p hp]
  refine sum_congr rfl fun x _ => ?_
  rw [badge_val,extend,entries_coset,frame_scale (by rw [disc_move]; exact hh) (rad_pos p),
    frame_equiv _ hh]

end MovingPlane.Hecke.Stage
end

/-! ### StageReady -/

/-! A bound at the unramified primes for rational adelic lifts suffices. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
open FiniteCoverTheory.Rational
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}

lemma extended_frame (hm : Automorphic χ F) (ht : Tame F) (he : AtAll χ F a)
    (hf : F 1 ≠ F halfPoint) (hp : ¬p ∣ N) (hk : 2 < ‖a p‖) :
    Framed χ (extend F) a := by
  obtain ⟨hu,K,hK⟩ := exceptional_form hm ht he hf hp hk
  refine ⟨?_,?_,fun h₁ h₂ => extend_modular hm h₁ h₂,extend_exists hf,⟨K,fun _ _ => hK _⟩,
    fun γ {_} hg => extend_cuspidal hu γ hg,fun _ _ {_} h₁ h₂ => extend_prime he h₁ h₂⟩
  · intro g hg
    exact ht.continuous.continuousAt.comp ((frame_cont (by rwa [disc_entries])).comp
      entries_cont.continuousAt)
  · intro g t hg ht
    rw [extend,entries_smul,frame_scale (by rwa [disc_entries]) ht,extend]

def RationalBound := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
  (Φ : Mat → ℂ) (a : ℕ → ℂ), Framed χ Φ a →
    ∀ (p : ℕ) [Fact p.Prime], ¬p ∣ N → ‖a p‖ ≤ 2

theorem single_of_rational (h : RationalBound) : Single (7/32) := by
  apply single
  intro N _ χ
  apply tempered_of_bound
  intro F a hm ht he hf p _ hp
  by_contra! hk
  exact hk.not_ge (h N χ _ a (extended_frame hm ht he hf hp hk) p hp)

end MovingPlane.Hecke.Stage
end

/-! ### StageSatake -/

/-! The Satake normalization of the adelic lift at a rational prime. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology


open NumberField Rat.HeightOneSpectrum RankTwoForms.Statement
open FiniteCoverTheory.Rational
open GaussianFoundations.Ideles hiding real level continuous_real

def Unitary := ∀ (f : Eigenform ℚ) (v : Place ℚ), ¬v.asIdeal ∣ f.level →
    ‖f.α v‖ = 1 ∧ ‖f.β v‖ = 1

theorem rational_of_unitary (h : Unitary) : RationalBound := by
  intro N _ χ Φ a H p hp hn
  obtain ⟨φ,L⟩ := H.exists_lift
  obtain ⟨f,_,hl,ha⟩ := L.frame_exists_eigenform H
  let v : Place ℚ := primesEquiv.symm ⟨p,hp.out⟩
  have hv : pnorm v = p := by
    rw [Automorphic.Example.pnorm_rat]
    exact congrArg Subtype.val (primesEquiv.apply_symm_apply ⟨p,hp.out⟩)
  have hu : ¬v.asIdeal ∣ f.level := by rwa [hl,dvd_level_iff,hv]
  obtain ⟨ha₀,hb₀⟩ := h f v hu
  rw [←hv,←(ha v).1]
  exact (norm_add_le ..).trans (by rw [ha₀,hb₀]; norm_num)

theorem critical (h : Unitary) : Single (7/32) :=
  single_of_rational (rational_of_unitary h)

end MovingPlane.Hecke.Stage
end

/-! ### StageFinal -/

/-! The two clauses follow from the unramified bound on rational cusp forms. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology


theorem of_unitary (h : Unitary) : MovingKloosterman.LiveAssing :=
  single_joint (critical h)

end MovingPlane.Hecke.Stage
end

/-! ### StageGlobal -/

/-! Unramified Ramanujan from the rank-two library and the two moving-residue estimates. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology


theorem rational_unitary : Unitary :=
  fun _ _ h => FiniteCoverTheory.Forms.AllPrimesCuspForms.ramanujan h

theorem assing : MovingKloosterman.LiveAssing := of_unitary rational_unitary

end MovingPlane.Hecke.Stage
end
