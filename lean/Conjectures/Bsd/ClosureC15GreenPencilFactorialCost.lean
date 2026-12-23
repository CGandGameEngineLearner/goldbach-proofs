import Conjectures.Bsd.ClosureExportTowerBridge.GeoB
import Conjectures.Bsd.ClosurePlaceCpNorm
import Conjectures.Bsd.ClosureRadcomCubeLaw.Compat

/-! Uses the verified theta section lemmas of @neckaero
(ClosureRadcomCubeLaw, CI job_534dfd9b1a0ae5dbb98d4efa),
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0479b4af81eb6205647984a4e0e15dfdc34bc789 .
The factorial divisibility and place norm estimates are derived directly. -/
noncomputable section
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedPlace
namespace GreenPencilFactorial

private lemma norm_cp_nat (p : Nat.Primes) (M : ℕ) :
    ‖(M : Cp p)‖ = ‖(M : Padic p.val)‖ := by
  simpa only [Int.cast_natCast] using Conjectures.Bsd.ClosurePlaceCpNorm p (M:ℤ)

private lemma norm_cp_le_one (p : Nat.Primes) (M : ℕ) : ‖(M : Cp p)‖ ≤ 1 := by
  rw [norm_cp_nat]
  simpa only [Int.cast_natCast] using Padic.norm_int_le_one (p := p.val) (M:ℤ)

private lemma norm_cp_pos (p : Nat.Primes) {M : ℕ} (hM : 0<M) : 0 < ‖(M : Cp p)‖ :=
  norm_pos_iff.mpr (by exact_mod_cast hM.ne')

private lemma norm_cp_small (p : Nat.Primes) (C : ℝ) (k M : ℕ) (hC : C ≤ (2:ℝ)^k)
    (hdiv : p.val^k ∣ M) : C*‖(M : Cp p)‖ ≤ 1 := by
  have hd : (p.val:ℤ)^k ∣ (M:ℤ) := by exact_mod_cast hdiv
  have h := (Padic.norm_int_le_pow_iff_dvd (p := p.val) (M:ℤ) k).mpr hd
  rw [Int.cast_natCast,← norm_cp_nat,zpow_neg,zpow_natCast] at h
  have hp : (0:ℝ)<p.val := by exact_mod_cast p.property.pos
  have hpow := pow_pos hp k
  have hu := mul_le_mul_of_nonneg_right h hpow.le
  rw [inv_mul_cancel₀ hpow.ne'] at hu
  have h2 : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  calc
    _ ≤ (p.val:ℝ)^k * ‖(M : Cp p)‖ :=
      mul_le_mul_of_nonneg_right (hC.trans (pow_le_pow_left₀ (by norm_num) h2 _)) (norm_nonneg _)
    _ ≤ 1 := by simpa only [mul_comm] using hu

private lemma fin_abs_nat {K : Type} [Field K] (p : Nat.Primes) (j : FinEmb K p) (M : ℕ) :
    (Place.fin ⟨p,j⟩).abs (M:K) = ‖(M : Cp p)‖ := by
  change ‖j (M:K)‖ = _
  rw [map_natCast]

private lemma arch_abs_nat {K : Type} [Field K] (j : Arch K) (M : ℕ) :
    (Place.arch j).abs (M:K) = (M:ℝ) := by
  change ‖j (M:K)‖ = _
  rw [map_natCast,Complex.norm_natCast]

private lemma of_mul_le_inv {C x : ℝ} (hx : 0<x) (h : C*x≤1) : C ≤ x⁻¹ := by
  apply le_of_mul_le_mul_right ?_ hx
  rwa [inv_mul_cancel₀ hx.ne']

end GreenPencilFactorial
open GreenPencilFactorial

theorem Conjectures.Bsd.ClosureC15GreenPencilFactorialCost : ∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (K : Type) [Field K] [CharZero K] (C : ℝ) (g : Conjectures.Bsd.SeedPlace.Place K → Conjectures.Bsd.SeedEcTower.Curve.Point E K → ℝ),
let D : ℤ := 4 * E.a ^ 3 + 27 * E.b ^ 2;
let B : ℕ := max 5 D.natAbs;
let bad : Set Nat.Primes := {p | p.val < 5 ∨ (p.val : ℤ) ∣ D};
let u : Conjectures.Bsd.SeedPlace.Place K → Conjectures.Bsd.SeedEcTower.Curve.Point E K → ℝ := fun v P => g v P ^ 2 * max (v.abs ((Conjectures.Bsd.SeedEcTower.Curve.Point.toProj (E := E) P).x)) (v.abs ((Conjectures.Bsd.SeedEcTower.Curve.Point.toProj (E := E) P).z ^ 2));
1 ≤ C →
(∀ (v : Conjectures.Bsd.SeedPlace.Place K) (P : Conjectures.Bsd.SeedEcTower.Curve.Point E K), 0 < g v P ∧ u v P ≤ C ∧ 1 ≤ C * u v P) →
(∀ (p : Nat.Primes), p ∉ bad → ∀ (j : Conjectures.Bsd.SeedPlace.FinEmb K p) (P : Conjectures.Bsd.SeedEcTower.Curve.Point E K), u (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, j⟩) P = 1) →
(bad.Finite ∧ ∀ p ∈ bad, p.val ≤ B) ∧
(Conjectures.Bsd.SeedEcTower.Curve.sx E K ∈ ((2 : ℕ) • Conjectures.Bsd.SeedEcTower.Curve.theta E K).sects ∧ (Conjectures.Bsd.SeedEcTower.Curve.sz E K)^2 ∈ ((2 : ℕ) • Conjectures.Bsd.SeedEcTower.Curve.theta E K).sects ∧ ∀ (R : Conjectures.Bsd.SeedEcTower.AG.LR K) (P : Conjectures.Bsd.SeedEcTower.Curve.Proj E R), IsUnit P.x ∨ IsUnit (P.z ^ 2)) ∧
(∃ k : ℕ, C ≤ (2:ℝ)^k) ∧
(∀ k : ℕ, C ≤ (2:ℝ)^k →
 let N : ℕ := (Nat.factorial B)^k;
 0 < N ∧ C ≤ (N : ℝ) ∧ (∀ p ∈ bad, p.val^k ∣ N ∧ C ≤ ‖(N : Conjectures.Bsd.SeedPlace.Cp p)‖⁻¹) ∧
 (∀ M : ℕ, 0 < M → N ∣ M →
   (∀ (j : Conjectures.Bsd.SeedPlace.Arch K) (P : Conjectures.Bsd.SeedEcTower.Curve.Point E K), u (Conjectures.Bsd.SeedPlace.Place.arch j) P ∈ Set.Icc ((M:ℝ)⁻¹) (M:ℝ)) ∧
   (∀ (p : Nat.Primes) (j : Conjectures.Bsd.SeedPlace.FinEmb K p) (P : Conjectures.Bsd.SeedEcTower.Curve.Point E K), u (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, j⟩) P ∈ Set.Icc ((Conjectures.Bsd.SeedPlace.Place.fin ⟨p, j⟩).abs (M : K)) (((Conjectures.Bsd.SeedPlace.Place.fin ⟨p, j⟩).abs (M : K))⁻¹)))) := by
  intro E K _ _ C g
  let D : ℤ := 4*E.a^3+27*E.b^2
  let B : ℕ := max 5 D.natAbs
  let bad : Set Nat.Primes := {p | p.val<5 ∨ (p.val:ℤ)∣D}
  let u (v : Place K) (P : E.Point K) : ℝ :=
    g v P ^ 2 * max (v.abs P.toProj.x) (v.abs (P.toProj.z ^ 2))
  dsimp only
  intro hC hall hgood
  have hCp : 0<C := by linarith
  have hB5 : 5≤B := le_max_left _ _
  have hB (p : Nat.Primes) (hp : p∈bad) : p.val≤B := by
    rcases hp with hp|hp
    · exact hp.le.trans hB5
    · have hd : p.val∣D.natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr hp)
      exact (Nat.le_of_dvd (Int.natAbs_pos.mpr E.disc) hd).trans (le_max_right _ _)
  have hf : bad.Finite := Set.Finite.of_injOn (t := Set.Iic B) (fun p hp => hB p hp)
    Subtype.val_injective.injOn (Set.finite_Iic B)
  refine ⟨⟨hf,hB⟩,⟨E.sx_mem K,AG.Line.pow_mem (E.sz_mem K) 2,?_⟩,?_,?_⟩
  · intro R P
    exact P.x_or_z.imp id (fun h => h.pow 2)
  · obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ)<2)
    exact ⟨k,hk.le⟩
  · intro k hk
    let N := B.factorial^k
    have hNp : 0<N := pow_pos (Nat.factorial_pos _) _
    have hfact : 2≤B.factorial := by
      have hh := Nat.factorial_le (show 2≤B by omega)
      norm_num at hh
      exact hh
    have hN : C≤(N:ℝ) := by
      apply hk.trans
      dsimp [N]
      push_cast
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hfact) _
    have hd (p : Nat.Primes) (hp : p∈bad) : p.val^k∣N :=
      pow_dvd_pow_of_dvd (Nat.dvd_factorial p.property.pos (hB p hp)) k
    refine ⟨hNp,hN,fun p hp => ⟨hd p hp,
      of_mul_le_inv (norm_cp_pos p hNp) (norm_cp_small p C k N hk (hd p hp))⟩,?_⟩
    intro M hM hNM
    have hMN : (N:ℝ)≤M := by exact_mod_cast Nat.le_of_dvd hM hNM
    have hCM := hN.trans hMN
    have hMp : 0<(M:ℝ) := by exact_mod_cast hM
    constructor
    · intro j P
      change u (Place.arch j) P ∈ Set.Icc ((M:ℝ)⁻¹) (M:ℝ)
      obtain ⟨_,hu,hl⟩ := hall (Place.arch j) P
      have hup : 0≤u (Place.arch j) P := by
        by_contra! hn
        have hh := mul_nonpos_of_nonneg_of_nonpos hCp.le hn.le
        linarith
      refine ⟨?_,hu.trans hCM⟩
      apply le_of_mul_le_mul_right ?_ hMp
      rw [inv_mul_cancel₀ hMp.ne']
      exact hl.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hCM hup)
    · intro p j P
      rw [fin_abs_nat]
      change u (Place.fin ⟨p,j⟩) P ∈ Set.Icc ‖(M:Cp p)‖ ‖(M:Cp p)‖⁻¹
      have hnorm := norm_cp_pos p hM
      by_cases hp : p∈bad
      · obtain ⟨_,hu,hl⟩ := hall (Place.fin ⟨p,j⟩) P
        have hsmall := norm_cp_small p C k M hk ((hd p hp).trans hNM)
        refine ⟨le_of_mul_le_mul_left (hsmall.trans hl) hCp,
          hu.trans (of_mul_le_inv hnorm hsmall)⟩
      · have hU := hgood p hp j P
        change u (Place.fin ⟨p,j⟩) P=1 at hU
        rw [hU]
        exact ⟨norm_cp_le_one p M,of_mul_le_inv hnorm (by simpa using norm_cp_le_one p M)⟩
