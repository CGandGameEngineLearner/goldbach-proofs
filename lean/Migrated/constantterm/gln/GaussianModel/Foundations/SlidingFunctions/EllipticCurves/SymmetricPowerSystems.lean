-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.SlidingFunctions.EllipticCurves.Motives
import GaussianModel.Foundations.SlidingFunctions.EllipticCurves.GoodReduction
import GaussianModel.Foundations.SlidingFunctions.EllipticCurves.SatoTateMeasures

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain Filter Topology Polynomial Systems
open Consequences (poles)
open Complex (I exp)

def symAngles (n : ℕ) (θ : ℝ) : Multiset ℂ := (Finset.range (n + 1)).val.map fun j : ℕ => exp ((n - 2 * j) * θ * I)

@[simp] theorem card_symAngles (n θ) : (symAngles n θ).card = n + 1 := by simp [symAngles]

theorem norm_symAngles (n θ) : ∀ z ∈ symAngles n θ, ‖z‖ = 1 := Multiset.forall_mem_map_iff.2 fun _ _ => by simp [Complex.norm_exp]

theorem sum_and_product {a : ℤ} {q : ℕ} {θ : ℝ} (h : a = 2 * √q * θ.cos) :
    a = √q * exp (θ * I) + √q * exp (-θ * I) ∧ q = √q * exp (θ * I) * (√q * exp (-θ * I)) := by
  constructor
  · rw [← mul_add, ← Complex.two_cos, ← Complex.ofReal_intCast, h]; push_cast; ring
  · rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.ofReal_mul, Real.mul_self_sqrt q.cast_nonneg]; simp

theorem sym_eq {A : Matrix (Fin 2) (Fin 2) ℂ} {a : ℤ} {q : ℕ} {θ : ℝ} (h : a = 2 * √q * θ.cos) (t : A.trace = a) (d : A.det = q) (n : ℕ) :
    (sym n A).charpoly.roots = (symAngles n θ).map (fun z : ℂ => (√q ^ n : ℝ) * z) ∧ ∃ b : ℤ, (sym n A).trace = b ∧ b = √q ^ n * character n θ := by
  obtain ⟨s, p⟩ := sum_and_product h
  have roots : (sym n A).charpoly.roots = (symAngles n θ).map (fun z : ℂ => (√q ^ n : ℝ) * z) := by
    refine .trans (congrArg _ ?_) (roots_multiset_prod_X_sub_C _)
    rw [charpoly_sym (t.trans s) (d.trans p), symAngles, Multiset.map_map, Multiset.map_map, ← Finset.prod_eq_multiset_prod, Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => congrArg (X - C ·) ?_
    simp only [mul_pow, Function.comp, Complex.ofReal_pow]
    rw [mul_mul_mul_comm, pow_sub_mul_pow _ i.is_le, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_sub i.is_le]
    ring_nf
  obtain ⟨b, e⟩ : ∃ b : ℤ, (sym n A).trace = b := by
    clear roots
    generalize √q * exp (θ * I) = α, √q * exp (-θ * I) = β at s p
    have succ (n) : (sym (n + 1) A).trace = α ^ (n + 1) + (sym n A).trace * β := by
      simp only [trace_sym (t.trans s) (d.trans p)]
      rw [Fin.sum_univ_succ]; simp [Finset.sum_mul, pow_succ, mul_assoc]
    have zero : (sym 0 A).trace = 1 := by simp [trace_sym (t.trans s) (d.trans p)]
    induction n using Nat.twoStepInduction with
    | zero => exact ⟨1, by rw [zero, Int.cast_one]⟩
    | one => exact ⟨a, by rw [succ, zero, s]; ring⟩
    | more n hb hc =>
      obtain ⟨b, hb⟩ := hb
      obtain ⟨c, hc⟩ := hc
      exact ⟨a * c - q * b, by push_cast; rw [← hb, ← hc, succ, succ, s, p]; ring⟩
  refine ⟨roots, b, e, ?_⟩
  rw [← Complex.intCast_re, ← e, Matrix.trace_eq_sum_roots_charpoly, roots, Multiset.sum_map_mul_left, Complex.re_ofReal_mul, Multiset.map_id', symAngles,
    ← Finset.sum_eq_multiset_sum]
  simp [character, Complex.exp_re]

theorem pow_ne {a : ℤ} {p j : ℕ} {α β : ℂ} (hp : p.Prime) (s : a = α + β) (m : p = α * β) (n : ¬(p : ℤ) ∣ a) (pos : 0 < j) : α ^ j ≠ β ^ j := fun e => by
  obtain ⟨a0, b0⟩ := mul_ne_zero_iff.1 (m ▸ Nat.cast_ne_zero.2 hp.ne_zero)
  have int {x y : ℂ} (e : x ^ j = y ^ j) (h : y ≠ 0) : IsIntegral ℤ (x / y + 1) :=
    (IsIntegral.of_pow pos (by simpa [div_pow, e, h] using isIntegral_one)).add isIntegral_one
  have := (int e b0).add (int e.symm a0)
  rw [show α / β + 1 + (β / α + 1) = algebraMap ℚ ℂ (a ^ 2 / p) by simp only [eq_ratCast]; push_cast; rw [s, m]; field_simp; ring,
    isIntegral_algebraMap_iff] at this
  obtain ⟨c, h⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  rw [eq_div_iff (Nat.cast_ne_zero.2 hp.ne_zero), eq_intCast] at h
  exact n ((Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow (n := 2) (Dvd.intro_left c (mod_cast h)))

theorem sqrt_pow (q n : ℕ) : (q : ℝ) ^ ((n : ℝ) / 2) = √q ^ n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul q.cast_nonneg]; ring_nf

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)
  (ρ : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) (θ : HeightOneSpectrum (𝓞 k) → ℝ)

structure HasTrace (𝔭 : HeightOneSpectrum (𝓞 k)) (a : ℤ) : Prop where
  inertia (σ) : InInertiaAt 𝔭 σ → ρ σ = 1
  trace {σ} : IsFrobAt 𝔭 σ → (ρ σ).trace = a
  det {σ} : IsFrobAt 𝔭 σ → (ρ σ).det = normOf 𝔭

def HasAngles : Prop := ∀ᶠ 𝔭 in cofinite, ∃ a, HasTrace ρ 𝔭 a ∧ a = 2 * √(normOf 𝔭) * (θ 𝔭).cos

variable [Calculus] {ρ θ}

theorem densityOne {s : Set (HeightOneSpectrum (𝓞 k))} (h : s ∈ cofinite) : DensityOne s := by
  have big := (h.image normOf).eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at big
  exact Densities.densityOne_iff.2 (usual_le_atTop (big.mono fun p n 𝔭 e => by_contra fun m => n ⟨𝔭, m, e⟩))

namespace HasAngles
variable (h : HasAngles ρ θ)
include h

theorem exists_system (n : ℕ) : ∃ S : System k ℓ, S.r = n + 1 ∧ (∀ σ, ι (S.ρ σ).trace = (sym n ((ρ σ).map ι)).trace) ∧ ∀ᶠ 𝔭 in cofinite,
    ((S.ρ (frobAt 𝔭)).charpoly.map ι).roots = (symAngles n (θ 𝔭)).map (fun z : ℂ => (√(normOf 𝔭) ^ n : ℝ) * z) ∧
      ι (S.ρ (frobAt 𝔭)).trace = (√(normOf 𝔭) ^ n * character n (θ 𝔭) : ℝ) := by
  have tr (σ) : ι (sym n (ρ σ)).trace = (sym n ((ρ σ).map ι)).trace := by rw [← sym_map, AddMonoidHom.map_trace]
  have key {𝔭 a σ} (t : HasTrace ρ 𝔭 a) (e : a = 2 * √(normOf 𝔭) * (θ 𝔭).cos) (f : IsFrobAt 𝔭 σ) := sym_eq (A := (ρ σ).map ι) e
    (by rw [← AddMonoidHom.map_trace, t.trace f, map_intCast]) ((ι.map_det _).symm.trans (by rw [t.det f, map_natCast])) n
  obtain ⟨S, r, e⟩ := Calculus.semisimplify ⟨(symHom n).comp ρ.1, continuous_sym.comp ρ.2⟩
    (h.mono fun 𝔭 ⟨_, t, _⟩ σ i => (congrArg (symHom n) (t.inertia σ i)).trans (map_one _))
    ⟨n / 2, n + 1, densityOne <| h.mono fun 𝔭 ⟨_, t, e⟩ σ f => by
      obtain ⟨-, b, e, e'⟩ := key t e f
      refine ⟨b, ι.injective ((tr σ).trans (by rw [e, map_intCast])), ?_⟩
      grw [e', sqrt_pow, abs_mul, abs_of_nonneg (by positivity), character, Finset.abs_sum_le_sum_abs, mul_comm]
      gcongr
      exact (Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _).trans (by simp)⟩
  have tr' (σ) := (congrArg ι (e σ).1).trans (tr σ)
  refine ⟨S, r, tr', h.mono fun 𝔭 ⟨_, t, c⟩ => ?_⟩
  obtain ⟨r, b, u, v⟩ := key t c (Ideals.isFrobAt_frobAt 𝔭)
  exact ⟨by rw [← r, (e _).2.1, ← sym_map, Matrix.charpoly_map]; rfl, by rw [tr', u, ← v]; rfl⟩

theorem det (σ) : (ρ σ).det = (cyclotomicCharacter Qbar ℓ σ.1.toRingEquiv).1 := by
  obtain ⟨ι⟩ : Nonempty (ℚ_[ℓ] →+* ℂ) := inferInstance
  obtain ⟨S, -⟩ := h.exists_system ι 0
  refine congrFun (ρ.2.matrix_det.ext_on (dense_frobenius (h.and S.eventually_goodAt))
    (continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[ℓ])).comp ((cyclotomicCharacter.continuous ℓ ℚ Qbar).comp continuous_subtype_val))) ?_) σ
  rintro σ ⟨𝔭, ⟨⟨_, t, -⟩, g⟩, -, f⟩
  rw [System.goodAt_iff] at g
  exact (t.det f).trans (ι.injective ((map_natCast ..).trans (cyclo_frobAt f g.inertia_le g.ne).symm))

theorem period : ∃ d ≤ 2, HasPeriod (ι.mapMatrix.toMonoidHom.comp ρ.1) d := by
  obtain ⟨σ, ⟨𝔭, ⟨⟨a, t, e⟩, big⟩, p, f⟩, ne⟩ := (dense_frobenius (h.and (finite_norm_le 4).eventually_cofinite_notMem)).exists_mem_open
    (isOpen_ne_fun (map_continuous ρ).matrix_trace (continuous_const (y := 0))) ⟨1, by simp⟩
  obtain ⟨s, m⟩ := sum_and_product e
  refine exists_period (g := σ) ((AddMonoidHom.map_trace ι (ρ σ)).symm.trans (by rw [t.trace f, map_intCast, s]))
    ((ι.map_det (ρ σ)).symm.trans (by rw [t.det f, map_natCast]; exact m)) fun j => pow_ne p s m fun d => ?_
  have le : (a : ℝ) ^ 2 ≤ 4 * normOf 𝔭 := by grw [e, mul_pow, Real.cos_sq_le_one]; norm_num [mul_pow]
  replace le : |a| ^ 2 ≤ 4 * normOf 𝔭 := by rw [sq_abs]; exact mod_cast le
  have := Int.le_abs_of_dvd (fun z => ne (by simp [t.trace f, z])) d
  have : (4 : ℤ) < normOf 𝔭 := mod_cast not_le.1 big
  nlinarith

end HasAngles
end GaussianFoundations.SlidingFunctions.Elliptic
