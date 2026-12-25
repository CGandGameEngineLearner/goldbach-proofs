import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/RankCircuits/{Place,Analytic/{Hartley,Tiling,Box,
   PNT,DirSeries,Zeta/{Split,Ideals,Period,Bessel,Poisson,Lattice,Point,
   Charge,Xi,Mellin,FreeEuler,Pr,Euler,Formula}}}.
   This port uses the frozen point type and measure, removes the custom
   arithmetic tactic, and transfers the Euler product and jet to ErUpperMegaB. -/

noncomputable section

/- Real coordinates for the archimedean embeddings. -/

section
namespace Conjectures.Bsd.ErXi

open NumberField Module

abbrev Arch (K : Type*) [Field K] := K →+* ℂ

variable {K : Type*} [Field K]

def hart (σ : Arch K) : K →+ ℝ where
  toFun x := (σ x).re + (σ x).im
  map_zero' := by simp
  map_add' := by intros; simp; ring

theorem hart_def (σ : Arch K) (x : K) : hart σ x = (σ x).re + (σ x).im := rfl

def har (σ : Arch K) : 𝓞 K →+ ℝ where
  toFun x := hart σ x
  map_zero' := by simp
  map_add' := by simp

theorem har_def (σ : Arch K) (x : 𝓞 K) : har σ x = hart σ x := rfl

theorem hart_star (σ : Arch K) (x : K) :
    hart (star σ) x = (σ x).re - (σ x).im := by
  simp [hart_def, sub_eq_add_neg]

theorem norm_sq_hart (σ : Arch K) (x : K) :
    ‖σ x‖ ^ 2 = (hart σ x ^ 2 + hart (star σ) x ^ 2) / 2 := by
  rw [hart_star, hart_def, Complex.sq_norm, Complex.normSq_apply]
  ring

variable [NumberField K]

private theorem sum_avg_star (f : Arch K → ℝ) :
    ∑ σ, f σ = ∑ σ, (f σ + f (star σ))/2 := by
  have h : ∑ σ, f (star σ) = ∑ σ, f σ := Equiv.sum_comp (star_involutive.toPerm _) f
  rw [← Finset.sum_div, Finset.sum_add_distrib, h]
  ring

theorem hart_pairing (x y : K) :
    ∑ σ : Arch K, hart σ x * hart (star σ) y = (Algebra.trace ℚ K (x*y) : ℝ) := by
  have h : (Algebra.trace ℚ K (x*y) : ℂ) = ∑ σ : Arch K, σ (x*y) := by
    simpa using (trace_eq_sum_embeddings ℂ (K := ℚ) (x := x*y)).trans
      (Equiv.sum_comp (RingHom.equivRatAlgHom K ℂ).symm (fun σ : Arch K ↦ σ (x*y)))
  rw [sum_avg_star, ← Complex.ratCast_re, h, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [star_star, hart_star, hart_star, hart_def, hart_def, map_mul, Complex.mul_re]
  ring

theorem sum_weight_hart_sq (x : K) (w : Arch K → ℝ) (hw : ∀ σ, w (star σ) = w σ) :
    ∑ σ : Arch K, w σ * hart σ x ^ 2 = ∑ σ : Arch K, w σ * ‖σ x‖ ^ 2 := by
  rw [sum_avg_star]
  apply Finset.sum_congr rfl
  intro σ _
  rw [norm_sq_hart, hw]
  ring

omit [NumberField K] in
theorem arch_star_ne [IsTotallyComplex K] (σ : Arch K) : star σ ≠ σ :=
  ComplexEmbedding.isReal_iff.not.mp (IsTotallyComplex.complexEmbedding_not_isReal σ)

variable (K)

def rdLog : ℝ := Real.log |(discr K : ℝ)| / finrank ℚ K

lemma rdLog_nonneg : 0 ≤ rdLog K :=
  div_nonneg
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K)))
    (by positivity)

lemma deg_cast_pos : 0 < (finrank ℚ K : ℝ) := by
  exact_mod_cast (finrank_pos (R := ℚ) (M := K))

lemma exp_rdLog : Real.exp (finrank ℚ K * rdLog K) = |(discr K : ℝ)| := by
  rw [rdLog, mul_div_cancel₀ _ (deg_cast_pos K).ne', Real.exp_log]
  exact abs_pos.mpr (by exact_mod_cast discr_ne_zero K)

end Conjectures.Bsd.ErXi
end

/- Lattice fundamental domains and the integration formula. -/

section
namespace Conjectures.Bsd.ErXi.HR

open Set MeasureTheory
open scoped ENNReal

variable {G E : Type*} [NormedAddCommGroup E] [MeasureSpace E]

structure Tiling (e : G → E) (v : ℝ) where
  base : Set E
  rad : ℝ
  one_le_rad : 1 ≤ rad
  norm_le_rad (y) : y ∈ base → ‖y‖ ≤ rad
  meas : MeasurableSet base
  vol : volume base = ENNReal.ofReal (Real.exp v)
  partitions (x : E) : ∃! g, x - e g ∈ base

namespace Tiling

variable {e : G → E} {v : ℝ} (T : Tiling e v)

def cell (g : G) : Set E := (fun x ↦ x - e g) ⁻¹' T.base

lemma cell_disjoint : Pairwise (Function.onFun Disjoint T.cell) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun {x} h h' ↦
    hne ((T.partitions x).unique h h')

variable [BorelSpace E] [Measure.IsAddRightInvariant (volume : Measure E)]

omit [Measure.IsAddRightInvariant (volume : Measure E)] in
lemma cell_meas (g : G) : MeasurableSet (T.cell g) :=
  T.meas.preimage (measurable_id'.sub_const _)

lemma cell_vol (g : G) : volume (T.cell g) = ENNReal.ofReal (Real.exp v) := by
  simpa [cell, sub_eq_add_neg] using T.vol

lemma finiteUnion_vol (s : Finset G) :
    volume (⋃ g ∈ s, T.cell g) = s.card * ENNReal.ofReal (Real.exp v) := by
  rw [measure_biUnion_finset _ (fun _ _ ↦ T.cell_meas _)]
  · simp [T.cell_vol]
  · exact fun _ _ _ _ hne ↦ T.cell_disjoint hne

lemma card_upper (s : Finset G) (b : Set E)
    (hs : ∀ g ∈ s, ∀ x, ‖x - e g‖ ≤ T.rad → x ∈ b) :
    s.card * ENNReal.ofReal (Real.exp v) ≤ volume b := by
  rw [← T.finiteUnion_vol]
  exact measure_mono (iUnion₂_subset fun g hg _ hx ↦ hs g hg _ (T.norm_le_rad _ hx))

lemma card_lower (s : Finset G) (b : Set E)
    (hs : ∀ x ∈ b, ∀ g, ‖x - e g‖ ≤ T.rad → g ∈ s) :
    volume b ≤ s.card * ENNReal.ofReal (Real.exp v) := by
  rw [← T.finiteUnion_vol]
  refine measure_mono fun x hx ↦ ?_
  obtain ⟨g, hg, -⟩ := T.partitions x
  exact mem_iUnion₂.mpr ⟨g, hs x hx g (T.norm_le_rad _ hg), hg⟩

lemma log_upper (s : Finset G) (hsne : s.Nonempty) (b : Set E)
    (hs : ∀ g ∈ s, ∀ x, ‖x - e g‖ ≤ T.rad → x ∈ b)
    (a : ℝ) (hb : volume b ≤ ENNReal.ofReal (Real.exp a)) :
    Real.log s.card + v ≤ a := by
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by exact_mod_cast hsne.card_pos)]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact (T.card_upper s b hs).trans hb

lemma log_lower (s : Finset G) (b : Set E)
    (hs : ∀ x ∈ b, ∀ g, ‖x - e g‖ ≤ T.rad → g ∈ s)
    (a : ℝ) (hb : ENNReal.ofReal (Real.exp a) ≤ volume b) :
    s.Nonempty ∧ a ≤ Real.log s.card + v := by
  have h : Real.exp a ≤ s.card * Real.exp v := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact hb.trans (T.card_lower s b hs)
  have hc : 0 < (s.card : ℝ) := pos_of_mul_pos_left ((Real.exp_pos _).trans_le h)
    (by positivity)
  refine ⟨Finset.card_pos.mp (by exact_mod_cast hc), ?_⟩
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log hc]

end Tiling

def Tiling.power {e : G → E} {v : ℝ} [SigmaFinite (volume : Measure E)]
    (T : Tiling e v) (ι : Type*) [Fintype ι] :
    Tiling (fun (g : ι → G) (i : ι) ↦ e (g i)) (Fintype.card ι * v) where
  base := univ.pi (fun _ ↦ T.base)
  rad := T.rad
  one_le_rad := T.one_le_rad
  norm_le_rad y hy := by
    rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans T.one_le_rad)]
    exact fun i ↦ T.norm_le_rad _ (hy i trivial)
  meas := MeasurableSet.univ_pi (fun _ ↦ T.meas)
  vol := by
    simp [volume_pi, Measure.pi_pi, T.vol, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
  partitions x := by
    choose g hg hu using fun i ↦ T.partitions (x i)
    exact ⟨g, fun i _ ↦ hg i, fun _ h ↦ funext fun i ↦ hu i _ (h i trivial)⟩

variable {ι : Type*} [Fintype ι]

theorem tiling_basis [DecidableEq ι] [AddCommGroup G] (e : ι → G →+ ℝ)
    (b : Module.Basis ι ℤ G) (v : ℝ)
    (h : |(Matrix.of fun i j ↦ e i (b j)).det| = Real.exp v) :
    ∃ T : Tiling (fun g i ↦ e i g) v, T.rad = 1 + ∑ j, ‖fun i ↦ e i (b j)‖ := by
  let A := Matrix.of fun i j ↦ e i (b j)
  have hA : |LinearMap.det (A.toLin')| = Real.exp v := by
    rwa [← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin']
  have hne : LinearMap.det A.toLin' ≠ 0 :=
    abs_pos.mp (hA ▸ Real.exp_pos _)
  let f := (A.toLin'.equivOfDetNeZero hne).toContinuousLinearEquiv
  have hf (g : G) : f.symm (fun i ↦ e i g) = fun j ↦ (b.equivFun g j : ℝ) := by
    apply f.injective
    rw [f.apply_symm_apply]
    obtain ⟨y, rfl⟩ := b.equivFun.symm.surjective g
    rw [b.equivFun.apply_symm_apply, Module.Basis.equivFun_symm_apply]
    funext i
    change _ = ∑ j, e i (b j) * (y j)
    simp [mul_comm]
  let U : Set (ι → ℝ) := univ.pi fun _ ↦ Ico 0 1
  have hrad : 0 ≤ ∑ j, ‖fun i ↦ e i (b j)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨⟨f.symm ⁻¹' U, 1 + ∑ j, ‖fun i ↦ e i (b j)‖, le_add_of_nonneg_right hrad,
    ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro y hy
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [← f.apply_symm_apply y, pi_norm_le_iff_of_nonneg hrad]
    intro i
    change ‖∑ j, e i (b j) * f.symm y j‖ ≤ _
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hj := hy j trivial
    rw [norm_mul, Real.norm_of_nonneg hj.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) hj.2.le).trans
      (norm_le_pi_norm (fun i ↦ e i (b j)) i)
  · exact (MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)).preimage f.symm.continuous.measurable
  · have heq : f.symm ⁻¹' U = f '' U := by
      ext y; constructor
      · exact fun hy ↦ ⟨_, hy, f.apply_symm_apply _⟩
      · rintro ⟨x, hx, rfl⟩
        simpa
    rw [heq]
    change volume (A.toLin' '' U) = _
    rw [Measure.addHaar_image_linearMap, hA]
    simp [U, volume_pi, Measure.pi_pi]
  · intro x
    simp only [mem_preimage, map_sub, hf, U, mem_univ_pi, Pi.sub_apply, mem_Ico, sub_nonneg,
      sub_lt_iff_lt_add', ← Int.floor_eq_iff]
    refine (existsUnique_congr ?_).mp (b.equivFun.bijective.existsUnique (fun i ↦ ⌊f.symm x i⌋))
    intro g
    rw [eq_comm, funext_iff]

end Conjectures.Bsd.ErXi.HR
end

section
namespace Conjectures.Bsd.ErXi.HR

open NumberField Module Real

variable {K : Type*} [Field K] [NumberField K]

lemma hart_det [DecidableEq (Arch K)] (b : Arch K → K) :
    |(Matrix.of fun σ i ↦ hart σ (b i)).det| ^ 2 = |(Algebra.discr ℚ b : ℝ)| := by
  let A := Matrix.of fun σ i ↦ hart σ (b i)
  let P : Equiv.Perm (Arch K) := star_involutive.toPerm _
  rw [Algebra.discr_def]
  change |A.det| ^ 2 = |(algebraMap ℚ ℝ) _|
  rw [RingHom.map_det]
  have heq : (algebraMap ℚ ℝ).mapMatrix (Algebra.traceMatrix ℚ b) =
      A.transpose * A.submatrix P id := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Matrix.map_apply, Matrix.mul_apply]
    exact (hart_pairing ..).symm
  rw [heq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_permute, abs_mul, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign P) with h | h <;> rw [h] <;> simp [sq]

def archIdx {ι : Type*} [Fintype ι] (b : Basis ι ℚ K) : ι ≃ Arch K :=
  Fintype.equivOfCardEq (((finrank_eq_card_basis b).symm.trans (Embeddings.card K ℂ).symm))

end Conjectures.Bsd.ErXi.HR
end

/- Ramification and inertia in a Galois extension. -/

section
namespace Conjectures.Bsd.ErXi.Zeta

open NumberField
variable (K : Type*) [Field K] [NumberField K]

def bp (p : Nat.Primes) : Ideal ℤ := Ideal.span {(p.val : ℤ)}

def efac (p : Nat.Primes) := (bp p).ramificationIdxIn (𝓞 K)
def ffac (p : Nat.Primes) := (bp p).inertiaDegIn (𝓞 K)
def gfac (p : Nat.Primes) := ((bp p).primesOver (𝓞 K)).ncard

instance bp_prime (p : Nat.Primes) : (bp p).IsPrime := by
  have h := Nat.prime_iff_prime_int.mp p.property
  exact (Ideal.span_singleton_prime h.ne_zero).mpr h

lemma bp_nonzero (p : Nat.Primes) : bp p ≠ ⊥ := by
  rw [bp, Ne, Ideal.span_singleton_eq_bot]
  exact (Nat.prime_iff_prime_int.mp p.property).ne_zero

variable [IsGalois ℚ K] (p : Nat.Primes)

lemma factor_count : efac K p * (ffac K p * gfac K p) = Module.finrank ℚ K := by
  rw [← mul_assoc, mul_comm]
  exact (Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (bp p) (𝓞 K) Gal(K/ℚ)).trans (IsGalois.card_aut_eq_finrank ℚ K)

private lemma pos : 0 < efac K p ∧ 0 < ffac K p ∧ 0 < gfac K p := by
  simp only [Nat.pos_iff_ne_zero, ← mul_ne_zero_iff, factor_count]
  exact Module.finrank_pos.ne'

lemma efac_pos : 0 < efac K p := (pos K p).1
lemma ffac_pos : 0 < ffac K p := (pos K p).2.1
lemma gfac_pos : 0 < gfac K p := (pos K p).2.2

abbrev Over := (bp p).primesOver (𝓞 K)
lemma finite_over : Finite (Over K p) := by
  exact (Set.finite_of_ncard_ne_zero (gfac_pos K p).ne').to_subtype

lemma norm_over (P : Over K p) : Ideal.absNorm P.1 = p.val ^ ffac K p := by
  rw [ffac, Ideal.inertiaDegIn_eq_inertiaDeg (bp p) P.1 Gal(K/ℚ)]
  have : P.1.LiesOver (Ideal.span {(p.val : ℤ)}) := P.property.2
  exact (Ideal.pow_inertiaDeg p.val P.1).symm

lemma ratGal : @IsGalois ℚ _ ℚ _ (DivisionRing.toRatAlgebra) := by
  exact IsGalois.self ℚ

local instance ratGalInst : IsGalois ℚ ℚ := ratGal

private lemma fac_rat : efac ℚ p = 1 ∧ ffac ℚ p = 1 ∧ gfac ℚ p = 1 := by
  simpa using factor_count ℚ p

lemma efac_rat : efac ℚ p = 1 := (fac_rat p).1
lemma ffac_rat : ffac ℚ p = 1 := (fac_rat p).2.1
lemma gfac_rat : gfac ℚ p = 1 := (fac_rat p).2.2

end Conjectures.Bsd.ErXi.Zeta
end

/- Ideal inversion, discriminant and integral representatives. -/

section
namespace Conjectures.Bsd.ErXi.Zeta

open NumberField Module Real
open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

abbrev FI := (FractionalIdeal (𝓞 K)⁰ K)ˣ

variable {K}

def mass (J : FI K) := log (FractionalIdeal.absNorm J.val)

lemma absNorm_pos (J : FI K) : 0 < (FractionalIdeal.absNorm J.val : ℝ) :=
  Rat.cast_pos.mpr (lt_of_le_of_ne' (FractionalIdeal.absNorm_nonneg _)
    (fun h ↦ J.ne_zero (FractionalIdeal.absNorm_eq_zero_iff.mp h)))

lemma mass_mul (J I : FI K) : mass (J * I) = mass J + mass I := by
  rw [mass, Units.val_mul, map_mul, Rat.cast_mul,
    log_mul (absNorm_pos J).ne' (absNorm_pos I).ne']
  rfl

lemma mass_inv (J : FI K) : mass J⁻¹ = -mass J := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mass_mul, inv_mul_cancel, mass, Units.val_one, map_one, Rat.cast_one, log_one]

def dual (J : FI K) : FI K :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ J.val)
    (FractionalIdeal.dual_ne_zero _ _ J.ne_zero)

lemma dual_dual (J : FI K) : dual (dual J) = J :=
  Units.ext (FractionalIdeal.dual_dual ..)

lemma dual_mul (J I : FI K) : dual (J * I) = dual J * I⁻¹ := by
  apply Units.ext
  simp only [dual, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [FractionalIdeal.dual_eq_mul_inv _ _ (J.val * I.val),
    FractionalIdeal.dual_eq_mul_inv _ _ J.val, mul_inv, ← mul_assoc]

lemma mass_dual (J : FI K) :
    mass (dual J) = -(finrank ℚ K * rdLog K) - mass J := by
  have hd : (dual (1 : FI K))⁻¹.val = ↑(differentIdeal ℤ (𝓞 K)) :=
    (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)).symm
  have h : mass ((dual (1 : FI K))⁻¹) = finrank ℚ K * rdLog K := by
    rw [mass, hd, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal K]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, ← exp_rdLog, log_exp]
  rw [mass_inv] at h
  have d := dual_mul 1 J
  rw [one_mul] at d
  rw [d, mass_mul, mass_inv, ← h]
  ring

def prin : Kˣ →* FI K where
  toFun x := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
  map_one' := Units.ext FractionalIdeal.spanSingleton_one
  map_mul' _ _ := Units.ext (FractionalIdeal.spanSingleton_mul_spanSingleton ..).symm

def archLog (x : Kˣ) (w : InfinitePlace K) := log (w x)

omit [NumberField K] in
lemma norm_place_pos (w : InfinitePlace K) (x : Kˣ) : 0 < w x :=
  w.val.pos x.ne_zero

lemma mass_prin (x : Kˣ) :
    mass (prin x) = ∑ w, w.mult * archLog x w := by
  change log ↑(FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K))) = _
  rw [FractionalIdeal.absNorm_span_singleton, ← InfinitePlace.prod_eq_abs_norm,
    log_prod (fun w _ ↦ (pow_pos (norm_place_pos w x) _).ne')]
  simp_rw [log_pow]
  rfl

lemma prin_le (x : Kˣ) (J : FI K) : prin x ≤ J ↔ (x : K) ∈ J.val :=
  FractionalIdeal.spanSingleton_le_iff_mem

lemma one_le_div (J I : FI K) : 1 ≤ J / I ↔ I ≤ J := by
  change (1 : FractionalIdeal (𝓞 K)⁰ K) ≤ (J / I).val ↔ I.val ≤ J.val
  rw [Units.val_div_eq_div_val, FractionalIdeal.le_div_iff_mul_le I.ne_zero, one_mul]

lemma one_le_inv (J : FI K) : 1 ≤ J⁻¹ ↔ J ≤ 1 := by rw [← one_div, one_le_div]

abbrev II (K : Type*) [Field K] := (Ideal (𝓞 K))⁰

def fromII (I : II K) : FI K :=
  Units.mk0 _ (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero I.property))

def entire : II K ≃ {J : FI K // 1 ≤ J} :=
  Equiv.ofBijective (fun I ↦ ⟨(fromII I)⁻¹, (one_le_inv _).mpr FractionalIdeal.coeIdeal_le_one⟩)
    (by
      constructor
      · intro I J h
        exact Subtype.ext (FractionalIdeal.coeIdeal_injective (K := K)
          (congrArg Units.val (inv_inj.mp (congrArg Subtype.val h))))
      · rintro ⟨J,hJ⟩
        have h : J⁻¹ ≤ 1 := (one_le_inv _).mp (by rwa [inv_inv])
        obtain ⟨I,hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp h
        have hn : I ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mp (hI.symm ▸ J⁻¹.ne_zero)
        exact ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hn⟩,
          Subtype.ext (inv_eq_iff_eq_inv.mpr (Units.ext hI))⟩)

lemma entire_mass (I : II K) : mass (entire I).val = -log (Ideal.absNorm I.val) := by
  change mass (fromII I)⁻¹ = _
  rw [mass_inv]
  change -log ↑(FractionalIdeal.absNorm (I.val : FractionalIdeal (𝓞 K)⁰ K)) = _
  rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]

abbrev Node (J : FI K) := ↥(J.val : Submodule (𝓞 K) K)

def latBasis (J : FI K) : Basis (Arch K) ℤ (Node J) :=
  (fractionalIdealBasis K J.val).reindex (HR.archIdx (basisOfFractionalIdeal K J))

lemma countable_field (K : Type*) [Field K] [NumberField K] : Countable K :=
  (integralBasis K).equivFun.injective.countable

lemma countable_fi (K : Type*) [Field K] [NumberField K] : Countable (FI K) := by
  have := countable_field K
  let f (J : FI K) (i) := ((latBasis J) i).val
  have mono (J I) (h : f J = f I) : J ≤ I := by
    intro x hx
    let z : Node J := ⟨x,hx⟩
    let a := (latBasis J).repr z
    have e : (∑ i, a i • f J i) = x := by
      simpa [f, a, z, -Basis.sum_repr] using congrArg Subtype.val ((latBasis J).sum_repr z)
    rw [← e, h]
    exact I.val.val.sum_mem (fun i _ ↦ zsmul_mem ((latBasis I) i).property _)
  exact Function.Injective.countable (f := f) fun _ _ h ↦ le_antisymm (mono _ _ h) (mono _ _ h.symm)

lemma countable_ii (K : Type*) [Field K] [NumberField K] : Countable (II K) := by
  have := countable_fi K
  exact entire.injective.countable

end Conjectures.Bsd.ErXi.Zeta
end

/- Integration of periodized functions. -/

section
namespace Conjectures.Bsd.ErXi.HR.Tiling

open Set MeasureTheory

variable {G E F : Type*} [Countable G]
variable [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddRightInvariant (volume : Measure E)]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {e : G → E} {v : ℝ} (T : Tiling e v)

lemma hasSum_integral_add {f : E → F} (hf : Integrable f) :
    HasSum (fun g ↦ ∫ x in T.base, f (x + e g)) (∫ x, f x) := by
  have hu : ⋃ g, T.cell g = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr (T.partitions x).exists
  have h (g) : (∫ x in T.base, f (x + e g)) = ∫ x in T.cell g, f x := by
    simpa [cell, preimage_preimage] using
      (measurePreserving_add_right volume (e g)).setIntegral_preimage_emb
        (Homeomorph.addRight _).measurableEmbedding f (T.cell g)
  simp_rw [h]
  simpa [hu] using hasSum_integral_iUnion T.cell_meas T.cell_disjoint hf.integrableOn

lemma integral_period {f : E → F} (hf : Integrable f) :
    (∫ x in T.base, ∑' g, f (x + e g)) = ∫ x, f x := by
  exact (integral_tsum_of_summable_integral_norm
    (F := fun g x ↦ f (x + e g)) (μ := volume.restrict T.base)
    (fun _ ↦ (hf.comp_add_right _).integrableOn)
    (T.hasSum_integral_add hf.norm).summable).symm.trans (T.hasSum_integral_add hf).tsum_eq

lemma integral_shift_invariant [AddGroup G] (e : G →+ E) (S : Tiling e v)
    {f : E → F} (hf : IntegrableOn f S.base)
    (hp : ∀ x g, f (x + e g) = f x) (y : E) :
    (∫ x in S.base, f (x + y)) = ∫ x in S.base, f x := by
  let h (x : E) := S.base.indicator f (x + y)
  have hi : Integrable h :=
    ((integrable_indicator_iff S.meas).mpr hf).comp_add_right _
  have eqn : (∫ x, h x) = ∫ x in S.base, f x :=
    (integral_add_right_eq_self _ _).trans (integral_indicator S.meas)
  rw [← eqn, ← S.integral_period hi]
  refine setIntegral_congr_fun S.meas fun x _ ↦ ?_
  obtain ⟨g, hg, hu⟩ := S.partitions (x + y)
  rw [tsum_eq_single (-g)]
  · unfold h
    rw [add_right_comm x (e _) y, indicator_of_mem, hp]
    simpa [sub_eq_add_neg] using hg
  · intro a ha
    refine indicator_of_notMem ?_ _
    intro hm
    obtain rfl := hu (-a) (by simpa [add_right_comm] using hm)
    simp at ha

omit [Countable G] [BorelSpace E] [Measure.IsAddRightInvariant (volume : Measure E)] in
lemma vol_real : volume.real T.base = Real.exp v := by
  rw [measureReal_def, T.vol, ENNReal.toReal_ofReal (Real.exp_pos _).le]

omit [Countable G] [BorelSpace E] [Measure.IsAddRightInvariant (volume : Measure E)] in
lemma vol_lt_top : volume T.base < ⊤ := T.vol ▸ ENNReal.ofReal_lt_top

lemma sample {f : E → ℝ} (hf : ∀ x, 0 ≤ f x)
    (a : E → ℝ) (ha : Integrable a)
    (hd : ∀ x y, y ∈ T.base → f x ≤ a (y + x)) :
    ∃ C : ℝ, ∀ x : E, Summable (fun g ↦ f (x + e g)) ∧ ∑' g, f (x + e g) ≤ C := by
  refine ⟨(Real.exp v)⁻¹ * ∫ x, a x, fun x ↦ ?_⟩
  have h := T.hasSum_integral_add (ha.comp_add_right x)
  rw [integral_add_right_eq_self] at h
  have he (g) : f (x + e g) ≤ (Real.exp v)⁻¹ * ∫ y in T.base, a (y + e g + x) := by
    rw [le_inv_mul_iff₀ (Real.exp_pos _), ← T.vol_real]
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const T.vol_lt_top.ne)
      (((ha.comp_add_right _).comp_add_right _).integrableOn) T.meas fun y hy ↦ by
        rw [add_right_comm, add_assoc]
        exact hd _ _ hy
  have hs := Summable.of_nonneg_of_le (fun g ↦ hf (x + e g)) he
    (h.summable.mul_left _)
  exact ⟨hs, hasSum_le he hs.hasSum (h.mul_left _)⟩

end Conjectures.Bsd.ErXi.HR.Tiling
end

/- Bessel inequality with the fundamental domain volume. -/

section
namespace Conjectures.Bsd.ErXi.Zeta

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma bessel_abstract {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq I] {V : ℝ} (hV : 0 < V) (w : I → E)
    (hw : ∀ i j, ⟪w i, w j⟫_ℂ = if i = j then (V:ℂ) else 0) (p : E) :
    ∑' i, ‖⟪w i, p⟫_ℂ‖^2 ≤ V * ‖p‖^2 := by
  have ho : Orthonormal ℂ (fun i ↦ (↑(√V) : ℂ)⁻¹ • w i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_smul_left, inner_smul_right, hw, map_inv₀, Complex.conj_ofReal]
    split
    · exact_mod_cast show (√V)⁻¹ * ((√V)⁻¹ * V) = 1 by
        rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hV.le, inv_mul_cancel₀ hV.ne']
    · simp
  have h := ho.tsum_inner_products_le p
  simp_rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hV.le,
    tsum_mul_left] at h
  exact (inv_mul_le_iff₀ hV).mp h

lemma inner_two {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp _, hg.toLp _⟫_ℂ = ∫ x, g x * conj (f x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hx'
  rw [hx, hx', RCLike.inner_apply]

lemma norm_two {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp _‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← Complex.ofReal_inj, Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp _)).symm.trans ?_
  rw [inner_two,
    ← integral_complex_ofReal]
  simp_rw [Complex.mul_conj, Complex.sq_norm]

lemma bessel [DecidableEq I] {V : ℝ} (hV : 0 < V)
    (w : I → X → ℂ) (hw : ∀ i, MemLp (w i) 2 μ)
    (ho : ∀ i j, (∫ x, w j x * conj (w i x) ∂μ) = if i = j then (V:ℂ) else 0)
    (f : X → ℂ) (hf : MemLp f 2 μ) :
    ∑' i, ‖∫ x, f x * conj (w i x) ∂μ‖^2 ≤ V * ∫ x, ‖f x‖^2 ∂μ := by
  have h := bessel_abstract hV (fun i ↦ (hw i).toLp _)
    (fun i j ↦ (inner_two ..).trans (ho i j)) (hf.toLp _)
  simpa only [inner_two, norm_two] using h

end Conjectures.Bsd.ErXi.Zeta
end

/- Gaussian transform, correlation and the Poisson inequality. -/

section
namespace Conjectures.Bsd.ErXi.Zeta

open Real Set MeasureTheory
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

def qf (x : ι → ℝ) := ∑ i, (x i)^2

def gau (a : ℝ) (x : ι → ℝ) := exp (-π * a * qf x)

lemma integral_gau (a : ℝ) :
    (∫ x : ι → ℝ, gau a x) = (√(1/a))^(Fintype.card ι) := by
  simp_rw [gau, qf, neg_mul π, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (f := fun (_ : ι) (x : ℝ) ↦
    exp (-(π * a) * x^2))]
  simp_rw [integral_gaussian, show π / (π*a) = 1/a by rw [← mul_div_mul_left (1:ℝ) a Real.pi_ne_zero, mul_one]]
  rw [Finset.prod_const, Finset.card_univ]

lemma int_gau {a : ℝ} (ha : 0 < a) : Integrable (gau (ι := ι) a) := by
  by_contra hn
  have : 0 < (∫ x : ι → ℝ, gau a x) := by rw [integral_gau]; positivity
  exact this.ne' (integral_undef hn)

lemma gau_pos (a : ℝ) (x : ι → ℝ) : 0 < gau a x := Real.exp_pos _

lemma gau_corr (y : ι → ℝ) (x) :
    gau 2 (x+y) * gau 2 x = gau 4 (x + (1/2 : ℝ) • y) * gau 1 y := by
  unfold gau qf
  rw [← exp_add, ← exp_add]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

lemma integral_corr (y : ι → ℝ) :
    (∫ x, gau 2 (x+y) * gau 2 x) = (1/2 : ℝ)^Fintype.card ι * gau 1 y := by
  simp_rw [gau_corr]
  rw [integral_mul_const, integral_add_right_eq_self, integral_gau,
    show √(1/4) = 1/2 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num]

def wave (y x : ι → ℝ) :=
  Complex.exp (2 * π * Complex.I * (y ⬝ᵥ x))

lemma wave_shift (y x z : ι → ℝ) :
    wave y (x + z) = wave y x * wave y z := by
  rw [wave, wave, wave, dotProduct_add, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma wave_norm (y x : ι → ℝ) : ‖wave y x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

lemma wave_cont (y : ι → ℝ) : Continuous (wave y) := by
  unfold wave dotProduct
  fun_prop

lemma wave_sub (y z x : ι → ℝ) :
    wave y x * conj (wave z x) = wave (y-z) x := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [mul_add, sub_eq_add_neg, add_dotProduct, map_ofNat]

lemma wave_integer {y x : ι → ℝ} (h : ∃ n : ℤ, y ⬝ᵥ x = n) : wave y x = 1 := by
  obtain ⟨n,hn⟩ := h
  rw [wave, hn, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

lemma wave_half {y : ι → ℝ} (hy : y ≠ 0) : ∃ z, wave y z = -1 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by by_contra! h; exact hy (funext h)
  refine ⟨Pi.single i (1/2 / y i), ?_⟩
  rw [wave, dotProduct_single, mul_div_cancel₀ _ hi, ← Complex.exp_pi_mul_I]
  push_cast
  congr 1; ring

lemma wave_gau (y : ι → ℝ) :
    ‖∫ x, (gau 2 x : ℂ) * conj (wave y x)‖^2 =
      (1/2 : ℝ)^Fintype.card ι * gau 1 y := by
  let b : ℂ := π * 2
  let c (i : ι) : ℂ := -(2 * π * Complex.I) * y i
  have e (x : ι → ℝ) : (gau 2 x : ℂ) * conj (wave y x) =
      Complex.exp (-b * ∑ i, (x i : ℂ)^2 + ∑ i, c i * x i) := by
    simp [gau, wave, qf, ← Complex.exp_conj, ← Complex.exp_add, map_ofNat,
      b, c, dotProduct, ← Finset.mul_sum, mul_assoc]
  have pi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb : 0 < b.re := by simpa [b, Complex.mul_re] using Real.pi_pos
  have hc : (∑ i, c i ^ 2) / (4*b) = ↑(-π/2 * qf y) := by
    unfold qf b c
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, neg_sq, mul_pow, Complex.I_sq]
    field_simp; ring
  simp_rw [e]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add hb, hc,
    show ↑π / b = ((1/2:ℝ):ℂ) by unfold b; push_cast; field_simp,
    norm_mul, Complex.norm_exp, Complex.ofReal_re, mul_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  rw [pow_two, ← Real.rpow_add (by positivity),
    ← Complex.add_re, add_halves, Complex.natCast_re, Real.rpow_natCast,
    pow_two, ← exp_add, gau]
  congr 2; ring

variable {G : Type*} [AddCommGroup G] [Countable G] {e : G →+ (ι → ℝ)} {v : ℝ}
variable (T : HR.Tiling e v)

def theta (e : G →+ (ι → ℝ)) := ∑' g, gau 1 (e g)

include T in
lemma bounded {a : ℝ} (ha : 0 < a) :
    ∃ C, ∀ x, Summable (fun g ↦ gau a (x + e g)) ∧ (∑' g, gau a (x + e g)) ≤ C := by
  let B := π * a * (Fintype.card ι * T.rad^2)
  refine T.sample (fun x ↦ (gau_pos _ _).le) (fun x ↦ exp B * gau (a/2) x)
    ((int_gau (half_pos ha)).const_mul _) ?_
  intro x y hy
  have h : qf (y+x) ≤ 2 * (Fintype.card ι * T.rad^2 + qf x) := by
    rw [qf, qf, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Pi.add_apply]
    have hi : |y i| ≤ T.rad := (norm_le_pi_norm y i).trans (T.norm_le_rad _ hy)
    nlinarith [sq_le_sq' (abs_le.mp hi).1 (abs_le.mp hi).2, sq_nonneg (y i - x i)]
  rw [gau, gau, ← exp_add, exp_le_exp]
  unfold B
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos pi_pos ha).le]

include T in
lemma summable_theta : Summable (fun g ↦ gau 1 (e g)) := by
  simpa using ((bounded T zero_lt_one).choose_spec 0).1

def P (e : G →+ (ι → ℝ)) (x : ι → ℝ) := ∑' g, gau 2 (x + e g)

lemma P_meas : Measurable (P e) := by
  unfold P gau qf; fun_prop

omit [Countable G] in
lemma P_period (x) (g) : P e (x + e g) = P e x := by
  unfold P
  simp_rw [add_assoc, ← map_add]
  exact (Equiv.addLeft g).tsum_eq (fun g ↦ gau 2 (x + e g))

include T

lemma P_bound : ∃ C, ∀ x, ‖P e x‖ ≤ C := by
  obtain ⟨C,h⟩ := bounded T (show 0 < 2 by norm_num)
  refine ⟨C, fun x ↦ ?_⟩
  rw [P, Real.norm_of_nonneg (tsum_nonneg (fun _ ↦ (gau_pos _ _).le))]
  exact (h x).2

lemma P_energy :
    (∫ x in T.base, ‖(P e x : ℂ)‖^2) = (1/2 : ℝ)^Fintype.card ι * theta e := by
  simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨C,hC⟩ := P_bound T
  have hi : Integrable (fun x ↦ P e x * gau 2 x) :=
    (int_gau (by norm_num)).bdd_mul P_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  calc
    _ = ∫ x, P e x * gau 2 x := by
        rw [← T.integral_period hi]
        simp_rw [pow_two, P_period, tsum_mul_left]
        rfl
    _ = ∑' g, ∫ x, gau 2 (x + e g) * gau 2 x := by
        simp_rw [P, ← tsum_mul_right]
        symm
        apply integral_tsum_of_summable_integral_norm
        · intro g
          simp_rw [gau_corr]
          exact ((int_gau (by norm_num)).comp_add_right _).mul_const _
        · simp_rw [norm_mul, Real.norm_of_nonneg (gau_pos ..).le, integral_corr]
          exact (summable_theta T).mul_left _
    _ = _ := by simp_rw [integral_corr, tsum_mul_left]; rfl

lemma wave_P (y : ι → ℝ) (hy : ∀ g, wave y (e g) = 1) :
    ‖∫ x in T.base, (P e x : ℂ) * conj (wave y x)‖^2 =
      (1/2 : ℝ)^Fintype.card ι * gau 1 y := by
  have hi : Integrable (fun x ↦ (gau 2 x : ℂ) * conj (wave y x)) :=
    (int_gau (by norm_num)).ofReal.mul_bdd (wave_cont y).star.aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun x ↦ by simp [wave_norm])
  rw [← wave_gau, ← T.integral_period hi]
  simp_rw [wave_shift, hy, mul_one, tsum_mul_right, P, Complex.ofReal_tsum]

lemma wave_zero (y : ι → ℝ) (hy : ∀ g, wave y (e g) = 1) (hne : y ≠ 0) :
    (∫ x in T.base, wave y x) = 0 := by
  obtain ⟨z,hz⟩ := wave_half hne
  have hi : IntegrableOn (wave y) T.base :=
    (integrableOn_const (C := (1:ℝ)) T.vol_lt_top.ne).mono'
      (wave_cont y).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ (wave_norm y x).le)
  have h := HR.Tiling.integral_shift_invariant e T hi
    (fun x g ↦ by rw [wave_shift, hy, mul_one]) z
  simp_rw [wave_shift, hz, mul_neg_one, integral_neg] at h
  exact neg_eq_self.mp h

theorem poisson_ge {I : Type*} (y : I → ι → ℝ) (hy : Function.Injective y)
    (pairing : ∀ i g, ∃ n : ℤ, y i ⬝ᵥ e g = n) :
    ∑' i, gau 1 (y i) ≤ exp v * theta e := by
  classical
  have hp (i g) : wave (y i) (e g) = 1 := wave_integer (pairing i g)
  have ho (i j) : (∫ x in T.base, wave (y j) x * conj (wave (y i) x)) =
      if i = j then (exp v : ℂ) else 0 := by
    simp_rw [wave_sub]
    split
    · subst j
      simp [wave, T.vol_real]
    · rename_i h
      exact wave_zero T _ (fun g ↦ by rw [← wave_sub, hp, hp]; simp)
        (sub_ne_zero.mpr (fun he ↦ h (hy he.symm)))
  have : IsFiniteMeasure (volume.restrict T.base) := ⟨by simpa using T.vol_lt_top⟩
  obtain ⟨C,hC⟩ := P_bound T
  have h := bessel (exp_pos v) (fun i ↦ wave (y i))
    (fun i ↦ .of_bound (wave_cont _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ (wave_norm ..).le)) ho
    (fun x ↦ (P e x : ℂ)) (.of_bound P_meas.complex_ofReal.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ by rw [Complex.norm_real]; exact hC x))
  simp_rw [fun i ↦ wave_P T _ (hp i), tsum_mul_left, P_energy T] at h
  rw [mul_left_comm (exp v)] at h
  exact le_of_mul_le_mul_left h (by positivity)

end Conjectures.Bsd.ErXi.Zeta
end

/- Paired lattices, giving equality in both directions. -/

section
namespace Conjectures.Bsd.ErXi.Zeta

open Real NumberField Module
open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

def offset : ℝ := finrank ℚ K * rdLog K / 2

abbrev Y := InfinitePlace K → ℝ

variable {K}

def sumArch (y : Y K) : ℝ := ∑ w, (w.mult : ℝ) * y w

def deg (J : FI K) (y : Y K) := offset K + mass J + sumArch y

lemma sumArch_eq (y : Y K) :
    sumArch y = ∑ σ : Arch K, y (.mk σ) := by
  classical
  unfold sumArch
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun σ ↦ y (.mk σ))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ y w)
    (fun _ h ↦ congrArg y (Finset.mem_filter.mp h).2), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

lemma det_basis (J : FI K) [DecidableEq (Arch K)] :
    |(Matrix.of (fun σ i ↦ hart σ ((latBasis J) i).val)).det| =
      exp (offset K + mass J) := by
  let b := (RingOfIntegers.basis K).reindex (HR.archIdx (integralBasis K))
  let b' := b.localizationLocalization ℚ ℤ⁰ K
  let a (i) := ((latBasis J) i).val
  have hd : Algebra.discr ℚ a =
      (FractionalIdeal.absNorm J.val)^2 * Algebra.discr ℚ b' := by
    have h := Algebra.discr_of_matrix_vecMul b' (b'.toMatrix a)
    rw [Basis.toMatrix_map_vecMul, ← Basis.det_apply] at h
    have hn : |b'.det a| = _ :=
      FractionalIdeal.abs_det_basis_change b J.val (latBasis J)
    rwa [← hn, sq_abs]
  apply (sq_eq_sq₀ (abs_nonneg _) (exp_pos _).le).mp
  rw [HR.hart_det a, hd]
  unfold b'
  rw [Algebra.discr_localizationLocalization, discr_eq_discr, Rat.cast_mul, Rat.cast_pow,
    abs_mul, abs_of_nonneg (sq_nonneg _), exp_add, mul_pow, mass, exp_log (absNorm_pos J),
    offset, pow_two (exp _), ← exp_add, add_halves, exp_rdLog, mul_comm]
  simp

def lat (J : FI K) (y : Y K) : Node J →+ (Arch K → ℝ) where
  toFun x σ := exp (y (.mk σ)) * hart σ x.val
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

omit [NumberField K] in
lemma lat_apply (J : FI K) (y : Y K) (x) (σ) :
    lat J y x σ = exp (y (.mk σ)) * hart σ x.val := rfl

lemma lat_tile (J : FI K) (y : Y K) : Nonempty (HR.Tiling (lat J y) (deg J y)) := by
  classical
  let e (σ : Arch K) := (Pi.evalAddMonoidHom (fun _ : Arch K ↦ ℝ) σ).comp (lat J y)
  have h : |(Matrix.of fun σ i ↦ e σ (latBasis J i)).det| = exp (deg J y) := by
    change |(Matrix.of fun σ i ↦ exp (y (.mk σ)) * hart σ (latBasis J i).val).det| = _
    have d := Matrix.det_mul_column (fun σ ↦ exp (y (.mk σ)))
        (Matrix.of fun σ i ↦ hart σ (latBasis J i).val)
    simp only [Matrix.of_apply] at d
    rw [d, ← exp_sum, abs_mul, abs_of_pos (exp_pos _), det_basis,
      ← sumArch_eq, mul_comm, ← exp_add]
    rfl
  exact ⟨(HR.tiling_basis e (latBasis J) (deg J y) h).choose⟩

lemma deg_dual (J : FI K) (y : Y K) :
    deg (dual J) (-y) = -deg J y := by
  simp only [deg, mass_dual, offset, sumArch, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

omit [NumberField K] in
lemma arch_mk_star (σ : Arch K) : InfinitePlace.mk (star σ) = InfinitePlace.mk σ :=
  InfinitePlace.mk_conjugate_eq σ

lemma qf_lat (J : FI K) (y : Y K) (x) :
    qf (lat J y x) = sumArch (fun w ↦ (exp (y w) * w x.val)^2) := by
  rw [sumArch_eq]
  simp_rw [qf, lat_apply, mul_pow]
  exact sum_weight_hart_sq x.val (fun σ ↦ exp (y (.mk σ)) ^ 2)
    (fun σ ↦ by rw [arch_mk_star])

lemma lat_inj (J : FI K) (y : Y K) : Function.Injective (lat J y) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  by_contra hn
  have hv : x.val ≠ 0 := fun h ↦ hn (Subtype.ext h)
  have : 0 < qf (lat J y x) := by
    rw [qf_lat, sumArch_eq]
    exact Finset.sum_pos (fun σ _ ↦ pow_pos
      (mul_pos (exp_pos _) ((InfinitePlace.mk σ).val.pos hv)) _) Finset.univ_nonempty
  simp [hx, qf] at this

lemma pairing (J : FI K) (y : Y K) (i : Node (dual J)) (g : Node J) :
    ∃ n : ℤ, (fun σ ↦ lat (dual J) (-y) i (star σ)) ⬝ᵥ lat J y g = n := by
  obtain ⟨n, hn⟩ :=
    (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) J.ne_zero).mp i.property _ g.property
  rw [Algebra.traceForm_apply, mul_comm] at hn
  refine ⟨n, ?_⟩
  refine Eq.trans ?_ ((hart_pairing g.val i.val).trans (by rw [← hn]; simp))
  unfold dotProduct
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  beta_reduce
  rw [lat_apply, lat_apply, Pi.neg_apply, arch_mk_star, exp_neg]
  field_simp

lemma gau_star (f : Arch K → ℝ) :
    gau 1 (fun σ ↦ f (star σ)) = gau 1 f := by
  have q : qf (fun σ ↦ f (star σ)) = qf f :=
    Equiv.sum_comp (star_involutive.toPerm (star : Arch K → _)) (fun σ ↦ (f σ)^2)
  rw [gau, q]; rfl

lemma theta_dual_le (J : FI K) (y : Y K) :
    theta (lat (dual J) (-y)) ≤ exp (deg J y) * theta (lat J y) := by
  have := countable_field K
  obtain ⟨T⟩ := lat_tile J y
  have hinj : Function.Injective (fun i σ ↦ lat (dual J) (-y) i (star σ)) := by
    intro a b h
    apply lat_inj (dual J) (-y)
    funext σ
    simpa using congrFun h (star σ)
  simpa only [gau_star, theta] using poisson_ge T _ hinj (pairing J y)

lemma theta_eq (J : FI K) (y : Y K) :
    theta (lat J y) = exp (-deg J y) * theta (lat (dual J) (-y)) := by
  have h := theta_dual_le (dual J) (-y)
  rw [dual_dual, neg_neg, deg_dual] at h
  refine le_antisymm h ?_
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact theta_dual_le J y

lemma theta_conv (J : FI K) (y : Y K) :
    Summable (fun x ↦ gau 1 (lat J y x)) := by
  have := countable_field K
  exact summable_theta (lat_tile J y).some

end Conjectures.Bsd.ErXi.Zeta
end

/- Use the frozen point type so that the induced measures agree definitionally. -/

section
namespace Conjectures.Bsd.ErXi.Zeta

open Real MeasureTheory NumberField
open scoped ENNReal

variable (K : Type*) [Field K] [NumberField K]

abbrev Point := ErUpperMegaB.Zeta.Point K

variable {K}

namespace Point

abbrev mk (J : FI K) (y : Y K) : Point K := ⟨J, y⟩

instance : MeasurableSpace (Point K) :=
  ⨅ J, MeasurableSpace.map (mk J) inferInstance

lemma meas_mk (J : FI K) : Measurable (mk J) := by
  rw [measurable_iff_le_map]
  exact iInf_le (fun J ↦ MeasurableSpace.map (mk J) inferInstance) J

lemma meas_of_mk {A : Type*} [MeasurableSpace A] {f : Point K → A}
    (h : ∀ J, Measurable (fun y ↦ f ⟨J,y⟩)) : Measurable f := by
  rw [measurable_iff_comap_le]
  refine le_iInf fun J s hs ↦ ?_
  obtain ⟨t,ht,rfl⟩ := hs
  exact h J ht

def vol : Measure (Point K) :=
  Measure.sum fun J ↦ volume.map (mk J)

lemma integrate {f : Point K → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂vol) = ∑' J, ∫⁻ y, f ⟨J,y⟩ := by
  rw [vol, lintegral_sum_measure]
  simp_rw [lintegral_map hf (meas_mk _)]

def D (p : Point K) : Point K := ⟨dual p.J, -p.y⟩

def shift (z : Y K) (p : Point K) : Point K := ⟨p.J, p.y + z⟩

def move (x : Kˣ) (p : Point K) : Point K := ⟨p.J / prin x, p.y + archLog x⟩

lemma meas_D : Measurable (@D K _ _) :=
  meas_of_mk fun J ↦ (meas_mk (dual J)).comp (by fun_prop)

lemma meas_shift (z : Y K) : Measurable (shift z) :=
  meas_of_mk fun J ↦ (meas_mk J).comp (measurable_id'.add_const z)

lemma meas_move (x : Kˣ) : Measurable (move x) :=
  meas_of_mk fun J ↦ (meas_mk (J / prin x)).comp (measurable_id'.add_const (archLog x))

variable {f : Point K → ℝ≥0∞}

lemma integrate_D (hf : Measurable f) :
    (∫⁻ p, f (D p) ∂vol) = ∫⁻ p, f p ∂vol := by
  rw [integrate (hf.fun_comp meas_D), integrate hf]
  unfold D
  refine Eq.trans (tsum_congr (fun J ↦ lintegral_neg_eq_self (fun y ↦ f ⟨dual J,y⟩))) ?_
  exact (Function.Involutive.toPerm dual dual_dual).tsum_eq (fun J ↦ ∫⁻ y, f ⟨J,y⟩)

lemma integrate_shift (hf : Measurable f) (z : Y K) :
    (∫⁻ p, f (shift z p) ∂vol) = ∫⁻ p, f p ∂vol := by
  rw [integrate (hf.fun_comp (meas_shift z)), integrate hf]
  exact tsum_congr fun J ↦ lintegral_add_right_eq_self (fun y ↦ f ⟨J,y⟩) z

lemma integrate_move (hf : Measurable f) (x : Kˣ) :
    (∫⁻ p, f (move x p) ∂vol) = ∫⁻ p, f p ∂vol := by
  rw [integrate (hf.fun_comp (meas_move x)), integrate hf]
  refine Eq.trans (tsum_congr (fun J ↦
    lintegral_add_right_eq_self (fun y ↦ f ⟨J / prin x,y⟩) (archLog x))) ?_
  exact (Equiv.divRight (prin x)).tsum_eq (fun J ↦ ∫⁻ y, f ⟨J,y⟩)

lemma D_D (p : Point K) : D (D p) = p := by simp [D, dual_dual]

lemma log_add (x y : Kˣ) : archLog (x*y) = archLog x + archLog y := by
  funext w
  rw [archLog, Units.val_mul, map_mul, log_mul (norm_place_pos w x).ne' (norm_place_pos w y).ne']
  rfl

lemma move_one (p : Point K) : move 1 p = p := by
  have e : archLog (1 : Kˣ) = 0 := by ext; simp [archLog]
  simp [move, e]

lemma move_move (x y : Kˣ) (p : Point K) :
    move y (move x p) = move (x*y) p := by
  simp [move, log_add, add_assoc, div_div]

lemma D_move (x : Kˣ) (p : Point K) :
    D (move x p) = move x⁻¹ (D p) := by
  have e : archLog x⁻¹ = -archLog x := by ext; simp [archLog]
  simp [D, move, e, div_eq_mul_inv, dual_mul, add_comm]

lemma shift_move (x : Kˣ) (z : Y K) (p : Point K) :
    shift z (move x p) = move x (shift z p) := by simp [shift, move, add_right_comm]

def b (p : Point K) := deg p.J p.y

lemma meas_b : Measurable (@b K _ _) := by
  refine meas_of_mk fun J ↦ ?_
  change Measurable (deg J)
  unfold deg sumArch; fun_prop

lemma b_D (p : Point K) : b (D p) = -b p := deg_dual ..

lemma sumArch_add (y z : Y K) : sumArch (y+z) = sumArch y + sumArch z := by
  simp [sumArch, mul_add, Finset.sum_add_distrib]

lemma b_shift (z : Y K) (p : Point K) : b (shift z p) = b p + sumArch z := by
  simp [b, deg, shift, sumArch_add, add_assoc]

lemma b_move (x : Kˣ) (p : Point K) : b (move x p) = b p := by
  have h : mass (prin x) = sumArch (archLog x) := mass_prin x
  simp [b, deg, move, div_eq_mul_inv, mass_mul, mass_inv, h, sumArch_add]
  ring

def weight (y : Y K) :=
  exp (-π * sumArch (fun w ↦ (exp (y w))^2))

open Classical in

def W (p : Point K) : ℝ≥0∞ :=
  if 1 ≤ p.J then ENNReal.ofReal (weight p.y) else 0

lemma meas_W : Measurable (@W K _ _) := by
  refine meas_of_mk fun J ↦ ?_
  by_cases h : 1 ≤ J
  · simp only [W, ite_eq_left h]
    unfold weight sumArch
    fun_prop
  · simp [W, h]

def sweep (g : Point K → ℝ≥0∞) (p : Point K) :=
  ∑' x : Kˣ, g (move x p)

lemma countable_units : Countable Kˣ := by
  have := countable_field K
  exact Units.val_injective.countable

lemma meas_sweep (hf : Measurable f) : Measurable (sweep f) := by
  have : Countable Kˣ := countable_units
  exact Measurable.tsum fun x ↦ hf.comp (meas_move x)

lemma sweep_move (x : Kˣ) (p : Point K) :
    sweep f (move x p) = sweep f p := by
  simp_rw [sweep, move_move]
  exact (Equiv.mulLeft x).tsum_eq (fun y ↦ f (move y p))

lemma W_support (p : Point K) (x : Kˣ) :
    0 < W (move x p) ↔ (x : K) ∈ p.J.val := by
  classical
  rw [W, ← prin_le, ← one_le_div p.J (prin x)]
  change ((0:ℝ≥0∞) < if 1 ≤ (move x p).J then _ else 0) ↔ 1 ≤ (move x p).J
  split <;> simp_all [weight, exp_pos]

lemma W_gau (p : Point K) (x : Kˣ) (hx : (x : K) ∈ p.J.val) :
    W (move x p) = ENNReal.ofReal (gau 1 (lat p.J p.y ⟨x,hx⟩)) := by
  have h : 1 ≤ (move x p).J := (one_le_div _ _).mpr ((prin_le _ _).mpr hx)
  rw [W, ite_eq_left h, weight, gau, qf_lat, mul_one]
  simp [move, exp_add, archLog, exp_log (norm_place_pos _ x)]

lemma theta_sweep (p : Point K) :
    ENNReal.ofReal (theta (lat p.J p.y)) = 1 + sweep W p := by
  classical
  rw [theta, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (gau_pos ..).le) (theta_conv ..),
    ENNReal.tsum_eq_add_tsum_ite (b := (0 : Node p.J))]
  rw [map_zero, show gau 1 (0 : Arch K → ℝ) = 1 by simp [gau, qf], ENNReal.ofReal_one]
  congr 1
  let i (x : Function.support (fun x ↦ W (move x p))) : Node p.J :=
    ⟨x.val,(W_support p x.val).mp (pos_iff_ne_zero.mpr x.property)⟩
  unfold sweep
  refine tsum_eq_tsum_of_ne_zero_bij i
    (fun _ _ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h))) ?_ ?_
  · intro g hg
    have hn : g.val ≠ 0 := by
      intro e
      obtain rfl : g = 0 := Subtype.ext e
      simp at hg
    exact ⟨⟨Units.mk0 g.val hn, ((W_support ..).mpr g.property).ne'⟩, rfl⟩
  · intro x
    have hx : i x ≠ 0 := fun h ↦ x.val.ne_zero (congrArg Subtype.val h)
    simpa only [ite_eq_right hx] using (W_gau p x.val (i x).property).symm

lemma poisson (p : Point K) :
    1 + sweep W p = ENNReal.ofReal (exp (-p.b)) * (1 + sweep W p.D) := by
  rw [← theta_sweep, ← theta_sweep, theta_eq, ENNReal.ofReal_mul (exp_pos _).le]
  rfl

lemma sweep_pos (p : Point K) : 0 < sweep W p := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (Arch K))
  let x := latBasis p.J σ
  have hx : x.val ≠ 0 := fun h ↦ (latBasis p.J).ne_zero σ (Subtype.ext h)
  exact ((W_support p (Units.mk0 x.val hx)).mpr x.property).trans_le (show _ ≤ sweep W p from ENNReal.le_tsum (f := fun u => W (move u p)) (Units.mk0 x.val hx))

lemma sweep_lt_top (p : Point K) : sweep W p < ⊤ :=
  (le_add_self.trans_eq (theta_sweep p).symm).trans_lt ENNReal.ofReal_lt_top

def partition (p : Point K) := W p / sweep W p

lemma meas_partition : Measurable (@partition K _ _) := meas_W.div (meas_sweep meas_W)

lemma partition_mul (p : Point K) : partition p * sweep W p = W p :=
  ENNReal.div_mul_cancel (sweep_pos p).ne' (sweep_lt_top p).ne

lemma unity (p : Point K) : sweep partition p = 1 := by
  rw [sweep]
  simp_rw [partition, sweep_move, div_eq_mul_inv, ENNReal.tsum_mul_right]
  exact ENNReal.div_self (sweep_pos p).ne' (sweep_lt_top p).ne

lemma exchange {g : Point K → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p, f p * sweep g p ∂vol) = ∫⁻ p, sweep f p * g p ∂vol := by
  have : Countable Kˣ := countable_units
  simp_rw [sweep, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum (fun x ↦ (hf.fun_mul (hg.fun_comp (meas_move x))).aemeasurable),
    lintegral_tsum (fun x ↦ ((hf.fun_comp (meas_move x)).fun_mul hg).aemeasurable)]
  refine Eq.trans ?_ ((Equiv.inv Kˣ).tsum_eq _)
  refine tsum_congr fun x ↦ ?_
  rw [← integrate_move (hf.fun_mul (hg.fun_comp (meas_move x))) x⁻¹]
  simp [move_move, move_one]

lemma swap {g : Point K → ℝ≥0∞} (hf : Measurable f)
    (hp : ∀ x p, f (move x p) = f p)
    (hg : Measurable g) (h : ∀ p, sweep g p = 1) :
    (∫⁻ p, f p * g p ∂vol) = ∫⁻ p, f p * partition p ∂vol := by
  have sw (p : Point K) : sweep (fun p ↦ f p * g p) p = f p := by
    simp_rw [sweep, hp, ENNReal.tsum_mul_left]
    exact (congrArg (f p * ·) (h p)).trans (mul_one _)
  simpa only [unity, mul_one, sw] using exchange (hf.fun_mul hg) meas_partition

lemma invariant_shift (z : Y K) (hf : Measurable f)
    (hp : ∀ x p, f (move x p) = f p) :
    (∫⁻ p, f (shift z p) * partition p ∂vol) = ∫⁻ p, f p * partition p ∂vol := by
  rw [← integrate_shift ((hf.fun_comp (meas_shift z)).fun_mul meas_partition) (-z)]
  have h (p) : shift z (shift (-z) p) = p := by simp [shift]
  simp_rw [h]
  refine swap hf hp (meas_partition.fun_comp (meas_shift (-z))) (fun p ↦ ?_)
  simp_rw [sweep, shift_move]
  exact unity _

lemma invariant_D (hf : Measurable f)
    (hp : ∀ x p, f (move x p) = f p) :
    (∫⁻ p, f (D p) * partition p ∂vol) = ∫⁻ p, f p * partition p ∂vol := by
  rw [← integrate_D ((hf.fun_comp meas_D).fun_mul meas_partition)]
  simp_rw [D_D]
  refine swap hf hp (meas_partition.fun_comp meas_D) (fun p ↦ ?_)
  simp_rw [sweep, D_move]
  exact ((Equiv.inv Kˣ).tsum_eq (fun x ↦ partition (move x (D p)))).trans (unity (D p))

end Point

end Conjectures.Bsd.ErXi.Zeta
end

/- Splitting the weighted measure and identifying Haar mass. -/

section
namespace Conjectures.Bsd.ErXi.Zeta

open Real MeasureTheory Point Set
open scoped ENNReal

def ep (x : ℝ) := ENNReal.ofReal (exp x)

lemma ep_add (x y : ℝ) : ep (x+y) = ep x * ep y := by
  rw [ep, exp_add, ENNReal.ofReal_mul (exp_pos _).le]; rfl

lemma ep_lt_top (x : ℝ) : ep x < ⊤ := ENNReal.ofReal_lt_top

lemma ep_pos (x : ℝ) : 0 < ep x := ENNReal.ofReal_pos.mpr (exp_pos _)

lemma ep_mono : Monotone ep :=
  fun _ _ h ↦ ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)

lemma continuous_ep : Continuous ep := ENNReal.continuous_ofReal.comp continuous_exp

variable (K : Type*) [Field K] [NumberField K]

def charge : Measure ℝ := Measure.map Point.b ((Point.vol (K := K)).withDensity W)

def haar : Measure ℝ := Measure.map Point.b ((Point.vol (K := K)).withDensity partition)

lemma charge_ac : charge K ≪ haar K := by
  have e : W (K := K) = partition * sweep W :=
    funext fun p ↦ (partition_mul p).symm
  rw [charge, e, withDensity_mul _ meas_partition (meas_sweep meas_W)]
  exact (withDensity_absolutelyContinuous ..).map meas_b

variable {f : ℝ → ℝ≥0∞}

lemma lintegral_charge (hf : Measurable f) :
    (∫⁻ t, f t ∂(charge K)) = ∫⁻ p : Point K, f (b p) * W p ∂vol := by
  rw [charge, lintegral_map hf meas_b,
    lintegral_withDensity_eq_lintegral_mul _ meas_W (hf.fun_comp meas_b)]
  simp_rw [Pi.mul_apply, mul_comm (W _)]

lemma lintegral_haar (hf : Measurable f) :
    (∫⁻ t, f t ∂(haar K)) = ∫⁻ p : Point K, f (b p) * partition p ∂vol := by
  rw [haar, lintegral_map hf meas_b,
    lintegral_withDensity_eq_lintegral_mul _ meas_partition (hf.fun_comp meas_b)]
  simp_rw [Pi.mul_apply, mul_comm (partition _)]

lemma lintegral_combined (hf : Measurable f) :
    (∫⁻ t, f t ∂(haar K + charge K)) =
      ∫⁻ p : Point K, (f (b p) * (1 + sweep W p)) * partition p ∂vol := by
  rw [lintegral_add_measure, lintegral_charge K hf, lintegral_haar K hf,
    ← lintegral_add_left ((hf.fun_comp meas_b).fun_mul meas_partition)]
  congr 1; funext p
  rw [← partition_mul p]
  ring

lemma reflect (hf : Measurable f) :
    (∫⁻ t, f t ∂(haar K + charge K)) =
      ∫⁻ t, f (-t) * ep t ∂(haar K + charge K) := by
  rw [lintegral_combined K hf, lintegral_combined K
    ((hf.fun_comp measurable_neg).fun_mul continuous_ep.measurable)]
  rw [← invariant_D ((hf.fun_comp meas_b).fun_mul
    (measurable_const.fun_add (meas_sweep meas_W)))
    (fun x p ↦ by rw [b_move, sweep_move])]
  congr 1; funext p
  rw [poisson (D p), D_D, b_D, neg_neg, ← mul_assoc (f _)]
  rfl

lemma lintegral_haar_shift (hf : Measurable f) (a : ℝ) :
    (∫⁻ t, f (a+t) ∂(haar K)) = ∫⁻ t, f t ∂(haar K) := by
  let z : Y K := fun _ ↦ a / Module.finrank ℚ K
  have he : sumArch z = a := by
    rw [sumArch_eq]
    unfold z
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
    field_simp [(deg_cast_pos K).ne']
  rw [lintegral_haar K (hf.fun_comp (measurable_const_add _)), lintegral_haar K hf,
    ← invariant_shift z (hf.fun_comp meas_b) (fun x p ↦ by rw [b_move])]
  simp_rw [b_shift, he, add_comm a]

instance haar_invariant : (haar K).IsAddLeftInvariant :=
  ⟨fun a ↦ Measure.ext_of_lintegral _ (fun _ hf ↦
    (lintegral_map hf (measurable_const_add _)).trans (lintegral_haar_shift K hf a))⟩

def moment (s : ℝ) := ∫⁻ t, ep (s*t) ∂(charge K)

lemma sweep_ge_one (p : Point K) (h : b p ≤ -1) :
    1 ≤ sweep W p := by
  have he : 2 ≤ ENNReal.ofReal (exp (-b p)) := by
    have : 2 ≤ exp (-b p) := by linarith [add_one_le_exp (-b p)]
    simpa using ENNReal.ofReal_le_ofReal this
  have : 1 + 1 ≤ 1 + sweep W p := by
    rw [poisson p]
    simpa [one_add_one_eq_two] using mul_le_mul' he
      (show 1 ≤ 1 + sweep W (D p) by exact le_self_add)
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp this

lemma haar_patch :
    haar K (Ioo (-2) (-1)) ≤ ep 4 * moment K 2 := by
  rw [← lintegral_indicator_one measurableSet_Ioo,
    lintegral_haar K ((show Measurable (1 : ℝ → ℝ≥0∞) from measurable_const).indicator
      measurableSet_Ioo),
    moment, lintegral_charge K (show Measurable (fun t ↦ ep (2*t)) from (continuous_ep.comp (continuous_const.mul continuous_id)).measurable),
    ← lintegral_const_mul' _ _ (ep_lt_top 4).ne]
  apply lintegral_mono
  intro p
  beta_reduce
  by_cases hp : b p ∈ Ioo (-2) (-1)
  · rw [indicator_of_mem hp, Pi.one_apply, one_mul, ← partition_mul p, ← mul_assoc, ← ep_add]
    have h : 1 ≤ ep (4 + 2*b p) := by
      simpa [ep] using ep_mono (show 0 ≤ 4 + 2*b p by linarith [hp.1])
    trans partition p * sweep W p
    · exact le_mul_of_one_le_right' (sweep_ge_one K p hp.2.le)
    · exact le_mul_of_one_le_left' h
  · simp [hp]

def pole := (haar K (Icc 0 1)).toReal

lemma haar_eq (h : moment K 2 < ⊤) :
    haar K = ENNReal.ofReal (pole K) • volume := by
  have : IsLocallyFiniteMeasure (haar K) := by
    refine ⟨fun x ↦ ?_⟩
    let a := -1.5-x
    refine ⟨(a+·) ⁻¹' Ioo (-2) (-1),
      (isOpen_Ioo.preimage (by fun_prop : Continuous (a + ·))).mem_nhds ⟨by unfold a; linarith, by unfold a; linarith⟩, ?_⟩
    rw [measure_preimage_add]
    exact (haar_patch K).trans_lt (ENNReal.mul_lt_top (ep_lt_top _) h)
  let c : ℝ≥0∞ := (haar K).addHaarScalarFactor volume
  have e : haar K = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  rw [pole, e, Measure.smul_apply, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    smul_eq_mul, mul_one, ENNReal.ofReal_toReal (by simp [c])]

lemma pole_pos (h : moment K 2 < ⊤) (h' : 0 < moment K 2) : 0 < pole K := by
  by_contra! hn
  have e : haar K = 0 := by rw [haar_eq K h, ENNReal.ofReal_of_nonpos hn, zero_smul]
  have : charge K = 0 := by ext s; exact charge_ac K (by rw [e]; simp)
  simp [moment, this] at h'

lemma charge_atomless (h : moment K 2 < ⊤) (x : ℝ) :
    charge K {x} = 0 := charge_ac K (by rw [haar_eq K h]; simp)

end Conjectures.Bsd.ErXi.Zeta
end

/- Reflection across the origin and analytic continuation. -/

section
namespace Conjectures.Bsd.ErXi.Zeta

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

def cut (μ : Measure ℝ) (S : Set ℝ) (s : ℝ) :=
  ∫⁻ t in S, ep (s*t) ∂μ

lemma cut_add (μ ν : Measure ℝ) (S) (s) :
    cut (μ+ν) S s = cut μ S s + cut ν S s := by
  simp [cut]

lemma cut_neg {s : ℝ} (h : 0 < s) :
    cut volume (Iic 0) s = ENNReal.ofReal s⁻¹ := by
  unfold cut ep
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic h _)
    (Eventually.of_forall fun _ ↦ (exp_pos _).le), integral_exp_mul_Iic h]
  simp

lemma cut_pos {s : ℝ} (h : 1 < s) :
    cut volume (Ici 0) (1-s) = ENNReal.ofReal (s-1)⁻¹ := by
  have h' : 1 - s < 0 := by linarith
  unfold cut ep
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi h' _)
      (Eventually.of_forall fun _ ↦ (exp_pos _).le),
    integral_exp_mul_Ioi h', mul_zero, exp_zero, ← neg_div_neg_eq, neg_neg, neg_sub, one_div]

variable (K : Type*) [Field K] [NumberField K]

lemma cut_reflect (s : ℝ) :
    cut (haar K + charge K) (Iic 0) s = cut (haar K + charge K) (Ici 0) (1-s) := by
  unfold cut
  rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ici,
    reflect K ((show Measurable (fun t ↦ ep (s*t)) from (continuous_ep.comp (continuous_const.mul continuous_id)).measurable).indicator measurableSet_Iic)]
  congr 1; funext t
  by_cases ht : 0 ≤ t
  · simp only [indicator_of_mem (show -t ∈ Iic 0 by simpa),
      indicator_of_mem (show t ∈ Ici 0 by simpa), ← ep_add]
    congr 1; ring
  · simp [ht]

lemma cut_haar (h : moment K 2 < ⊤) (S) (s) :
    cut (haar K) S s = ENNReal.ofReal (pole K) * cut volume S s := by
  simp [cut, haar_eq K h]

lemma moment_reflect (h : moment K 2 < ⊤) {s} (hs : 1 < s) :
    moment K s = ENNReal.ofReal (pole K) * ENNReal.ofReal (s*(s-1))⁻¹ +
      (cut (charge K) (Ici 0) s + cut (charge K) (Ici 0) (1-s)) := by
  have h0 : 0 < s := by linarith
  have h1 : 0 < s-1 := by linarith
  have h2 := cut_reflect K s
  rw [cut_add, cut_add, cut_haar K h, cut_haar K h, cut_neg h0, cut_pos hs] at h2
  rw [show (s-1)⁻¹ = s⁻¹ + (s*(s-1))⁻¹ by field_simp; ring,
    ENNReal.ofReal_add (by positivity) (by positivity), mul_add, add_assoc] at h2
  have h3 := (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top)).mp h2
  have hp : moment K s = cut (charge K) (Iic 0) s + cut (charge K) (Ici 0) s := by
    have : NullSingletonClass (charge K) := ⟨charge_atomless K h⟩
    unfold cut moment
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici, ← compl_Iic,
      lintegral_add_compl _ measurableSet_Iic]
  rw [hp, h3]
  ac_rfl

def ray := complexMGF id ((charge K).restrict (Ici 0))

def xi (s : ℂ) := (pole K : ℂ) + s * (s-1) * (ray K s + ray K (1-s))

lemma xi_symm (s : ℂ) : xi K (1-s) = xi K s := by
  rw [xi, xi, sub_sub_cancel]; ring

lemma xi_one : xi K 1 = pole K := by simp [xi]

lemma cut_le_moment {s t : ℝ} (h : s ≤ t) :
    cut (charge K) (Ici 0) s ≤ moment K t := by
  refine le_trans (b := cut (charge K) (Ici 0) t)
    (lintegral_mono_ae ?_) (setLIntegral_le_lintegral ..)
  exact ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦
    ep_mono (mul_le_mul_of_nonneg_right h hx)

lemma mgf_eq_cut (s : ℝ) :
    mgf id ((charge K).restrict (Ici 0)) s = (cut (charge K) (Ici 0) s).toReal := by
  rw [mgf, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ (exp_pos _).le)
    (by fun_prop)]
  rfl

lemma ray_real (s : ℝ) : ray K s = (cut (charge K) (Ici 0) s).toReal := by
  rw [ray, complexMGF_ofReal, mgf_eq_cut]

lemma ray_bound {s : ℂ} {x : ℝ} (h : s.re ≤ x) (hx : moment K x < ⊤) :
    ‖ray K s‖ ≤ (moment K x).toReal := by
  refine norm_complexMGF_le_mgf.trans ?_
  rw [mgf_eq_cut]
  exact ENNReal.toReal_mono hx.ne (cut_le_moment K h)

def FinMoments := ∀ s, 1 < s → moment K s < ⊤

lemma entire_ray (h : FinMoments K) : Differentiable ℂ (ray K) := by
  intro s
  refine (analyticAt_complexMGF ?_).differentiableAt
  have hI : integrableExpSet id ((charge K).restrict (Ici 0)) = univ := by
    refine eq_univ_of_forall fun x ↦ ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (exp_pos _).le)]
    exact (cut_le_moment K (le_max_left x 2)).trans_lt (h _ (by linarith [le_max_right x (2:ℝ)]))
  simp [hI]

lemma entire_xi (h : FinMoments K) : Differentiable ℂ (xi K) := by
  have := entire_ray K h
  unfold xi; fun_prop

lemma xi_real (h : FinMoments K) {s : ℝ} (hs : 1 < s) :
    xi K s = ↑(s*(s-1) * (moment K s).toReal) := by
  rw [xi, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ray_real, ray_real]
  norm_cast
  rw [moment_reflect K (h 2 (by norm_num)) hs]
  have hp : 0 < s*(s-1) := mul_pos (by linarith) (by linarith)
  have h1 := ((cut_le_moment K (le_refl s)).trans_lt (h s hs)).ne
  have h2 := ((cut_le_moment K (show 1-s ≤ s by linarith)).trans_lt (h s hs)).ne
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add h1 h2,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ pole K from ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (by positivity)]
  rw [mul_add _ (pole K * _), mul_left_comm _ (pole K), mul_inv_cancel₀ hp.ne', mul_one]

end Conjectures.Bsd.ErXi.Zeta
end

/- Mellin transform of the Archimedean weights. -/

section
namespace Conjectures.Bsd.ErXi.Zeta

open Real Set MeasureTheory NumberField Module
open scoped ENNReal

variable (K : Type*) [Field K] [NumberField K]

open Classical in

def k : ℕ := if ∃ w : InfinitePlace K, w.IsReal then 2 else 1

def d : ℝ := finrank ℚ K
def copies := Fintype.card (InfinitePlace K)
def C : ℝ := d K / 2 * (rdLog K - log (2*π / k K))

lemma d_pos : 0 < d K := deg_cast_pos K

lemma k_cases : k K = 1 ∨ k K = 2 := by unfold k; split <;> simp

lemma k_pos : 0 < (k K : ℝ) := by rcases k_cases K with h | h <;> simp [h]

lemma k_rat : k ℚ = 2 := ite_eq_left ⟨.mk (Rat.castHom _),
  InfinitePlace.isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr (Subsingleton.elim ..))⟩

lemma k_complex [IsTotallyComplex K] : k K = 1 := by
  refine ite_eq_right ?_
  rintro ⟨w,h⟩
  have : w.mult = 2 := IsTotallyComplex.mult_eq w
  exact (by decide : ¬ (1:ℕ) = 2) ((InfinitePlace.mult_isReal ⟨w,h⟩).symm.trans this)

variable [IsGalois ℚ K]

lemma mult_k (w : InfinitePlace K) : w.mult * k K = 2 := by
  classical
  unfold k
  split
  · next h =>
      obtain ⟨v,hv⟩ := h
      have hw : w.IsReal := by
        obtain ⟨σ,h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
          v.embedding w.embedding (Subsingleton.elim ..)
        rw [← InfinitePlace.mk_embedding v, InfinitePlace.isReal_mk_iff] at hv
        rw [← InfinitePlace.mk_embedding w, ← h, InfinitePlace.isReal_mk_iff]
        exact hv.comp _
      simp [InfinitePlace.mult, hw]
  · next h =>
      have hw : ¬ w.IsReal := fun hw ↦ h ⟨w,hw⟩
      simp [InfinitePlace.mult, hw]

lemma copies_eq : (copies K : ℝ) = d K * k K / 2 := by
  rw [eq_div_iff (by norm_num)]
  unfold d copies
  norm_cast
  rw [← InfinitePlace.sum_mult_eq, Finset.sum_mul]
  simp [mult_k]

lemma mult_val (w : InfinitePlace K) : (w.mult : ℝ) = 2 / k K := by
  rw [eq_div_iff (k_pos K).ne']
  exact_mod_cast mult_k K w

lemma log_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x : ℝ, exp (2*a*x - r*(exp x)^2)) = exp (-a * log r) * Gamma a / 2 := by
  rw [eq_div_iff (by norm_num), ← integral_mul_const]
  rw [show exp (-a * log r) = (1/r)^a by
    rw [Real.rpow_def_of_pos (by positivity), one_div, log_inv]; congr 1; ring]
  rw [← integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  have him : (fun x : ℝ ↦ exp (2*x)) '' univ = Ioi 0 := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨log y / 2, trivial, by
      beta_reduce; rw [mul_div_cancel₀ _ (by simp), exp_log hy]⟩⟩
    rintro ⟨x,-,rfl⟩; exact exp_pos _
  rw [← him, integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (f := fun x ↦ exp (2*x))
    (f' := fun x ↦ exp (2*x) * (2*1))
    (fun x _ ↦ ((hasDerivAt_id' x).const_mul 2).exp.hasDerivWithinAt)
    (fun x _ y _ h ↦ exp_le_exp.mpr (by linarith)), setIntegral_univ]
  congr 1; funext x
  rw [Real.rpow_def_of_pos (exp_pos _), log_exp, smul_eq_mul, mul_one,
    mul_right_comm (exp (2*x)), ← exp_add, ← exp_add, two_mul x, exp_add x]
  congr 2; ring

def infFactor (s : ℝ) :=
  exp (C K * s) * (Gamma (s / k K) / 2)^copies K

omit [IsGalois ℚ K] in
lemma infFactor_pos {s : ℝ} (hs : 0 < s) : 0 < infFactor K s := by
  have := Gamma_pos_of_pos (div_pos hs (k_pos K))
  unfold infFactor; positivity

lemma cell_mellin (J : FI K) {s : ℝ} (hs : 0 < s) :
    (∫ y : Y K, exp (s * deg J y) * Point.weight y) =
      infFactor K s * exp (s * mass J) := by
  let r := 2*π / k K
  have hr : 0 < r := by have := k_pos K; unfold r; positivity
  let a := s / k K
  have ha : 0 < a := div_pos hs (k_pos K)
  let c := s * (offset K + mass J)
  have cell (y) : exp (s * deg J y) * Point.weight y = exp c *
      ∏ w, exp (2*a*y w - r*(exp (y w))^2) := by
    rw [Point.weight, ← exp_add, ← exp_sum, ← exp_add, deg,
      mul_add, add_assoc, sumArch, sumArch,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun w _ ↦ by rw [mult_val]; unfold a r; ring
  simp_rw [cell]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (f := fun (_ : InfinitePlace K) x ↦ exp (2*a*x - r*(exp x)^2))]
  rw [Finset.prod_const, Finset.card_univ, log_integral ha hr, mul_div_assoc, mul_pow,
    ← exp_nat_mul, ← mul_assoc, ← exp_add, infFactor, mul_right_comm (exp (C K * s)),
    ← exp_add]
  congr 2
  rw [← copies, copies_eq]
  unfold c a r C offset d
  have := k_pos K
  field_simp; ring

open Classical in
lemma cell_charge (J : FI K) {s : ℝ} (hs : 0 < s) :
    (∫⁻ y : Y K, ep (s * Point.b ⟨J,y⟩) * Point.W ⟨J,y⟩) =
      if 1 ≤ J then ENNReal.ofReal (infFactor K s) * ep (s * mass J) else 0 := by
  simp only [Point.W]
  split
  · have hi : Integrable (fun y ↦ exp (s * deg J y) * Point.weight y) := by
      by_contra hn
      exact (mul_pos (infFactor_pos K hs) (exp_pos _)).ne'
        ((cell_mellin K J hs).symm.trans (integral_undef hn))
    rw [ep, ← ENNReal.ofReal_mul (infFactor_pos K hs).le, ← cell_mellin K J hs,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (exp_pos _).le (exp_pos _).le)]
    simp_rw [ENNReal.ofReal_mul (exp_pos _).le]
    rfl
  · simp

omit [IsGalois ℚ K] in
lemma tsum_entire (f : FI K → ℝ≥0∞) :
    (∑' J, {J : FI K | 1 ≤ J}.indicator f J) =
      ∑' I : II K, f (entire I).val := by
  rw [← tsum_subtype]
  exact (entire.tsum_eq (fun J ↦ f J.val)).symm

lemma moment_mellin {s : ℝ} (hs : 0 < s) :
    moment K s = ENNReal.ofReal (infFactor K s) *
      ∑' I : II K, ep (-s * log (Ideal.absNorm I.val)) := by
  classical
  rw [moment, lintegral_charge K (show Measurable (fun t ↦ ep (s*t)) from (continuous_ep.comp (continuous_const.mul continuous_id)).measurable),
    Point.integrate
      ((continuous_ep.measurable.fun_comp
        (measurable_const.fun_mul Point.meas_b)).fun_mul Point.meas_W)]
  simp_rw [cell_charge K _ hs]
  refine (tsum_entire K (fun J ↦ ENNReal.ofReal (infFactor K s) *
    ep (s * mass J))).trans ?_
  simp_rw [entire_mass, mul_neg, neg_mul, ENNReal.tsum_mul_left]

end Conjectures.Bsd.ErXi.Zeta
end

/- Positive Euler products for a free factorization. -/

section
namespace Conjectures.Bsd.ErXi.FreeEuler

open Set Filter
open scoped ENNReal

variable {I A : Type*} [CancelCommMonoid A]

structure Atoms (I A : Type*) [CancelCommMonoid A] where
  g : I → A
  clean : I → A → Prop
  base (i) : clean i 1
  avoid (i j) : i ≠ j → ∀ a, clean i a → clean i (g j * a)
  dirty (i a) : ¬ clean i (g i * a)
  gen (p : A → Prop) : p 1 → (∀ i a, p a → p (g i * a)) → ∀ a, p a

namespace Atoms

variable (S : Atoms I A)

lemma cancel (i) {a b} (ha : S.clean i a) (hb : S.clean i b) (n m : ℕ)
    (h : S.g i ^ n * a = S.g i ^ m * b) : n = m ∧ a = b := by
  induction n generalizing m with
  | zero =>
    rw [pow_zero, one_mul] at h
    cases m with
    | zero => exact ⟨rfl, by simpa using h⟩
    | succ m =>
      rw [pow_succ', mul_assoc] at h
      exact (S.dirty i _ (h ▸ ha)).elim
  | succ n ih =>
    rw [pow_succ', mul_assoc] at h
    cases m with
    | zero =>
      rw [pow_zero, one_mul] at h
      exact (S.dirty i _ (h.symm ▸ hb)).elim
    | succ m =>
      rw [pow_succ', mul_assoc (S.g i) _ b] at h
      simpa using ih m (mul_left_cancel h)

lemma piece (χ : A →* ℝ≥0∞) (s : Finset I) :
    ∃ U : Set A, 1 ∈ U ∧
      (∀ i ∈ s, ∀ a ∈ U, S.g i * a ∈ U) ∧
      (∀ i ∉ s, ∀ a ∈ U, S.clean i a) ∧
      (∑' a : U, χ a) = ∏ i ∈ s, ∑' n : ℕ, (χ (S.g i))^n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨{1}, by simp [S.base]⟩
  | @insert i s hi ih =>
    obtain ⟨U,h1,hg,hc,he⟩ := ih
    let e (p : ℕ × U) := S.g i ^ p.1 * p.2.val
    have hinj : Function.Injective e := by
      rintro ⟨m,a⟩ ⟨n,b⟩ h
      obtain ⟨hm,ha⟩ := S.cancel i (hc i hi _ a.property) (hc i hi _ b.property) m n h
      exact Prod.ext hm (Subtype.ext ha)
    refine ⟨range e, ⟨⟨0,⟨1,h1⟩⟩, by simp [e]⟩, ?_, ?_, ?_⟩
    · rintro j hj _ ⟨⟨n,a⟩,rfl⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨⟨n+1,a⟩, by simp [e, pow_succ', mul_assoc]⟩
      · exact ⟨⟨n,⟨_,hg _ hj _ a.property⟩⟩, mul_left_comm ..⟩
    · rintro j hj _ ⟨⟨n,a⟩,rfl⟩
      simp only [Finset.mem_insert, not_or] at hj
      change S.clean j (S.g i ^ n * a.val)
      induction n with
      | zero => simpa using hc _ hj.2 _ a.property
      | succ n ihn =>
        rw [pow_succ', mul_assoc]
        exact S.avoid j i hj.1 _ ihn
    · rw [← (Equiv.ofInjective e hinj).tsum_eq, Finset.prod_insert hi, ← he]
      change (∑' p : ℕ × U, χ (S.g i ^ p.1 * p.2.val)) = _
      simp_rw [map_mul, map_pow, ENNReal.tsum_prod
        (f := fun (m : ℕ) (a : U) ↦ χ (S.g i)^m * χ a), ENNReal.tsum_mul_left,
        ENNReal.tsum_mul_right]

lemma euler (χ : A →* ℝ≥0∞) :
    HasProd (fun i ↦ ∑' n : ℕ, (χ (S.g i))^n) (∑' a, χ a) := by
  classical
  choose U h1 hg _ he using S.piece χ
  have h (a : A) : ∀ᶠ s in atTop, a ∈ U s := by
    refine S.gen (fun b ↦ ∀ᶠ s in atTop, b ∈ U s) (Eventually.of_forall h1) ?_ a
    intro i b hb
    filter_upwards [eventually_finset_mem_atTop i, hb] with s hi hb' using hg s _ hi _ hb'
  apply tendsto_order.2
  constructor
  · intro x hx
    rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hx
    obtain ⟨s,hs⟩ := hx
    filter_upwards [s.eventually_all.2 (fun a _ ↦ h a)] with t ht
    rw [← he, tsum_subtype]
    refine hs.trans_le (le_trans ?_ (ENNReal.sum_le_tsum (s := s)))
    exact Finset.sum_le_sum fun a ha ↦ by rw [indicator_of_mem (ht a ha)]
  · intro x hx
    filter_upwards with s
    rw [← he, tsum_subtype]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun a ↦ ?_)) hx
    by_cases ha : a ∈ U s <;> simp [ha]

end Atoms

end Conjectures.Bsd.ErXi.FreeEuler
end

/- Ideal factorization over rational primes. -/

section
namespace Conjectures.Bsd.ErXi.Zeta

open NumberField

variable (K : Type*) [Field K] [NumberField K]

abbrev Pr := Σ p : Nat.Primes, Over K p

variable {K}

namespace Pr
variable (i : Pr K)

abbrev prime : Ideal (𝓞 K) := i.2.val

omit [NumberField K] in lemma isp : i.prime.IsPrime := inferInstance

lemma nz : i.prime ≠ ⊥ :=
  Ideal.ne_bot_of_liesOver_of_ne_bot (bp_nonzero i.1) _

lemma max : i.prime.IsMaximal := i.isp.isMaximal i.nz

def atom : II K :=
  ⟨i.prime, mem_nonZeroDivisors_of_ne_zero i.nz⟩

omit [NumberField K] in
lemma ext {i j : Pr K} (h : i.prime = j.prime) : i = j := by
  have hb : bp i.1 = bp j.1 := by
    rw [Ideal.over_def i.prime (bp i.1), h, ← Ideal.over_def _ (bp j.1)]
  apply_fun Ideal.absNorm at hb
  have hp : i.1 = j.1 := Subtype.ext (by simpa [bp, Ideal.absNorm_span_natCast] using hb)
  obtain ⟨p,i⟩ := i
  obtain ⟨q,j⟩ := j
  obtain rfl : p = q := hp
  congr 1
  exact Subtype.ext h

omit [NumberField K] in
lemma of_max (P : Ideal (𝓞 K)) (hP : P.IsMaximal) :
    ∃ i : Pr K, i.prime = P := by
  let I := P.under ℤ
  have h : I.IsMaximal := inferInstance
  have hp : Prime I := (Ideal.prime_iff_isPrime h.ne_bot_of_isIntegral_int).mpr h.isPrime
  let p : Nat.Primes := ⟨_, (Int.prime_absNorm I).mpr hp⟩
  exact ⟨⟨p, ⟨P, hP.isPrime, ⟨Int.ideal_span_absNorm_eq_self I⟩⟩⟩, rfl⟩

end Pr

abbrev iiCancel : CancelCommMonoid (II K) where
  mul_left_cancel _ _ _ := mul_left_cancel

local instance : CancelCommMonoid (II K) := iiCancel

variable (K)

def factorization : FreeEuler.Atoms (Pr K) (II K) where
  g := Pr.atom
  clean i a := ¬ a.val ≤ i.prime
  base i h := i.isp.ne_top (top_le_iff.mp ((Ideal.one_eq_top.ge).trans h))
  avoid i j hn a ha h := by
    have hle := (i.isp.mul_le.mp h).resolve_right ha
    exact hn (Pr.ext (j.max.eq_of_le i.isp.ne_top hle).symm)
  dirty i a h := h Ideal.mul_le_left
  gen p hp step := by
    have wf : WellFounded (fun a b : II K => a.val > b.val) :=
      InvImage.wf _ wellFounded_gt
    intro a
    induction a using wf.induction with
    | h a ih =>
      by_cases ha : a.val = ⊤
      · exact (show a = 1 from Subtype.ext (ha.trans Ideal.one_eq_top.symm)) ▸ hp
      obtain ⟨P,hP,h⟩ := Ideal.exists_le_maximal _ ha
      obtain ⟨i,rfl⟩ := Pr.of_max P hP
      obtain ⟨b,hb⟩ := Ideal.dvd_iff_le.mpr h
      have ha0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
      rw [hb] at ha0
      let j : II K := ⟨b,mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul ha0)⟩
      obtain rfl : a = i.atom * j := Subtype.ext hb
      apply step _ _ (ih _ ?_)
      refine lt_of_le_of_ne Ideal.mul_le_right ?_
      intro he
      have h1 : i.atom * j = 1 * j := by rw [one_mul]; exact Subtype.ext he
      exact hP.ne_top ((congrArg Subtype.val (mul_right_cancel h1)).trans Ideal.one_eq_top)

end Conjectures.Bsd.ErXi.Zeta
end

section
namespace Conjectures.Bsd.ErXi.PNT

open Filter Real

def logp (p : Nat.Primes) : ℝ := log p.val

theorem logp_pos (p : Nat.Primes) : 0 < logp p := by
  exact log_pos (by exact_mod_cast p.property.one_lt)

end Conjectures.Bsd.ErXi.PNT
end

/- Dirichlet series and termwise differentiation. -/

section
namespace Conjectures.Bsd.ErXi.DirSeries

open PNT Set Filter
open scoped Topology

abbrev PP := Nat.Primes × ℕ+

namespace PP

variable (q : PP)

abbrev p := q.1
abbrev k := q.2.val
lemma k_pos : 0 < q.k := q.2.property

def y : ℝ := q.k * logp q.p

lemma y_pos : 0 < q.y :=
  mul_pos (by exact_mod_cast q.k_pos) (logp_pos q.p)

end PP

def Abs (c : PP → ℂ) (σ : ℝ) : Prop :=
  Summable fun q ↦ ‖c q‖ * Real.exp (-σ * q.y)

variable {c : PP → ℂ} {σ τ : ℝ}

lemma summable_prime (h : 1 < σ) :
    Summable fun p : Nat.Primes ↦ Real.exp (-σ * logp p) := by
  refine ((Real.summable_one_div_nat_rpow.mpr h).comp_injective
    (Subtype.val_injective (p := Nat.Prime))).congr fun p ↦ ?_
  dsimp
  rw [one_div, Real.rpow_def_of_pos (by exact_mod_cast p.property.pos), ← Real.exp_neg]
  congr 1
  unfold logp; ring

lemma summable_geo {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable fun n : ℕ+ ↦ Real.exp (-a * (n.val - b)) := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  refine ((h.mul_right (Real.exp (a*b))).comp_injective
    (show Function.Injective (fun n : ℕ+ ↦ n.val) from Subtype.val_injective)).congr fun n ↦ ?_
  dsimp
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

lemma abs_of_power_bound (b : ℝ) (hs : 0 < σ) (hb : 1 < σ * b) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ q, c q ≠ 0 → b ≤ q.k ∧ ‖c q‖ ≤ C) : Abs c σ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (((summable_prime hb).mul_of_nonneg
    (summable_geo (mul_pos hs hl) b)
    (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le)).mul_left C).of_nonneg_of_le
      (fun q ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) fun q ↦ ?_
  rw [← Real.exp_add]
  by_cases h : c q = 0
  · rw [h, norm_zero, zero_mul]
    positivity
  obtain ⟨hk,hc'⟩ := hc q h
  refine mul_le_mul hc' (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hC
  have hlp : Real.log 2 ≤ logp q.p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast q.p.property.two_le)
  change -(σ) * ((q.k:ℝ)*logp q.p) ≤ -(σ * b) * logp q.p + -(σ * Real.log 2) * ((q.k:ℝ)-b)
  linarith only [mul_nonneg hs.le (mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hlp))]

lemma abs_of_bound (h : 1 < σ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ q, ‖c q‖ ≤ C) : Abs c σ :=
  abs_of_power_bound 1 (lt_trans zero_lt_one h) (by rwa [mul_one]) C hC
    (fun q _ ↦ ⟨by exact_mod_cast q.k_pos, hc q⟩)

lemma summable_pp (h : 1 < σ) :
    Summable (fun q : PP ↦ Real.exp (-σ * q.y)) := by
  simpa only [Abs, norm_one, one_mul] using
    abs_of_bound (c := fun _ ↦ 1) h 1 zero_le_one (by simp)

lemma finite_y_le (x : ℝ) : {q : PP | q.y ≤ x}.Finite := by
  have hf := (summable_pp (σ := 2) (by norm_num)).tendsto_cofinite_zero
  refine (mem_cofinite.mp (hf.eventually (gt_mem_nhds (Real.exp_pos (-2*x))))).subset ?_
  intro q (hq : q.y ≤ x)
  change ¬ Real.exp (-2 * q.y) < Real.exp (-2*x)
  rw [Real.exp_lt_exp]
  linarith

def through (x : ℝ) : Finset PP := (finite_y_le x).toFinset

@[simp] lemma mem_through {x : ℝ} {q : PP} : q ∈ through x ↔ q.y ≤ x :=
  Set.Finite.mem_toFinset _

lemma Abs.mono (h : Abs c σ) (hle : σ ≤ τ) : Abs c τ :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun q ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [q.y_pos])) (norm_nonneg _))
    h

def diff (c : PP → ℂ) (q : PP) : ℂ := c q * q.y

lemma Abs.diff (h : Abs c σ) (hlt : σ < τ) : Abs (diff c) τ := by
  refine (Summable.mul_left (τ-σ)⁻¹ h).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun q ↦ ?_)
  rw [DirSeries.diff, norm_mul, Complex.norm_real, Real.norm_of_nonneg q.y_pos.le]
  have he := Real.exp_add ((τ-σ) * q.y) (-τ * q.y)
  rw [show (τ-σ)*q.y + -τ*q.y = -σ*q.y by ring] at he
  rw [he]
  rw [le_inv_mul_iff₀ (sub_pos.mpr hlt)]
  have he' : (τ-σ) * q.y ≤ Real.exp ((τ-σ)*q.y) := by
    linarith only [Real.add_one_le_exp ((τ-σ)*q.y)]
  linarith only [mul_le_mul_of_nonneg_right he'
    (mul_nonneg (norm_nonneg (c q)) (Real.exp_pos (-τ*q.y)).le)]

def term (c : PP → ℂ) (s : ℂ) (q : PP) := c q * Complex.exp (-s * q.y)

def total (c : PP → ℂ) (s : ℂ) := ∑' q, term c s q

variable {s : ℂ}

lemma norm_term (q : PP) : ‖term c s q‖ = ‖c q‖ * Real.exp (-s.re * q.y) := by
  simp [term, Complex.norm_exp]

lemma Abs.sum (h : Abs c s.re) : Summable (term c s) :=
  .of_norm (by simp_rw [norm_term]; exact h)

lemma Abs.hasSum (h : Abs c s.re) : HasSum (term c s) (total c s) :=
  h.sum.hasSum

lemma half_open (x : ℝ) : IsOpen {s : ℂ | x < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

lemma half_conn (x : ℝ) : IsPreconnected {s : ℂ | x < s.re} :=
  (convex_halfSpace_gt Complex.reLm.isLinear x).isPreconnected

lemma Abs.hasDerivAt (h : Abs c σ) (hs : σ < s.re) :
    HasDerivAt (total c) (-total (DirSeries.diff c) s) s := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [total, ← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun q s ↦ term c s q)
    (g' := fun q s ↦ -term (DirSeries.diff c) s q)
    (h.diff hτ) (half_open τ) (half_conn τ) ?_ ?_ hτ' (h.mono hs.le).sum hτ'
  · intro q z _
    unfold term DirSeries.diff
    refine (((hasDerivAt_id' z).neg.mul_const (q.y : ℂ)).cexp.const_mul (c q)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  · intro q z (hz : τ < z.re)
    rw [norm_neg, norm_term]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [q.y_pos])) (norm_nonneg _)

end Conjectures.Bsd.ErXi.DirSeries
end

/- The Euler product for number field ideals. -/

section
namespace Conjectures.Bsd.ErXi.Zeta

open DirSeries PNT NumberField Real
open scoped ENNReal

variable (K : Type*) [Field K]

def coeff (q : PP) : ℝ :=
  if ffac K q.p ∣ q.k then ffac K q.p * (gfac K q.p : ℝ) else 0

def von (q : PP) := coeff K q * logp q.p
def lc (q : PP) := coeff K q / q.k

def logits := total (fun q ↦ (lc K q : ℂ))
def pitch := total (fun q ↦ (von K q : ℂ))

lemma coeff_nonneg (q : PP) : 0 ≤ coeff K q := by unfold coeff; split <;> positivity
lemma von_nonneg (q : PP) : 0 ≤ von K q := mul_nonneg (coeff_nonneg K q) (logp_pos _).le
lemma lc_nonneg (q : PP) : 0 ≤ lc K q := div_nonneg (coeff_nonneg K q) (by positivity)

lemma coeff_rat (q : PP) : coeff ℚ q = 1 := by simp [coeff, ffac_rat, gfac_rat]

lemma diff_lc :
    DirSeries.diff (fun q ↦ (lc K q : ℂ)) = fun q ↦ (von K q : ℂ) := by
  funext q
  rw [DirSeries.diff, ← Complex.ofReal_mul]
  congr 1
  unfold von lc PP.y
  rw [← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast q.k_pos.ne')]

variable [NumberField K] [IsGalois ℚ K] {σ : ℝ}

lemma coeff_le (q : PP) : coeff K q ≤ d K := by
  unfold coeff
  split
  · unfold d
    rw [← factor_count K q.p]
    exact_mod_cast Nat.le_mul_of_pos_left _ (efac_pos K q.p)
  exact (d_pos K).le

lemma abs_lc (hs : 1 < σ) : Abs (fun q ↦ (lc K q : ℂ)) σ :=
  abs_of_bound hs _ (d_pos K).le fun q ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (lc_nonneg K q)]
    exact (div_le_self (coeff_nonneg K q) (by exact_mod_cast q.k_pos : (1:ℝ) ≤ q.k)).trans
      (coeff_le K q)

lemma abs_von (hs : 1 < σ) : Abs (fun q ↦ (von K q : ℂ)) σ := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [← diff_lc]
  exact (abs_lc K hτ).diff hτ'

lemma deriv_logits {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (logits K) (-pitch K s) s := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [pitch, ← diff_lc]
  exact (abs_lc K hτ).hasDerivAt hτ'

lemma sum_real_logits (hs : 1 < σ) :
    HasSum (fun q ↦ lc K q * exp (-σ * q.y)) (logits K σ).re ∧
      ((logits K σ).re : ℂ) = logits K σ := by
  have hσ : 1 < (σ : ℂ).re := hs
  have h : HasSum (fun q ↦ ((lc K q * exp (-σ * q.y) : ℝ) : ℂ)) (logits K σ) := by
    push_cast
    exact (abs_lc K hσ).hasSum
  have hr := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at hr
  exact ⟨hr, (Complex.hasSum_ofReal.mpr hr).unique h⟩

lemma logits_anti {τ : ℝ} (hs : 1 < σ) (hle : σ ≤ τ) :
    (logits K τ).re ≤ (logits K σ).re := by
  refine hasSum_le (fun q ↦ ?_) (sum_real_logits K (hs.trans_le hle)).1 (sum_real_logits K hs).1
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [q.y_pos])) (lc_nonneg K q)

private def weight (σ : ℝ) (p : Nat.Primes) := exp (-σ * (ffac K p * logp p))

private lemma weight_lt (hs : 1 < σ) (p : Nat.Primes) : weight K σ p < 1 :=
  exp_lt_one_iff.mpr (by
    exact mul_neg_of_neg_of_pos (by linarith) (mul_pos
      (by exact_mod_cast ffac_pos K p) (logp_pos p)))

private lemma atom_logits (hs : 1 < σ) (p : Nat.Primes) :
    HasSum (fun n : ℕ+ ↦ lc K (p,n) * exp (-σ * PP.y (p,n)))
      (gfac K p * -log (1-weight K σ p)) := by
  have hf := ffac_pos K p
  let i (n : ℕ) : ℕ+ := ⟨ffac K p * (n+1), by positivity⟩
  have hi : Function.Injective i := by
    intro n m h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hf (congrArg Subtype.val h))
  simp only [lc, coeff, PP.y, PP.p, PP.k]
  apply (hi.hasSum_iff (fun x hx ↦ ?_)).mp
  · have hlt : |weight K σ p| < 1 := by
      rw [weight, abs_of_pos (exp_pos _)]
      exact weight_lt K hs p
    refine ((hasSum_pow_div_log_of_abs_lt_one hlt).mul_left _).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply]
    simp [i, weight, ← exp_nat_mul]
    field_simp
  · rw [ite_eq_right, zero_div, zero_mul]
    rintro ⟨(_|n), h⟩
    · simp at h
    · exact hx ⟨n, Subtype.ext h.symm⟩

private lemma pr_logits (hs : 1 < σ) :
    HasSum (fun i : Pr K ↦ -log (1-weight K σ i.1)) (logits K σ).re := by
  have := finite_over K
  have h : HasSum (fun p ↦ ∑' _ : Over K p, -log (1-weight K σ p)) (logits K σ).re := by
    refine (sum_real_logits K hs).1.prod_fiberwise fun p ↦ ?_
    rw [tsum_const, nsmul_eq_mul, Nat.card_coe_set_eq]
    exact atom_logits K hs p
  have hsum : Summable (fun i : Pr K ↦ -log (1-weight K σ i.1)) := by
    refine (summable_sigma_of_nonneg (fun i ↦ ?_)).mpr
      ⟨fun _ ↦ summable_of_hasFiniteSupport (Set.toFinite _), h.summable⟩
    exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (weight_lt K hs i.1).le)
      (sub_le_self _ (exp_pos _).le))
  rw [← h.tsum_eq, ← hsum.tsum_sigma]
  exact hsum.hasSum

local instance : CancelCommMonoid (II K) := iiCancel

lemma moment_form (hs : 1 < σ) :
    moment K σ = ENNReal.ofReal (infFactor K σ * exp (logits K σ).re) := by
  have hs' := lt_trans zero_lt_one hs
  rw [moment_mellin K hs', ENNReal.ofReal_mul (infFactor_pos K hs').le]
  have nz (i : II K) : (Ideal.absNorm i.val : ℝ) ≠ 0 := by
    rw [Ne, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff]
    exact mem_nonZeroDivisors_iff_ne_zero.mp i.property
  let χ : II K →* ℝ≥0∞ := {
    toFun i := ep (-σ * log (Ideal.absNorm i.val))
    map_one' := by simp [ep]
    map_mul' i j := by
      rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, log_mul (nz i) (nz j), mul_add, ep_add]
  }
  congr 1
  apply ((factorization K).euler χ).unique
  have h := (pr_logits K hs).rexp
  unfold HasProd at *
  refine ((ENNReal.continuous_ofReal.tendsto _).comp h).congr' ?_
  filter_upwards with s
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (exp_pos _).le)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hw : χ ((factorization K).g i) = ENNReal.ofReal (weight K σ i.1) := by
    change ep (-σ * log (Ideal.absNorm i.2.val)) = _
    rw [norm_over K, Nat.cast_pow, log_pow]
    rfl
  have hl := weight_lt K hs i.1
  have hp : 0 ≤ weight K σ i.1 := (exp_pos _).le
  have hg := hasSum_geometric_of_lt_one hp hl
  rw [exp_neg, exp_log (sub_pos.mpr hl), ← hg.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hp _) hg.summable]
  simp_rw [hw, ENNReal.ofReal_pow hp]

end Conjectures.Bsd.ErXi.Zeta
end

/- Continuation of the formula from the real axis and the logarithmic derivative. -/

section
namespace Conjectures.Bsd.ErXi.Zeta

open Complex Filter Set
open scoped Topology

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

lemma moments : FinMoments K := by
  intro s hs; rw [moment_form K hs]; exact ENNReal.ofReal_lt_top

lemma moment_pos {s : ℝ} (hs : 1 < s) : 0 < moment K s := by
  rw [moment_form K hs]
  exact ENNReal.ofReal_pos.mpr
    (mul_pos (infFactor_pos K (by linarith)) (Real.exp_pos _))

lemma moment_real {s : ℝ} (hs : 1 < s) :
    (moment K s).toReal = infFactor K s * Real.exp (logits K s).re := by
  rw [moment_form K hs, ENNReal.toReal_ofReal]
  exact mul_nonneg (infFactor_pos K (by linarith)).le (Real.exp_pos _).le

lemma pole_positive : 0 < pole K :=
  pole_pos K (moments K 2 (by norm_num)) (moment_pos K (by norm_num))

lemma xi_entire : Differentiable ℂ (xi K) := entire_xi K (moments K)

structure Jet (f : ℂ → ℂ) (v s : ℂ) : Prop where
  nz : f s ≠ 0
  hd : HasDerivAt f (f s * v) s

namespace Jet
variable {f g : ℂ → ℂ} {s a b : ℂ}

lemma mul (hf : Jet f a s) (hg : Jet g b s) : Jet (fun z ↦ f z * g z) (a+b) s :=
  ⟨mul_ne_zero hf.nz hg.nz, (hf.hd.mul hg.hd).congr_deriv (by ring)⟩

lemma const (c : ℂ) (hc : c ≠ 0) : Jet (fun _ ↦ c) 0 s :=
  ⟨hc, (hasDerivAt_const s c).congr_deriv (by simp)⟩

lemma pow (hf : Jet f a s) (n : ℕ) : Jet (fun z ↦ f z ^ n) (n * a) s := by
  induction n with
  | zero => simpa using const (s := s) _ one_ne_zero
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hf

lemma of_exp (hf : HasDerivAt f a s) : Jet (fun z ↦ exp (f z)) a s :=
  ⟨exp_ne_zero _, hf.cexp⟩

lemma of_deriv (hf : HasDerivAt f a s) (hne : f s ≠ 0) : Jet f (a / f s) s :=
  ⟨hne, hf.congr_deriv (by field_simp)⟩

lemma congr (hf : Jet f a s) (e : g =ᶠ[𝓝 s] f) : Jet g a s :=
  ⟨e.self_of_nhds.trans_ne hf.nz, by rw [e.self_of_nhds]; exact hf.hd.congr_of_eventuallyEq e⟩

lemma logDeriv_eq (hf : Jet f a s) : logDeriv f s = a := by
  rw [logDeriv_apply, hf.hd.deriv, div_eq_iff hf.nz, mul_comm]

end Jet

def regular (s : ℂ) :=
  s * (exp (C K * s) * (Gamma (s / k K) / 2)^copies K)

variable {s : ℂ}

lemma regular_jet (hs : 0 < s.re) :
    Jet (regular K) (1/s + (C K + d K / 2 * digamma (s/k K))) s := by
  have hsn : s ≠ 0 := fun e ↦ (by simp [e] at hs)
  have hsk : 0 < (s/(k K : ℂ)).re := by
    simp
    exact div_pos hs (k_pos K)
  refine (Jet.of_deriv (hasDerivAt_id' s) hsn).mul (Jet.mul ?_ ?_)
  · exact Jet.of_exp (((hasDerivAt_id' s).const_mul _).congr_deriv (mul_one _))
  have hd := differentiableAt_Gamma (s/k K) fun m e ↦ by
    rw [e, neg_re, natCast_re] at hsk
    linarith [(Nat.cast_nonneg (α := ℝ) m)]
  have hn := Gamma_ne_zero_of_re_pos hsk
  have h := hd.hasDerivAt.comp s ((hasDerivAt_id' s).div_const (k K : ℂ))
  have hk : (k K : ℂ) ≠ 0 := by exact_mod_cast (k_pos K).ne'
  have hc := congrArg ofReal (copies_eq K)
  push_cast at hc
  convert! (Jet.of_deriv (h.div_const 2) (div_ne_zero hn (by norm_num))).pow (copies K) using 1
  rw [digamma_def, logDeriv_apply, hc]
  simp only [Function.comp_apply]
  field_simp

def form (s : ℂ) :=
  regular K s * (s - 1) * exp (logits K s)

def formGrad (s : ℂ) :=
  1/s + (C K + d K / 2 * digamma (s/k K)) + 1/(s-1) - pitch K s

lemma form_jet (hs : 1 < s.re) :
    Jet (form K) (formGrad K s) s := by
  have hne : s ≠ 1 := fun e ↦ (by simp [e] at hs)
  exact ((regular_jet K (by linarith)).mul (Jet.of_deriv
    ((hasDerivAt_id' s).sub_const 1) (sub_ne_zero.mpr hne))).mul (Jet.of_exp (deriv_logits K hs))

lemma axis_freq (P : ℂ → Prop) (x : ℝ) (h : ∀ y : ℝ, x < y → P y) :
    ∃ᶠ s in 𝓝[≠] (x : ℂ), P s := by
  have ht : Tendsto ofReal (𝓝[>] x) (𝓝[≠] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,
        (eventually_mem_nhdsWithin).mono (fun _ hy ↦ ofReal_injective.ne (ne_of_gt hy))⟩
  intro hn
  obtain ⟨y, hy, hny⟩ := ((eventually_mem_nhdsWithin).and (ht.eventually hn)).exists
  exact hny (h y hy)

lemma formula (hs : 1 < s.re) : xi K s = form K s := by
  have hd : DifferentiableOn ℂ (form K) {z | 1 < z.re} :=
    fun z hz ↦ (form_jet K hz).hd.differentiableAt.differentiableWithinAt
  have h2 : 1 < ((2 : ℝ) : ℂ).re := by norm_num
  refine ((xi_entire K).differentiableOn.analyticOnNhd
    (DirSeries.half_open 1)).eqOn_of_preconnected_of_frequently_eq
      (hd.analyticOnNhd (DirSeries.half_open 1)) (DirSeries.half_conn 1)
      (z₀ := ((2 : ℝ) : ℂ)) h2 (axis_freq _ 2 ?_) hs
  intro y hy
  have hy' : 1 < y := by linarith
  rw [xi_real K (moments K) hy', moment_real K hy', infFactor, form, regular]
  push_cast
  rw [(sum_real_logits K hy').2, ← Gamma_ofReal]
  push_cast
  ac_rfl

lemma xi_jet (hs : 1 < s.re) : Jet (xi K) (formGrad K s) s :=
  (form_jet K hs).congr (by
    filter_upwards [(DirSeries.half_open 1).mem_nhds hs] with z hz using formula K hz)

end Conjectures.Bsd.ErXi.Zeta
end

end

open Conjectures.Bsd.ErXi.Zeta in
theorem Conjectures.Bsd.ClosureErZetaXiFormulaTheory : (Conjectures.Bsd.ErUpperMegaB.Zeta.XiFormulaTheory) := by
  refine ⟨fun K _ _ _ => moments K, fun K _ _ _ => pole_positive K,
    fun K _ _ _ => xi_entire K, fun K _ _ _ s => xi_symm K s,
    fun K _ _ _ _ h => xi_real K (moments K) h,
    fun K _ _ _ _ h => formula K h, ?_⟩
  intro K _ _ _ s hs
  have h := xi_jet K hs
  exact ⟨h.nz, h.hd⟩
