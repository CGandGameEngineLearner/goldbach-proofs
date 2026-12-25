import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvApproxP257S1Pads.M01S1Pads

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Mechanically ported into Conjectures.Bsd.ShaAvApproxP257S1Pads namespace.

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S1Pads


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.Place.Basic ====
section
section

noncomputable section



namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}


private lemma norm_rat_aux (q : ℕ) [Fact q.Prime] (x : ℚ) : ‖(x : PadicComplex q)‖ = ‖(x : Padic q)‖ := by
  have h := norm_algebraMap (PadicComplex q) (x : Padic q)
  rw [map_ratCast, norm_one, mul_one] at h; exact h

lemma cp_norm_rat (p : Nat.Primes) (x : ℚ) : ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := norm_rat_aux p.val x

lemma cp_norm_nat (p : Nat.Primes) (x : ℕ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x

lemma cp_norm_int (p : Nat.Primes) (x : ℤ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x

lemma cp_norm_p (p : Nat.Primes) : ‖(p.val : Cp p)‖ = (p.val : ℝ)⁻¹ :=
  (cp_norm_nat ..).trans Padic.norm_p

lemma cp_norm_nat_lt {x : ℕ} : ‖(x : Cp p)‖ < 1 ↔ p.val ∣ x := by
  rw [cp_norm_nat, lt_iff_le_and_ne]
  have h : ‖(x : Padic p.val)‖ ≤ 1 := by rw [← Int.cast_natCast]; exact Padic.norm_int_le_one (p:=p.val) x
  simp [Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd, h]

lemma cp_norm_nat_unit {x : ℕ} : ‖(x : Cp p)‖ = 1 ↔ ¬ p.val ∣ x := by
  rw [cp_norm_nat, Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd]

lemma cp_norm_int_unit {x : ℤ} : ‖(x : Cp p)‖ = 1 ↔ ¬ (p.val : ℤ) ∣ x := by
  rw [cp_norm_int, Padic.norm_intCast_eq_one_iff,
    isCoprime_comm, (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd]


def cpInt (p : Nat.Primes) : ValuationSubring (Cp p) :=
  { carrier := {x | ‖x‖ ≤ 1}, zero_mem' := by simp only [Set.mem_ofPred_eq, norm_zero, zero_le_one], one_mem' := by simp only [Set.mem_ofPred_eq, norm_one, le_refl], add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    mul_mem' := fun {x y} hx hy => by
      show ‖x * y‖ ≤ 1; rw [norm_mul]
      exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
    neg_mem' := fun {x} hx => by simpa only [Set.mem_ofPred_eq, norm_neg] using hx
    mem_or_inv_mem' := fun x => by
      show ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1; rw [norm_inv]
      exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀ }


omit [NumberField K] in
lemma finEmb_norm_le_one (v : FinEmb K p) (x : 𝓞 K) : ‖v x‖ ≤ 1 := by

  have h : IsIntegral (cpInt p) (v x) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) v (Subsingleton.elim ..) x.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2

lemma rat_integer {x : ℚ} (hx : ∀ p : Nat.Primes, ‖(x : Cp p)‖ ≤ 1) :
    ∃ z : ℤ, (z : ℚ) = x := by
  suffices x.den = 1 from ⟨_, by simpa [this] using (Rat.den_mul_eq_num x).symm⟩
  by_contra ne
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd ne
  let p : Nat.Primes := ⟨q,hq⟩
  have hn : ¬ q ∣ x.num.natAbs := hq.coprime_iff_not_dvd.mp
    (x.reduced.symm.of_dvd_left hd)
  have eq := congrArg (fun z : ℚ => ‖(z : Cp p)‖) (Rat.den_mul_eq_num x)
  push_cast at eq
  have : ‖(x.num : Cp p)‖ = 1 := cp_norm_int_unit.mpr (by rw [← Int.dvd_natAbs]; exact_mod_cast hn)
  rw [norm_mul, this] at eq
  exact ne_of_lt (OAI.OrderedMultiplication.mul_lt_one_of_left_lt (norm_nonneg _) (cp_norm_nat_lt.mpr hd) (by simpa [mul_one] using hx p)) (by simpa [mul_one] using eq)

open Polynomial


lemma integral_of_fin {x : K} (hx : ∀ (p : Nat.Primes) (v : FinEmb K p), ‖v x‖ ≤ 1) :
    IsIntegral ℤ x := by
  classical
  have hm := minpoly.monic (IsIntegral.of_finite ℚ x)
  suffices minpoly ℚ x ∈ lifts (algebraMap ℤ ℚ) by
    obtain ⟨P,hP⟩ := (mem_lifts _).mp this
    refine ⟨P, monic_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) (hP.symm ▸ hm), ?_⟩
    show aeval x P = 0
    rw [← aeval_map_algebraMap ℚ, hP, minpoly.aeval]
  rw [lifts_iff_coeff_lifts]
  intro n
  apply rat_integer
  intro p
  let R := cpInt p
  suffices h : (minpoly ℚ x).map (algebraMap ℚ (Cp p)) ∈ lifts (algebraMap R (Cp p)) by
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).mp h n
    rw [coeff_map, eq_ratCast] at hc
    rw [← hc]
    exact c.2
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hm.map _)]
  apply Multiset.prod_induction _ _ (fun _ _ => mul_mem) (one_mem _)
  intro b hb
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hb
  have : z ∈ (minpoly ℚ x).rootSet (Cp p) := by simpa [rootSet_def] using hz
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at this
  obtain ⟨v,rfl⟩ := this
  exact ⟨X - C (⟨_,hx p v⟩ : R), by simp⟩

open Filter

def finPlaces (K : Type*) [Field K] [NumberField K] (s : Finset Nat.Primes) :
    Finset (FinPlace K) := s.sigma fun _ => Finset.univ

lemma mem_finPlaces (s : Finset Nat.Primes) (v : FinPlace K) :
    v ∈ finPlaces K s ↔ v.1 ∈ s := by simp [finPlaces]

lemma cofinite_finPlace (P : FinPlace K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ p in cofinite, ∀ v, P ⟨p,v⟩ := by
  rw [eventually_cofinite, eventually_cofinite]
  constructor
  · intro h
    apply (h.image Sigma.fst).subset
    intro p hp
    obtain ⟨v,hv⟩ := not_forall.mp hp
    exact ⟨⟨p,v⟩,hv,rfl⟩
  · intro h
    apply (finPlaces K h.toFinset).finite_toSet.subset
    rintro ⟨p,v⟩ hp
    rw [Finset.mem_coe, mem_finPlaces, Set.Finite.mem_toFinset]
    intro hall; exact hp (hall v)

lemma cofinite_place (P : Place K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ v in cofinite, P (.fin v) := by
  constructor
  · exact fun h => Function.Injective.tendsto_cofinite (f := Place.fin)
      (fun _ _ => Conjectures.Bsd.ShaAvCoarseV1.Place.fin.inj) |>.eventually h
  rw [eventually_cofinite, eventually_cofinite]
  intro h
  apply ((Set.finite_range Place.arch).union (h.image Place.fin)).subset
  rintro (σ|v) hv
  · exact .inl ⟨σ,rfl⟩
  · exact .inr ⟨v,hv,rfl⟩


lemma integral_multiple (x : K) :
    ∃ n : ℤ, n ≠ 0 ∧ IsIntegral ℤ ((n : K) * x) := by
  have h := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsIntegral.of_finite ℚ x).isAlgebraic
  simpa [zsmul_eq_mul] using h.exists_integral_multiple

lemma cofinite_nat_unit {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ p in cofinite, ‖(n : Cp p)‖ = 1 := by
  have h : ∀ᶠ p in cofinite, p ∉ n.primeFactors := by
    simp only [eventually_cofinite, not_not]; exact n.primeFactors.finite_toSet
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h] with p hp
  exact cp_norm_nat_unit.mpr fun h => hp (Nat.mem_primeFactors.mpr ⟨p.prop,h,hn⟩)

lemma cofinite_abs_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, Place.abs v x ≤ 1 := by
  obtain ⟨n, hn, hi⟩ := integral_multiple x
  rw [cofinite_place, cofinite_finPlace]
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr hn)] with p hp v
  have hu : ‖(n : Cp p)‖ = 1 := by
    rw [cp_norm_int_unit, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact cp_norm_nat_unit.mp hp
  have h : ‖v (n*x)‖ ≤ 1 := finEmb_norm_le_one v ⟨_, hi⟩
  change ‖v x‖ ≤ 1
  simpa [hu, norm_mul] using h

lemma cofinite_abs_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, Place.abs v x = 1 := by
  filter_upwards [cofinite_abs_le_one x, cofinite_abs_le_one x⁻¹] with v h hi
  exact h.antisymm (by rwa [map_inv₀, inv_le_one₀ ((Place.abs v).pos hx)] at hi)


lemma cofinite_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (Place.abs v x) = 0 := by
  by_cases h : x = 0
  · simp [h]
  filter_upwards [cofinite_abs_eq_one h] with v hv
  simp [hv]

variable {f g : Place K → ℝ}

lemma psum_add (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0) :
    psum (fun v => f v + g v) = psum f + psum g := by
  dsimp only [psum, Conjectures.Bsd.ShaAvCoarseV1.psum]; rw [finsum_add_distrib hf hg, add_div]

lemma psum_nonneg (hf : ∀ v, 0 ≤ f v) : 0 ≤ psum f :=
  div_nonneg (finsum_nonneg hf) (by positivity)

lemma psum_mono (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0)
    (h : ∀ v, f v ≤ g v) : psum f ≤ psum g := by
  dsimp only [psum, Conjectures.Bsd.ShaAvCoarseV1.psum]; rw [← sub_nonneg, ← sub_div, ← finsum_sub_distrib hg hf]
  exact psum_nonneg (f := fun v => g v - f v) fun v => sub_nonneg.mpr (h v)


lemma psum_finite_basic (s : Finset (FinPlace K))
    (hf : ∀ v, v ∉ s → f (.fin v) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ v ∈ s, f (.fin v)) / finrank ℚ K := by
  let a : Arch K ↪ Place K := ⟨_, fun _ _ => Conjectures.Bsd.ShaAvCoarseV1.Place.arch.inj⟩
  let b : FinPlace K ↪ Place K := ⟨_, fun _ _ => Conjectures.Bsd.ShaAvCoarseV1.Place.fin.inj⟩
  have hd : Disjoint (Finset.univ.map a) (s.map b) := by
    simp [Finset.disjoint_left, a, b]
  dsimp only [psum, Conjectures.Bsd.ShaAvCoarseV1.psum]; rw [finsum_eq_sum_of_support_subset f
      (s := Finset.disjUnion _ _ hd),
    Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  · rfl
  · rintro (σ|v) h
    · exact Finset.mem_disjUnion.mpr (.inl (Finset.mem_map.mpr ⟨σ, Finset.mem_univ σ, rfl⟩))
    · have hv : v ∈ s := by_contradiction fun h' => h (hf v h')
      exact Finset.mem_disjUnion.mpr (.inr (Finset.mem_map.mpr ⟨v, hv, rfl⟩))

lemma psum_finite (s : Finset Nat.Primes)
    (hf : ∀ p, p ∉ s → ∀ v, f (.fin ⟨p,v⟩) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ p ∈ s, ∑ v, f (.fin ⟨p,v⟩)) / finrank ℚ K := by
  rw [psum_finite_basic (finPlaces K s), Finset.sum_sigma']
  · rfl
  · intro v hv; exact hf _ (by simpa [mem_finPlaces] using hv) _

end OAI.NumberTheory.RankCircuits
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.XL.North.Pole ====
section
/-! # Global and local Galois choices for XL -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

abbrev GQ := Gal(QB/ℚ)
abbrev GLoc := Gal(QL p/ℚ_[p])

def resC : Gal(ℂ/ℚ) →* GQ := AlgEquiv.restrictNormalHom QB

lemma arch_resC (g : Gal(ℂ/ℚ)) (x : QB) : arch (resC g x) = g (arch x) :=
  g.restrictNormal_commutes QB x

def loc : GLoc p →* GQ := (AlgEquiv.restrictNormalHom QB).comp (AlgEquiv.restrictScalarsHom ℚ)

lemma via_loc (g : GLoc p) (x : QB) : via p (loc p g x) = g (via p x) :=
  (g.restrictScalars ℚ).restrictNormal_commutes QB x

def conjInf : GQ := resC (Complex.conjAe.restrictScalars ℚ)

open scoped ComplexConjugate in
lemma arch_conjInf (x : QB) : arch (conjInf x) = conj (arch x) :=
  arch_resC (Complex.conjAe.restrictScalars ℚ) x

lemma conjInf_sq : conjInf ^ 2 = 1 := by
  ext x
  apply arch.injective
  simp [pow_two, arch_conjInf]

section Krull
variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

lemma eventually_eval (g : Gal(L/K)) (x : L) : ∀ᶠ h : Gal(L/K) in 𝓝 g, h x = g x := by
  let S : Set Gal(L/K) := MulAction.stabilizer Gal(L/K) x
  have ho : IsOpen S := stabilizer_isOpen_of_isIntegral x
  have hj : g⁻¹ * g ∈ S := by rw [inv_mul_cancel]; exact Subgroup.one_mem _
  apply ((continuous_const.mul continuous_id).continuousAt.eventually (ho.eventually_mem hj)).mono
  intro h (he : g⁻¹ (h x) = x)
  simpa using congrArg g he

lemma locally_eval (x : L) : IsLocallyConstant (fun g : Gal(L/K) => g x) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr (fun g => eventually_eval K g x)

end Krull

lemma norm_gloc {p : Nat.Primes} (g : GLoc p) (x : QL p) : ‖g x‖ = ‖x‖ := by
  simpa only [NormedAlgebra.norm_eq_spectralNorm ℚ_[p]] using (spectralNorm_eq_of_equiv g x).symm

open Polynomial in
lemma descends (K : Type*) {L : Type*} [Field K] [Field L] [IsAlgClosed K] [Algebra K L]
    {x : L} (h : IsAlgebraic K x) : ∃ y, algebraMap K L y = x := by
  obtain ⟨f, hf, he⟩ := h
  exact (IsAlgClosed.splits f).mem_range_of_isRoot hf (by simpa [IsRoot, eval_map, aeval_def] using he)

section zeta
open Real

private lemma zeta_exists (n : ℕ) : ∃ x, arch x = Complex.exp (2*π*Complex.I/n) := by
  obtain rfl | hn := eq_or_ne n 0
  · exact ⟨1, by simp⟩
  exact descends QB (((Complex.isPrimitiveRoot_exp n hn).isIntegral
    (Nat.pos_of_ne_zero hn)).tower_top).isAlgebraic

def zeta (n : ℕ) : QB := (zeta_exists n).choose

lemma arch_zeta (n : ℕ) : arch (zeta n) = Complex.exp (2*π*Complex.I/n) :=
  (zeta_exists n).choose_spec

lemma primitive_zeta {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (zeta n) n := by
  refine IsPrimitiveRoot.of_map_of_injective ?_ arch.injective
  rw [arch_zeta]
  exact Complex.isPrimitiveRoot_exp n hn

lemma zeta_pow {m : ℕ} (hm : m ≠ 0) (n : ℕ) : zeta (m*n) ^ m = zeta n := by
  apply arch.injective
  rw [map_pow, arch_zeta, arch_zeta, ← Complex.exp_nat_mul, Nat.cast_mul]
  congr 1
  field_simp

end zeta

def cycl : GQ →* ℤ_[p]ˣ := (cyclotomicCharacter QB p).comp (MulSemiringAction.toRingAut GQ QB)

lemma continuous_cycl : Continuous (cycl p) := cyclotomicCharacter.continuous ..

lemma cycl_pow (g : GQ) {n : ℕ} {x : QB} (hx : x ^ (p : ℕ) ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cycl p g : ℤ_[p])).val :=
  by
    have (i : ℕ) : HasEnoughRootsOfUnity QB ((p : ℕ)^i) :=
      ⟨⟨_, primitive_zeta (pow_ne_zero i p.2.ne_zero)⟩, inferInstance⟩
    exact cyclotomicCharacter.spec p g x hx

def cycl₁ : GQ →* (ZMod p)ˣ :=
  (Units.map PadicInt.toZMod.toMonoidHom).comp (cycl p)

lemma cycl₁_val (g : GQ) : (cycl₁ p g : ZMod p) = PadicInt.toZMod (cycl p g : ℤ_[p]) := by rfl

lemma continuous_gal {K L A : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [TopologicalSpace A] {f : A → Gal(L/K)}
    (h : ∀ (a : A) (x : L), ∀ᶠ b in 𝓝 a, f b x = f a x) : Continuous f := by
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  let i (g : Gal(L/K)) : L → L := g
  have hi : IsEmbedding i :=
    ((continuous_pi fun x => (locally_eval K x).continuous).isClosedEmbedding
      DFunLike.coe_injective).isEmbedding
  exact hi.continuous_iff.mpr (continuous_pi fun x => ((IsLocallyConstant.iff_eventually_eq _).mpr
    (fun a => h a x)).continuous)

lemma continuous_loc : Continuous (loc p) := by
  apply continuous_gal
  intro g x
  filter_upwards [eventually_eval _ g (via p x)] with h hh
  exact (via p).injective (by rwa [via_loc, via_loc])

section reduction
variable {p : ℕ} [hp : Fact p.Prime]

lemma local_padic_image {R : Type*} [Ring R] (f : ℤ_[p] →+* R)
    (n : ℕ) (h : (p : R)^n = 0) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have : 0 < p := hp.out.pos
  filter_upwards [Metric.ball_mem_nhds x (show 0 < (p : ℝ)^(-(n : ℤ)) by positivity)] with y hy
  rw [← sub_eq_zero, ← map_sub]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).mp hy.le)
  rw [hz, map_mul, map_pow, map_natCast, h, zero_mul]

lemma continuous_toZMod : Continuous (PadicInt.toZMod (p := p)) :=
  (local_padic_image _ 1 (by simp)).continuous

lemma continuous_toZModPow (n : ℕ) : Continuous (PadicInt.toZModPow (p := p) n) :=
  (local_padic_image _ n (by rw [← Nat.cast_pow]; simp)).continuous

end reduction

lemma continuous_cycl₁ : Continuous (cycl₁ p) :=
  (Units.continuous_map (f := PadicInt.toZMod.toMonoidHom) continuous_toZMod).comp (continuous_cycl p)

def cyclHat : GQ →* (∀ p : Nat.Primes, ℤ_[p]ˣ) where
  toFun g p := cycl p g
  map_one' := funext fun p => map_one (cycl p)
  map_mul' g h := funext fun p => map_mul (cycl p) g h

lemma cyclHat_apply (g : GQ) : cyclHat g p = cycl p g := by rfl

lemma continuous_cyclHat : Continuous cyclHat := continuous_pi continuous_cycl

section ram
variable (D : ℝ → Prop) (r : ℝ → ℝ) (hr : ∀ t, D t → 0 < r t)
include hr

private def shade : Subgroup (GLoc p) where
  carrier := {g | ∀ x : QL p, D ‖x‖ → ‖g x - x‖ < r ‖x‖}
  one_mem' x h := by simpa using hr _ h
  mul_mem' := by
    intro g h hg hh x hx
    have hw := hg (h x) (by rwa [norm_gloc])
    rw [norm_gloc] at hw
    rw [AlgEquiv.mul_apply, ← sub_add_sub_cancel (g _) (h x) x]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hw (hh x hx))
  inv_mem' := by
    intro g hg x hx
    have hw := hg (g⁻¹ x) (by rwa [norm_gloc])
    rw [norm_sub_rev]
    simpa [norm_gloc] using hw

private lemma shade_normal : (shade p D r hr).Normal := by
  constructor
  intro g hg h x hx
  have hw := hg (h⁻¹ x) (by rwa [norm_gloc])
  rw [norm_gloc, ← norm_gloc h (_ - _)] at hw
  simpa using hw

private lemma shade_closed : IsClosed (shade p D r hr : Set (GLoc p)) := by
  change IsClosed {g : GLoc p | ∀ x, D ‖x‖ → ‖g x - x‖ < r ‖x‖}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x => ⟨locally_eval _ x {y | D ‖x‖ → ‖y - x‖ < r ‖x‖}ᶜ⟩

end ram

def inertia : Subgroup (GLoc p) := shade p (· ≤ 1) (fun _ => 1) (fun _ _ => one_pos)

lemma mem_inertia_iff {g : GLoc p} : g ∈ inertia p ↔ ∀ x, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 := by
  exact Iff.rfl

def wild : Subgroup (GLoc p) := shade p (0 < ·) id (fun _ h => h)

lemma mem_wild_iff {g : GLoc p} : g ∈ wild p ↔ ∀ x, x ≠ 0 → ‖g x - x‖ < ‖x‖ := by
  simpa only [norm_pos_iff] using
    (show g ∈ wild p ↔ ∀ x, 0 < ‖x‖ → ‖g x - x‖ < ‖x‖ from Iff.rfl)

instance : (inertia p).Normal := shade_normal ..

lemma isClosed_inertia : IsClosed (inertia p : Set (GLoc p)) := shade_closed ..

instance : CompactSpace (inertia p) := isCompact_iff_compactSpace.mp (isClosed_inertia p).isCompact

instance : (wild p).Normal := shade_normal ..

lemma isClosed_wild : IsClosed (wild p : Set (GLoc p)) := shade_closed ..

instance : CompactSpace (wild p) := isCompact_iff_compactSpace.mp (isClosed_wild p).isCompact

lemma wild_le_inertia : wild p ≤ inertia p := by
  intro g hg
  refine (mem_inertia_iff p).mpr fun x hx => ?_
  obtain rfl | h := eq_or_ne x 0
  · simp
  exact ((mem_wild_iff p).mp hg x h).trans_le hx

/-- Action on residue is arithmetic Frobenius. -/
def Froben (g : GLoc p) : Prop :=
  ∀ x, ‖x‖ ≤ 1 → ‖g x - x ^ (p : ℕ)‖ < 1

/-- Choice properties, simultaneously for a Frobenius and a tame inertia generator. -/
structure PairSpec (f t : GLoc p) : Prop where
  froben : Froben p f
  mem : t ∈ inertia p
  period (x : QL p) : ∃ n : ℕ, ¬(p : ℕ) ∣ n ∧ (t ^ n) x = x
  root (n : ℕ) (hn : ¬(p : ℕ) ∣ n) (x : QL p) (hx : x ^ n = (p : ℕ)) :
    t x = via p (zeta n) * x
  comm : f * t = t ^ (p : ℕ) * f

private def pair : GLoc p × GLoc p :=
  Classical.epsilon fun z => PairSpec p z.1 z.2

def frob : GLoc p := (pair p).1

def tau : GLoc p := (pair p).2

lemma pair_spec_of_exists (h : ∃ f t, PairSpec p f t) : PairSpec p (frob p) (tau p) := by
  obtain ⟨f, t, ht⟩ := h
  exact Classical.epsilon_spec (show ∃ z : GLoc p × GLoc p, PairSpec p z.1 z.2 from ⟨(f,t), ht⟩)

/-- Exponent of tame action for inertia elements (zero outside inertia,
and at inadmissible levels). -/
def tame (n : ℕ) (g : GLoc p) : ZMod n := by
  classical
  exact if ¬(p : ℕ) ∣ n ∧ g ∈ inertia p then
    Classical.epsilon fun a : ZMod n =>
      ∀ x : QL p, x ^ n = (p : ℕ) → g x = via p (zeta n) ^ a.val * x
  else 0

/-- A Chebotarev interface: conjugates of Frobenii away from any finite set are dense. -/
class Chebot : Prop where
  often (g : GQ) (S : Set GQ) (h : S ∈ 𝓝 g) (n : ℕ) :
    ∃ p : Nat.Primes, n < (p : ℕ) ∧ ∃ τ : GQ, τ * loc p (frob p) * τ⁻¹ ∈ S
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.XL.Seed.DNorm ====
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-! Norms of divisors and indices of lattices. -/

variable {K : Type} [Field K] [NumberField K]

namespace D

open scoped nonZeroDivisors

def norm (I : D K) : ℚ := FractionalIdeal.absNorm I.fi.val

lemma norm_pos (I : D K) : 0 < I.norm :=
  lt_of_le_of_ne' (FractionalIdeal.absNorm_nonneg _)
    (fun h ↦ I.fi.ne_zero (FractionalIdeal.absNorm_eq_zero_iff.mp h))

lemma norm_ne (I : D K) : I.norm ≠ 0 := I.norm_pos.ne'

lemma norm_zero : (0 : D K).norm = 1 := by simp [D.norm, D.fi_zero]

lemma norm_add (I J : D K) : D.norm (I+J) = I.norm * J.norm := by
  simp [D.norm,fi_add]

lemma norm_neg (I : D K) : D.norm (-I) = I.norm⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← norm_add,neg_add_cancel,norm_zero])

lemma norm_sub (I J : D K) : D.norm (I-J) = I.norm / J.norm := by
  rw [sub_eq_add_neg,norm_add,norm_neg,div_eq_mul_inv]

lemma norm_atom (v : V K) : v.atom.norm = v.q := by
  rw [D.norm,fi_atom]
  exact FractionalIdeal.coeIdeal_absNorm ..

lemma norm_divisor (x : Kˣ) :
    (divisor (x : K)).norm = |Algebra.norm ℚ (x : K)| := by
  rw [D.norm,fi_divisor]
  exact FractionalIdeal.absNorm_span_singleton ..

lemma rel_base {I : D K} (hI : 0 ≤ I) :
    (I.lat.relIndex (lat 0) : ℚ) = I.norm := by
  let f := (algebraMap (𝓞 K) K).toAddMonoidHom
  obtain ⟨P,h⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp
    (show I.fi.val ≤ 1 from fi_int hI)
  have hc : I.lat.comap f = P.toAddSubgroup := by
    ext y
    change (y : K) ∈ I.fi.val ↔ y ∈ P
    rw [← h,FractionalIdeal.mem_coeIdeal]
    refine ⟨?_, fun h ↦ ⟨y,h,rfl⟩⟩
    rintro ⟨z,hz,e⟩
    rwa [← Subtype.ext e]
  have hm : (0 : D K).lat = AddSubgroup.map f ⊤ := by
    ext x; simp only [lat_zero, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and]; rfl
  rw [hm, ← AddSubgroup.relIndex_comap,hc,AddSubgroup.relIndex_top_right,
    D.norm,← h,FractionalIdeal.coeIdeal_absNorm]
  rw [Ideal.absNorm_apply, Submodule.cardQuot]

lemma scale (I : D K) (x : Kˣ) :
    I.lat.map (AddMonoidHom.mulLeft (x : K)) = lat (divisor (x : K) + I) := by
  ext y
  refine ⟨?_,fun h ↦ ?_⟩
  · rintro ⟨z,hz,rfl⟩
    exact mul_lat ((lat_iff x.ne_zero).mpr le_rfl) hz
  have := mul_lat ((lat_iff (inv_ne_zero x.ne_zero)).mpr le_rfl) h
  rw [divisor_inv, neg_add_cancel_left] at this
  exact ⟨_,this,mul_inv_cancel_left₀ x.ne_zero y⟩

lemma rel_add (J : D K) {I : D K} (h : 0 ≤ I) :
    ((lat (J+I)).relIndex J.lat : ℚ) = I.norm := by
  obtain ⟨x,hx,-⟩ := hit (-J) ∅
  rw [← AddSubgroup.relIndex_map_map_of_injective (f := AddMonoidHom.mulLeft (x : K))
    _ _ (mul_right_injective₀ x.ne_zero), scale, scale, ← add_assoc]
  set S := divisor (x : K) + J
  have hs : 0 ≤ S := neg_le_iff_add_nonneg.mp hx
  apply mul_right_cancel₀ S.norm_ne
  conv => rhs; rw [mul_comm, ← norm_add]
  rw [← rel_base hs,← Nat.cast_mul,
    AddSubgroup.relIndex_mul_relIndex _ _ _ (lat_le.mpr (le_add_of_nonneg_right h))
      (lat_le.mpr hs), rel_base (add_nonneg hs h)]

/-- Norm of effective divisors as natural number. -/
def size (I : D K) := I.lat.relIndex (lat 0)

lemma cast_size {I : D K} (h : 0 ≤ I) : (I.size : ℚ) = I.norm := rel_base h

lemma size_pos {I : D K} (h : 0 ≤ I) : 0 < I.size :=
  Nat.cast_pos (α := ℚ) |>.mp (by rw [cast_size h]; exact I.norm_pos)

lemma size_zero : (0 : D K).size = 1 :=
  Nat.cast_injective (R := ℚ) (by rw [cast_size le_rfl,norm_zero,Nat.cast_one])

lemma size_add {I J : D K} (hi : 0 ≤ I) (hj : 0 ≤ J) :
    size (I+J) = I.size * J.size :=
  Nat.cast_injective (R := ℚ) (by
    rw [cast_size (add_nonneg hi hj),norm_add,Nat.cast_mul,cast_size hi,cast_size hj])

lemma size_atom (v : V K) : v.atom.size = v.q :=
  Nat.cast_injective (R := ℚ) (by rw [cast_size v.atom_nn,norm_atom])

section
variable (J : D K) {F : D K}

def cellEq (h : 0 ≤ F) :
    Fin F.size ≃ (J.lat ⧸ (lat (J+F)).addSubgroupOf J.lat) := by
  have hc : Nat.card (J.lat ⧸ (lat (J+F)).addSubgroupOf J.lat) = F.size :=
    Nat.cast_injective (R := ℚ) ((rel_add J h).trans (cast_size h).symm)
  have := Nat.finite_of_card_ne_zero (hc.trans_ne (size_pos h).ne')
  exact (Finite.equivFinOfCardEq hc).symm

def rep (h : 0 ≤ F) (i : Fin F.size) : K := (J.cellEq h i).out.val

lemma rep_mem (h : 0 ≤ F) (i : Fin F.size) : J.rep h i ∈ J.lat :=
  (J.cellEq h i).out.prop

lemma rep_cover (h : 0 ≤ F) {x : K} (hx : x ∈ J.lat) :
    ∃ i, x - J.rep h i ∈ lat (J+F) := by
  let y : J.lat := ⟨x,hx⟩
  obtain ⟨i,e⟩ := (J.cellEq h).surjective (y : J.lat ⧸ _)
  have H := QuotientAddGroup.eq_iff_sub_mem.mp
    (e.symm.trans (Quotient.out_eq _).symm)
  exact ⟨i,H⟩

lemma rep_sep (h : 0 ≤ F) {i j : Fin F.size}
    (he : J.rep h i - J.rep h j ∈ lat (J+F)) : i = j := by
  apply (J.cellEq h).injective
  refine (Quotient.out_eq _).symm.trans (Eq.trans ?_ (Quotient.out_eq _))
  exact QuotientAddGroup.eq_iff_sub_mem.mpr he

lemma sum_rep {A α : Type*} [AddCommMonoid A] [Fintype α] (h : 0 ≤ F) (f : K → A)
    (periodic : ∀ x ∈ J.lat, ∀ y ∈ J.lat, x-y ∈ lat (J+F) → f x = f y)
    (r : α → K) (ca : Fintype.card α = F.size)
    (mem : ∀ i, r i ∈ J.lat) (sep : ∀ i j, r i - r j ∈ lat (J+F) → i = j) :
    ∑ i, f (J.rep h i) = ∑ j, f (r j) := by
  choose g hg using fun i ↦ J.rep_cover h (mem i)
  have inj : Function.Injective g := by
    intro i j e
    have := sub_mem (hg i) (hg j)
    rw [e, sub_sub_sub_cancel_right] at this
    exact sep i j this
  exact (Fintype.sum_equiv (Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by simpa⟩)) _ _
    (fun i ↦ periodic _ (mem i) _ (J.rep_mem ..) (hg i))).symm

def repEquiv (h : 0 ≤ F) :
    Fin F.size × lat (J+F) ≃ J.lat :=
  Equiv.ofBijective
    (fun p ↦ ⟨J.rep h p.1 + p.2.val, add_mem (J.rep_mem h _)
      (lat_le.mpr (le_add_of_nonneg_right h) p.2.prop)⟩)
    (by
      constructor
      · rintro ⟨i,x⟩ ⟨j,y⟩ e
        have e : J.rep h i + x.val = J.rep h j + y.val := congrArg Subtype.val e
        have : i = j := J.rep_sep h (by
          rw [show J.rep h i - J.rep h j = y.val-x.val by
            rw [sub_eq_sub_iff_add_eq_add,e,add_comm]]
          exact sub_mem y.prop x.prop)
        subst j
        have := Subtype.ext (add_left_cancel e)
        rw [this]
      · intro x
        obtain ⟨i,hi⟩ := J.rep_cover h x.prop
        exact ⟨(i,⟨_,hi⟩), Subtype.ext (add_sub_cancel ..)⟩)

lemma repEquiv_val (h : 0 ≤ F) (i : Fin F.size) (x : lat (J+F)) :
    (J.repEquiv h (i,x)).val = J.rep h i + x.val := rfl

end
end D
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaFiniteness.Green.Number ====
section
/-!
# Ambient number fields
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open IntermediateField

variable {K L : Amb}

instance : NumberField (⊥ : Amb) := NumberField.of_module_finite ℚ _

instance [NumberField K] [NumberField L] : NumberField ↥(K ⊔ L) :=
  NumberField.of_module_finite ℚ _

instance [NumberField K] (f : ℂ →ₐ[ℚ] ℂ) : NumberField (K.map f) :=
  NumberField.of_module_finite ℚ _

instance {ι : Type*} [Finite ι] (K : ι → Amb) [∀ i, NumberField (K i)] :
    NumberField ↥(⨆ i, K i) :=
  NumberField.of_module_finite ℚ _

lemma numberField_mono [NumberField L] (h : K ≤ L) : NumberField K :=
  have : FiniteDimensional ℚ K :=
    FiniteDimensional.of_injective (inclusion h).toLinearMap (inclusion h).injective
  NumberField.of_module_finite ℚ _

lemma numberField_adjoin {s : Set ℂ} (hs : s.Finite) (h : ∀ x ∈ s, x ∈ alg) :
    NumberField (adjoin ℚ s) :=
  letI : Finite s := hs
  have : FiniteDimensional ℚ (adjoin ℚ s) :=
    finiteDimensional_adjoin (fun x hx => (mem_algebraicClosure_iff.mp (h x hx)).isIntegral)
  NumberField.of_module_finite ℚ _

lemma exists_numberField {x} (hx : x ∈ alg) : ∃ K : Amb, NumberField K ∧ x ∈ K :=
  ⟨_,numberField_adjoin (Set.finite_singleton x) (by simpa),mem_adjoin_simple_self _ _⟩

lemma le_alg (K : Amb) [NumberField K] : K ≤ alg :=
  le_algebraicClosure _ _ K

lemma mem_alg_of_finite_orbit {x} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : AutC, Fixes g alg → g x ∈ s) : x ∈ alg := by
  have := isAlgebraic_of_finite_orbit hs h
  apply mem_algebraicClosure_iff.mpr
  by_contra h'
  exact Transcendental.algebraicClosure h' this

end OAI.NumberTheory.ShaFiniteness
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaFiniteness.Pad.Transport ====
section
section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits Polynomial IntermediateField UniformSpace
variable {p : Nat.Primes}
private lemma exists_coe_aux (q : ℕ) [Fact q.Prime] {x : PadicComplex q} (hx : IsAlgebraic ℚ_[q] x) :
    ∃ z : PadicAlgCl q, algebraMap _ _ z = x := by
  have h : x ∈ algebraicClosure (PadicAlgCl q) (PadicComplex q) :=
    mem_algebraicClosure_iff.mpr (hx.tower_top _)
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure _ _)] at h
  exact h
lemma exists_coe_padicAlgCl {x : Cp p} (hx : IsAlgebraic ℚ_[p.val] x) :
    ∃ z : PadicAlgCl p.val, algebraMap _ _ z = x := exists_coe_aux p.val hx
private lemma conj_algCl (q : ℕ) [Fact q.Prime] (a b : PadicAlgCl q)
    (h : IsConjRoot ℚ_[q] (algebraMap (PadicAlgCl q) (PadicComplex q) a) (algebraMap _ _ b)) :
    ∃ σ : Gal(PadicAlgCl q/ℚ_[q]), σ a = b :=
  ((isConjRoot_algHom_iff (IsScalarTower.toAlgHom ℚ_[q] (PadicAlgCl q) (PadicComplex q))).mp h.symm).exists_algEquiv
private lemma iso_map_algCl (q : ℕ) [Fact q.Prime] (σ : Gal(PadicAlgCl q/ℚ_[q])) (a : PadicAlgCl q) :
    ∃ f : PadicComplex q ≃+* PadicComplex q, Isometry f ∧
      f (algebraMap (PadicAlgCl q) (PadicComplex q) a) = algebraMap _ _ (σ a) := by
  have iso (τ : Gal(PadicAlgCl q/ℚ_[q])) : Isometry τ :=
    AddMonoidHomClass.isometry_of_norm _ fun z => (spectralNorm_eq_of_equiv τ z).symm
  exact ⟨Completion.mapRingEquiv σ.toRingEquiv (iso σ).continuous (iso σ.symm).continuous,
    (iso σ).completion_map, Completion.map_coe (iso σ).uniformContinuous a⟩
private lemma cp_isometry_aux (q : ℕ) [Fact q.Prime] {x y : PadicComplex q}
    (hx : IsAlgebraic ℚ_[q] x) (h : IsConjRoot ℚ_[q] x y) :
    ∃ f : PadicComplex q ≃+* PadicComplex q, Isometry f ∧ f x = y := by
  have hy : IsAlgebraic ℚ_[q] y := (h.isIntegral_iff.mp hx.isIntegral).isAlgebraic
  obtain ⟨a, ha⟩ := exists_coe_aux q hx
  obtain ⟨b, hb⟩ := exists_coe_aux q hy
  obtain ⟨σ, hσ⟩ := conj_algCl q a b (by rwa [ha, hb])
  obtain ⟨f, hf1, hf2⟩ := iso_map_algCl q σ a
  exact ⟨f, hf1, by rw [← ha, ← hb, ← hσ]; exact hf2⟩
lemma cp_isometry {x y : Cp p} (hx : IsAlgebraic ℚ_[p.val] x) (h : IsConjRoot ℚ_[p.val] x y) :
    ∃ f : Cp p ≃+* Cp p, Isometry f ∧ f x = y := cp_isometry_aux p.val hx h
private lemma cp_transport_aux (q : ℕ) [Fact q.Prime] {K : Type} [Field K] [NumberField K]
    (v w : K →+* PadicComplex q) (h : ∀ x, ‖v x‖ = ‖w x‖) :
    ∃ f : PadicComplex q ≃+* PadicComplex q, Isometry f ∧ ∀ x, f (v x) = w x := by
  let G := (v.prod w).range
  let S := G.topologicalClosure
  have norm_eq {z} (hz : z ∈ S) : ‖z.1‖ = ‖z.2‖ :=
    closure_minimal (by rintro _ ⟨x, rfl⟩; exact h x)
      (isClosed_eq continuous_fst.norm continuous_snd.norm) hz
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let x := v pb.gen
  let y := w pb.gen
  have hm (P : ℚ_[q][X]) : (aeval x P, aeval y P) ∈ S := by
    induction P using Polynomial.induction_on with
    | add P Q u t => rw [map_add, map_add]; exact without_expected_type S.add_mem u t
    | monomial n a ha =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval y), aeval_X, aeval_X]
      exact without_expected_type S.mul_mem ha (show (x, y) ∈ S from G.le_topologicalClosure ⟨pb.gen, rfl⟩)
    | C a =>
      rw [aeval_C, aeval_C]
      refine (Padic.denseRange_ratCast _).induction_on a
        (isClosed_closure.preimage ((continuous_algebraMap _ _).prodMk (continuous_algebraMap _ _))) ?_
      intro r; rw [map_ratCast]
      exact G.le_topologicalClosure ⟨r, Prod.ext (map_ratCast v r) (map_ratCast w r)⟩
  have hx : IsAlgebraic ℚ_[q] x :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) pb.gen).map v.toRatAlgHom).isAlgebraic.tower_top _
  have hxy : IsConjRoot ℚ_[q] x y := by
    rw [isConjRoot_iff_aeval_eq_zero hx.isIntegral, ← norm_eq_zero]
    exact (norm_eq (hm (minpoly _ x))).symm.trans (by simp)
  obtain ⟨f, hf, e⟩ := cp_isometry_aux q hx hxy
  exact ⟨f, hf, DFunLike.congr_fun (show (f.toRingHom.comp v).toRatAlgHom = w.toRatAlgHom from pb.algHom_ext e)⟩
lemma cp_transport {K : Type} [Field K] [NumberField K] (v w : FinEmb K p) (h : ∀ x, ‖v x‖ = ‖w x‖) :
    ∃ f : Cp p ≃+* Cp p, Isometry f ∧ ∀ x, f (v x) = w x := cp_transport_aux p.val v w h
lemma Pad.absTransport (K : Amb) [NumberField K] (e e' : Pad p)
    (h : ∀ x ∈ K, ‖e x‖ = ‖e' x‖) :
    ∃ g : AutC, Fixes g K ∧ ∀ z, ‖e' (g z)‖ = ‖e z‖ := by
  obtain ⟨f, hf, h⟩ := cp_transport (padRes K e) (padRes K e') (fun x => h _ x.property)
  refine ⟨(e.trans f).trans e'.symm, fun x hx => ?_, fun z => ?_⟩
  · exact e'.injective ((e'.apply_symm_apply _).trans (h ⟨x, hx⟩))
  · change ‖e' (e'.symm (f (e z)))‖ = _
    rw [e'.apply_symm_apply, hf.norm_map_of_map_zero (map_zero _)]
lemma apply_padMap (e : Pad p) (x : ℚ_[p.val]) : e (padMap e x) = algebraMap _ _ x := e.apply_symm_apply _
lemma padMap_mem (e : Pad p) (x : ℚ_[p.val]) : padMap e x ∈ padQ e := ⟨x, rfl⟩
lemma fixes_padQ {e : Pad p} {g : AutC} : Fixes g (padQ e) ↔ ∀ x, g (padMap e x) = padMap e x :=
  ⟨fun h x => h _ (padMap_mem _ _), by rintro h _ ⟨x, rfl⟩; exact h x⟩
private lemma padMap_eq_aux (q : ℕ) [Fact q.Prime] {e e' : ℂ ≃+* PadicComplex q}
    (h : ∀ z, ‖e z‖ = ‖e' z‖) :
    (e.symm.trans (RingEquiv.refl _)).toRingHom.comp (algebraMap ℚ_[q] (PadicComplex q)) =
    (e'.symm.trans (RingEquiv.refl _)).toRingHom.comp (algebraMap ℚ_[q] (PadicComplex q)) := by
  have hc : Continuous (e.symm.trans e') :=
    (AddMonoidHomClass.isometry_of_norm (e.symm.trans e') fun x =>
      (h (e.symm x)).symm.trans (congrArg norm (e.apply_symm_apply x))).continuous
  ext x; apply e'.injective
  change e' (e.symm (algebraMap _ _ x)) = e' (e'.symm (algebraMap _ _ x))
  rw [e'.apply_symm_apply]
  change (e.symm.trans e') (algebraMap _ _ x) = _
  exact (Padic.denseRange_ratCast _).induction_on x
    (isClosed_eq (hc.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _))
    (fun r => by rw [map_ratCast, map_ratCast])
lemma padMap_eq {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) : padMap e = padMap e' :=
  AlgHom.coe_ringHom_injective (padMap_eq_aux p.val h)
lemma padQ_eq {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) : padQ e = padQ e' := by
  unfold padQ; rw [padMap_eq h]
lemma Pad.fixes_of_norm_eq {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) :
    Fixes (e.trans e'.symm) (padQ e) := by
  rw [fixes_padQ]; intro x; change e'.symm (e _) = _; rw [apply_padMap, padMap_eq h]; rfl
def padAlg (e : Pad p) : Amb :=
  ((algebraicClosure ℚ_[p.val] (Cp p)).restrictScalars ℚ).comap e.toRingHom.toRatAlgHom
lemma mem_padAlg {e : Pad p} {x : ℂ} : x ∈ padAlg e ↔ IsAlgebraic ℚ_[p.val] (e x) := mem_algebraicClosure_iff
lemma padQ_le (e : Pad p) : padQ e ≤ padAlg e := by
  rintro _ ⟨x, rfl⟩; change padMap e x ∈ _
  rw [mem_padAlg, apply_padMap, ← mem_algebraicClosure_iff]; exact IntermediateField.algebraMap_mem _ _
lemma alg_le_padAlg (e : Pad p) : alg ≤ padAlg e := by
  intro x hx
  obtain ⟨P, hPm, hPr⟩ := (mem_algebraicClosure_iff.mp hx).isIntegral
  have hi : IsIntegral ℚ_[p.val] (e x) := by
    refine ⟨P.map (algebraMap ℚ ℚ_[p.val]), hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap ℚ_[p.val] (PadicComplex p.val)).comp (algebraMap ℚ ℚ_[p.val]) =
        e.toRingHom.comp (algebraMap ℚ ℂ) := RingHom.ext fun r => by simp [map_ratCast]
    rw [hc]
    change Polynomial.eval₂ (e.toRingHom.comp (algebraMap ℚ ℂ)) (e.toRingHom x) P = 0
    rw [← Polynomial.hom_eval₂ P (algebraMap ℚ ℂ) e.toRingHom x, hPr, map_zero]
  exact mem_padAlg.mpr hi.isAlgebraic
lemma Fixes.cp_conj {e : Pad p} {g : AutC} (hg : Fixes g (padQ e)) (x : ℂ) :
    IsConjRoot ℚ_[p.val] (e x) (e (g x)) := by
  let σ : Gal(Cp p/ℚ_[p.val]) :=
    { e.symm.trans (g.trans e) with
      commutes' := fun y => show e (g (padMap e y)) = _ by rw [fixes_padQ.mp hg, apply_padMap] }
  have : σ (e x) = e (g x) := congrArg (fun z => e (g z)) (e.symm_apply_apply _)
  exact this ▸ isConjRoot_of_algEquiv _ σ
lemma Fixes.map_mem_padAlg {e : Pad p} {g : AutC} (hg : Fixes g (padQ e)) {x} (hx : x ∈ padAlg e) : g x ∈ padAlg e :=
  mem_padAlg.mpr ((hg.cp_conj x).isIntegral_iff.mp (mem_padAlg.mp hx).isIntegral).isAlgebraic
lemma Fixes.pad_norm {e : Pad p} {g : AutC} (hg : Fixes g (padQ e)) {x} (hx : x ∈ padAlg e) : ‖e (g x)‖ = ‖e x‖ := by
  obtain ⟨f, hf, h⟩ := cp_isometry (mem_padAlg.mp hx) (hg.cp_conj x)
  rw [← h]; exact hf.norm_map_of_map_zero (map_zero f) _
end OAI.NumberTheory.ShaFiniteness
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.Place.Product ====
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Filter Real

lemma prod_embeddings (F : Type*) [Field F] [CharZero F] [IsAlgClosed F] (x : K) :
    ∏ v : K →+* F, v x = (Algebra.norm ℚ x : F) := by
  rw [← eq_ratCast (algebraMap ℚ F), Algebra.norm_eq_prod_embeddings]
  exact (RingHom.equivRatAlgHom K F).prod_comp fun v => v x

lemma sum_log_norm_embeddings (F : Type*) [NormedField F] [CharZero F] [IsAlgClosed F] (x : K) :
    ∑ v : K →+* F, log ‖v x‖ = log ‖(Algebra.norm ℚ x : F)‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← prod_embeddings, norm_prod, log_prod]
  exact fun v _ => norm_ne_zero_iff.mpr ((map_ne_zero v).mpr hx)


private def adel (x : ℚ) : ℝ := log |(x:ℝ)| + ∑ᶠ p, log ‖(x:Cp p)‖

lemma cofinite_rat_log (x : ℚ) : ∀ᶠ p in cofinite, log ‖(x : Cp p)‖ = 0 := by
  filter_upwards [(cofinite_finPlace _).mp ((cofinite_place _).mp (cofinite_log x))]
    with p hp
  simpa [Place.fin_abs, Algebra.algebraMap_eq_smul_one] using hp (Rat.castHom _)

private lemma adel_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    adel (x*y) = adel x + adel y := by
  have h p : log ‖((x*y:ℚ):Cp p)‖ = log ‖(x:Cp p)‖ + log ‖(y:Cp p)‖ := by
    rw [Rat.cast_mul, norm_mul, log_mul] <;> simp [hx,hy]
  simp only [adel, h, finsum_add_distrib (cofinite_rat_log x) (cofinite_rat_log y)]
  rw [Rat.cast_mul, abs_mul, log_mul] <;> try simp [hx,hy]
  ring

private lemma adel_nat (n : ℕ) : adel n = 0 := by
  induction n using Nat.recOnMul with
  | zero | one => simp [adel]
  | prime q hq =>
    simp only [adel, Rat.cast_natCast]
    rw [finsum_eq_single _ ⟨q,hq⟩]
    · rw [cp_norm_p (p:=⟨q,hq⟩)]
      simp
    · intro p hp
      rw [cp_norm_nat_unit.mpr, log_one]
      exact fun h => hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop hq).mp h))
  | mul a b ha hb =>
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp_all [adel_mul]

private lemma adel_int (n : ℤ) : adel n = 0 := by
  cases n with
  | ofNat k => simpa using adel_nat k
  | negSucc k =>
    have h (x : ℚ) : adel (-x) = adel x := by simp [adel]
    change adel (↑(- (k+1 : ℕ) : ℤ)) = 0
    rw [Int.cast_neg, h, Int.cast_natCast, adel_nat]

lemma rat_product_formula (x : ℚ) : log |(x:ℝ)| + ∑ᶠ p, log ‖(x:Cp p)‖ = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := adel_mul (by exact_mod_cast x.den_ne_zero) hx (x := x.den)
  rw [x.den_mul_eq_num, adel_nat, adel_int, zero_add] at h
  exact h.symm

lemma psum_split {f : Place K → ℝ} (hf : ∀ᶠ v in cofinite, f v = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ᶠ p, ∑ v, f (.fin ⟨p,v⟩)) / finrank ℚ K := by
  rw [cofinite_place, cofinite_finPlace, eventually_cofinite] at hf
  have h p (hp : p ∉ hf.toFinset) : ∀ v, f (.fin ⟨p,v⟩) = 0 := by simpa using hp
  rw [psum_finite hf.toFinset h, finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
  intro p hp
  exact by_contradiction fun hn => hp (Finset.sum_eq_zero fun v _ => h p hn v)

lemma psum_log (x : K) : psum (fun v => log (Place.abs v x)) = 0 := by
  rw [psum_split (cofinite_log x)]
  -- Retain the two absolute-value rewrites so the kernel need not reduce p-adic norms.
  simp -implicitDefEqProofs only [Place.arch_abs, Place.fin_abs, sum_log_norm_embeddings]
  rw [Complex.norm_ratCast, rat_product_formula, zero_div]

lemma finsum_log (x : K) : ∑ᶠ v : Place K, log (Place.abs v x) = 0 := by
  simpa [psum, Conjectures.Bsd.ShaAvCoarseV1.psum, Module.finrank_pos.ne'] using psum_log x

end OAI.NumberTheory.RankCircuits
end
end
end


end Conjectures.Bsd.ShaAvApproxP257S1Pads
