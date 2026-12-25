import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvJetsComplete.M01JetCore
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.NumberTheory.NumberField.ProductFormula

/-!
Places, p-adic norms, integrality, and product formula helpers.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/RankCircuits/Place/Basic.lean
  OAI/NumberTheory/RankCircuits/Place/Product.lean
-/

noncomputable section
namespace Conjectures.Bsd.ShaAvJetsComplete
open Conjectures.Bsd.ShaAvCoarseV1
open NumberField Module Filter Real Polynomial
open scoped BigOperators


/-! ## Places, p-adic norms, and integrality (Place.Basic & Place.Product) -/

namespace Pl

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

private lemma norm_rat_aux (q : ℕ) [Fact q.Prime] (x : ℚ) :
    ‖(x : PadicComplex q)‖ = ‖(x : Padic q)‖ := by
  have h := norm_algebraMap (PadicComplex q) (x : Padic q)
  rw [map_ratCast, norm_one, mul_one] at h
  exact h

private lemma norm_nat_aux (q : ℕ) [Fact q.Prime] (x : ℕ) :
    ‖(x : PadicComplex q)‖ = ‖(x : Padic q)‖ := by
  have h := norm_rat_aux q x
  rwa [Rat.cast_natCast, Rat.cast_natCast] at h

private lemma norm_int_aux (q : ℕ) [Fact q.Prime] (x : ℤ) :
    ‖(x : PadicComplex q)‖ = ‖(x : Padic q)‖ := by
  have h := norm_rat_aux q x
  rwa [Rat.cast_intCast, Rat.cast_intCast] at h

lemma cp_norm_rat (p : Nat.Primes) (x : ℚ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  norm_rat_aux p.val x

lemma cp_norm_nat (p : Nat.Primes) (x : ℕ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  norm_nat_aux p.val x

lemma cp_norm_int (p : Nat.Primes) (x : ℤ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  norm_int_aux p.val x

lemma cp_norm_p (p : Nat.Primes) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(p.val : Cp p)‖ = (p.val : ℝ)⁻¹ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (norm_nat_aux p.val p.val).trans Padic.norm_p

lemma cp_norm_nat_lt {x : ℕ} :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(x : Cp p)‖ < 1 ↔ p.val ∣ x := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  rw [norm_nat_aux p.val x, lt_iff_le_and_ne]
  have h : ‖(x : Padic p.val)‖ ≤ 1 := by
    rw [← Int.cast_natCast]; exact Padic.norm_int_le_one (p := p.val) x
  simp [Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd, h]

lemma cp_norm_nat_unit {x : ℕ} :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(x : Cp p)‖ = 1 ↔ ¬ p.val ∣ x := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  rw [norm_nat_aux p.val x, Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd]

lemma cp_norm_int_unit {x : ℤ} :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(x : Cp p)‖ = 1 ↔ ¬ (p.val : ℤ) ∣ x := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  rw [norm_int_aux p.val x, Padic.norm_intCast_eq_one_iff,
    isCoprime_comm, (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd]

def cpInt (p : Nat.Primes) : ValuationSubring (Cp p) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  { carrier := {x | ‖x‖ ≤ 1}, zero_mem' := by simp only [Set.mem_ofPred_eq, norm_zero, zero_le_one], one_mem' := by simp only [Set.mem_ofPred_eq, norm_one, le_refl], add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    mul_mem' := fun {x y} hx hy => by
      change ‖x * y‖ ≤ 1; rw [norm_mul]
      exact mul_le_one₀ hx (norm_nonneg y) hy
    neg_mem' := fun {x} hx => by change ‖-x‖ ≤ 1; simpa using hx
    mem_or_inv_mem' := fun x => by
      change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1; rw [norm_inv]
      exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀ }

omit [NumberField K] in
lemma finEmb_norm_le_one (v : FinEmb K p) (x : 𝓞 K) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖v x‖ ≤ 1 := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have h : IsIntegral (cpInt p) (v x) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) v (Subsingleton.elim _ _) x.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2

lemma rat_integer {x : ℚ} (hx : ∀ p : Nat.Primes, letI : Fact p.val.Prime := ⟨p.property⟩; ‖(x : Cp p)‖ ≤ 1) :
    ∃ z : ℤ, (z : ℚ) = x := by
  suffices x.den = 1 from ⟨_, by simpa [this] using (Rat.den_mul_eq_num x).symm⟩
  by_contra ne
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd ne
  let p : Nat.Primes := ⟨q, hq⟩
  letI : Fact p.val.Prime := ⟨p.property⟩
  have hn : ¬ q ∣ x.num.natAbs := hq.coprime_iff_not_dvd.mp
    (x.reduced.symm.of_dvd_left hd)
  have eq := congrArg (fun z : ℚ => ‖(z : Cp p)‖) (Rat.den_mul_eq_num x)
  push_cast at eq
  have h1 : ‖(x.num : Cp p)‖ = 1 := cp_norm_int_unit.mpr (by rw [← Int.dvd_natAbs]; exact_mod_cast hn)
  rw [norm_mul, h1] at eq
  have hlt : ‖(x.den : Cp p)‖ < 1 := cp_norm_nat_lt.mpr hd
  exact ne_of_lt (by nlinarith [hx p, norm_nonneg (x.den : Cp p)]) eq

lemma integral_of_fin {x : K}
    (hx : ∀ (p : Nat.Primes) (v : FinEmb K p), letI : Fact p.val.Prime := ⟨p.property⟩; ‖v x‖ ≤ 1) :
    IsIntegral ℤ x := by
  classical
  have hm := minpoly.monic (IsIntegral.of_finite ℚ x)
  suffices minpoly ℚ x ∈ lifts (algebraMap ℤ ℚ) by
    obtain ⟨P, hP⟩ := (mem_lifts _).mp this
    refine ⟨P, monic_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) (hP.symm ▸ hm), ?_⟩
    show aeval x P = 0
    rw [← aeval_map_algebraMap ℚ, hP, minpoly.aeval]
  rw [lifts_iff_coeff_lifts]
  intro n
  apply rat_integer
  intro p
  letI : Fact p.val.Prime := ⟨p.property⟩
  let R := cpInt p
  suffices h : (minpoly ℚ x).map (algebraMap ℚ (Cp p)) ∈ lifts (algebraMap R (Cp p)) by
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).mp h n
    rw [coeff_map, eq_ratCast] at hc
    rw [← hc]
    exact c.2
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hm.map _)]
  apply Multiset.prod_induction _ _ (fun _ _ => mul_mem) (one_mem _)
  intro b hb
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hb
  have hz' : z ∈ (minpoly ℚ x).rootSet (Cp p) := by simpa [rootSet_def] using hz
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at hz'
  obtain ⟨v, rfl⟩ := hz'
  exact ⟨X - C (⟨_, hx p v⟩ : R), by simp⟩

def finPlaces (K : Type*) [Field K] [NumberField K] (s : Finset Nat.Primes) :
    Finset (FinPlace K) := s.sigma fun _ => Finset.univ

@[simp] lemma mem_finPlaces (s : Finset Nat.Primes) (v : FinPlace K) :
    v ∈ finPlaces K s ↔ v.1 ∈ s := by simp [finPlaces]

lemma cofinite_finPlace (P : FinPlace K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ p in cofinite, ∀ v, P ⟨p, v⟩ := by
  rw [eventually_cofinite, eventually_cofinite]
  constructor
  · intro h
    apply (h.image Sigma.fst).subset
    intro p hp
    obtain ⟨v, hv⟩ := not_forall.mp hp
    exact ⟨⟨p, v⟩, hv, rfl⟩
  · intro h
    apply (finPlaces K h.toFinset).finite_toSet.subset
    rintro ⟨p, v⟩ hp
    simp
    exact ⟨v, hp⟩

lemma cofinite_place (P : Place K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ v in cofinite, P (.fin v) := by
  constructor
  · exact fun h => Function.Injective.tendsto_cofinite (f := Place.fin)
      (fun _ _ => Place.fin.inj) |>.eventually h
  rw [eventually_cofinite, eventually_cofinite]
  intro h
  apply ((Set.finite_range Place.arch).union (h.image Place.fin)).subset
  rintro (σ | v) hv
  · exact .inl ⟨σ, rfl⟩
  · exact .inr ⟨v, hv, rfl⟩

lemma integral_multiple (x : K) :
    ∃ n : ℤ, n ≠ 0 ∧ IsIntegral ℤ ((n : K) * x) := by
  have h := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsIntegral.of_finite ℚ x).isAlgebraic
  simpa [zsmul_eq_mul] using h.exists_integral_multiple

lemma cofinite_nat_unit {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ (p : Nat.Primes) in cofinite, letI : Fact p.val.Prime := ⟨p.property⟩; ‖(n : Cp p)‖ = 1 := by
  have h : ∀ᶠ p in cofinite, p ∉ n.primeFactors := by
    simp only [eventually_cofinite, not_not]; exact n.primeFactors.finite_toSet
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h] with p hp
  exact cp_norm_nat_unit.mpr fun h => hp (Nat.mem_primeFactors.mpr ⟨p.prop, h, hn⟩)

lemma cofinite_abs_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abs x ≤ 1 := by
  obtain ⟨n, hn, hi⟩ := integral_multiple x
  rw [cofinite_place, cofinite_finPlace]
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr hn)] with p hp v
  letI : Fact p.val.Prime := ⟨p.property⟩
  have hu : ‖(n : Cp p)‖ = 1 := by
    rw [cp_norm_int_unit, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact cp_norm_nat_unit.mp hp
  have h : ‖v (n * x)‖ ≤ 1 := finEmb_norm_le_one v ⟨_, hi⟩
  simpa [hu, norm_mul, Place.abs] using h

lemma cofinite_abs_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abs x = 1 := by
  filter_upwards [cofinite_abs_le_one x, cofinite_abs_le_one x⁻¹] with v h hi
  exact h.antisymm (by rwa [map_inv₀, inv_le_one₀ (v.abs.pos hx)] at hi)

lemma cofinite_log (x : K) :
    ∀ᶠ v : Place K in cofinite, log (v.abs x) = 0 := by
  by_cases h : x = 0
  · simp [h]
  filter_upwards [cofinite_abs_eq_one h] with v hv
  simp [hv]

lemma place_arch_abs (σ : Arch K) (x : K) : (Place.arch σ).abs x = ‖σ x‖ := rfl

lemma place_fin_abs (v : FinPlace K) (x : K) :
    letI : Fact v.1.val.Prime := ⟨v.1.property⟩
    (Place.fin v).abs x = ‖v.2 x‖ := rfl

lemma psum_add {f g : Place K → ℝ}
    (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0) :
    psum (fun v => f v + g v) = psum f + psum g := by
  rw [psum, finsum_add_distrib hf hg, add_div]; rfl

lemma psum_nonneg {f : Place K → ℝ} (hf : ∀ v, 0 ≤ f v) : 0 ≤ psum f :=
  div_nonneg (finsum_nonneg hf) (by positivity)

lemma psum_mono {f g : Place K → ℝ}
    (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0)
    (h : ∀ v, f v ≤ g v) : psum f ≤ psum g := by
  rw [psum, psum, ← sub_nonneg, ← sub_div, ← finsum_sub_distrib hg hf]
  exact psum_nonneg (f := fun v => g v - f v) fun v => sub_nonneg.mpr (h v)

lemma psum_finite_basic {f : Place K → ℝ} (s : Finset (FinPlace K))
    (hf : ∀ v, v ∉ s → f (.fin v) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ v ∈ s, f (.fin v)) / finrank ℚ K := by
  let a : Arch K ↪ Place K := ⟨_, fun _ _ => Place.arch.inj⟩
  let b : FinPlace K ↪ Place K := ⟨_, fun _ _ => Place.fin.inj⟩
  have hd : Disjoint (Finset.univ.map a) (s.map b) := by
    simp [Finset.disjoint_left, a, b]
  rw [psum, finsum_eq_sum_of_support_subset f (s := Finset.disjUnion _ _ hd),
    Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  · rfl
  · rintro (σ | v) h
    · exact Finset.mem_disjUnion.mpr (.inl (Finset.mem_map.mpr ⟨σ, Finset.mem_univ _, rfl⟩))
    · have hv : v ∈ s := by_contra fun h' => h (hf v h')
      exact Finset.mem_disjUnion.mpr (.inr (Finset.mem_map.mpr ⟨v, hv, rfl⟩))

lemma psum_finite {f : Place K → ℝ} (s : Finset Nat.Primes)
    (hf : ∀ p, p ∉ s → ∀ v, f (.fin ⟨p, v⟩) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ p ∈ s, ∑ v, f (.fin ⟨p, v⟩)) / finrank ℚ K := by
  rw [psum_finite_basic (finPlaces K s), Finset.sum_sigma']
  · rfl
  · intro v hv; exact hf _ (by simpa using hv) _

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

private def adel (x : ℚ) : ℝ :=
  log |(x : ℝ)| + ∑ᶠ p : Nat.Primes, letI : Fact p.val.Prime := ⟨p.property⟩; log ‖(x : Cp p)‖

private lemma cofinite_rat_log (x : ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, letI : Fact p.val.Prime := ⟨p.property⟩; log ‖(x : Cp p)‖ = 0 := by
  filter_upwards [(cofinite_finPlace (K := ℚ) _).mp ((cofinite_place _).mp (cofinite_log x))] with p hp
  letI : Fact p.val.Prime := ⟨p.property⟩
  simpa [Place.abs] using hp (Rat.castHom _)

private lemma adel_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    adel (x * y) = adel x + adel y := by
  have h (p : Nat.Primes) :
      (letI : Fact p.val.Prime := ⟨p.property⟩; log ‖((x * y : ℚ) : Cp p)‖) =
      (letI : Fact p.val.Prime := ⟨p.property⟩; log ‖(x : Cp p)‖) +
      (letI : Fact p.val.Prime := ⟨p.property⟩; log ‖(y : Cp p)‖) := by
    letI : Fact p.val.Prime := ⟨p.property⟩
    rw [Rat.cast_mul, norm_mul, log_mul] <;> simp [hx, hy]
  simp only [adel, h, finsum_add_distrib (cofinite_rat_log x) (cofinite_rat_log y)]
  rw [Rat.cast_mul, abs_mul, log_mul] <;> try simp [hx, hy]
  ring

private lemma adel_nat (n : ℕ) : adel n = 0 := by
  induction n using Nat.recOnMul with
  | zero => simp [adel]
  | one => simp [adel]
  | prime q hq =>
    have h1 : ∀ p : Nat.Primes, p ≠ ⟨q, hq⟩ →
        (letI : Fact p.val.Prime := ⟨p.property⟩; log ‖((q : ℚ) : Cp p)‖) = 0 := by
      intro p hp
      letI : Fact p.val.Prime := ⟨p.property⟩
      rw [Rat.cast_natCast, norm_nat_aux p.val q, Padic.norm_natCast_eq_one_iff.mpr, log_one]
      exact p.prop.coprime_iff_not_dvd.mpr fun h =>
        hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop hq).mp h))
    rw [adel, finsum_eq_single _ ⟨q, hq⟩ h1]
    letI : Fact q.Prime := ⟨hq⟩
    rw [Rat.cast_natCast, Rat.cast_natCast, norm_nat_aux q q, Padic.norm_p, log_inv,
      abs_of_pos (by exact_mod_cast hq.pos), add_neg_cancel]
  | mul a b ha hb =>
    by_cases ha0 : a = 0
    · simp [ha0, adel]
    by_cases hb0 : b = 0
    · simp [hb0, adel]
    rw [Nat.cast_mul, adel_mul (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb0),
      ha, hb, add_zero]

private lemma adel_int (n : ℤ) : adel n = 0 := by
  cases n with
  | ofNat k => simpa using adel_nat k
  | negSucc k =>
    have h (x : ℚ) : adel (-x) = adel x := by simp [adel]
    change adel (↑(-(k + 1 : ℕ) : ℤ)) = 0
    rw [Int.cast_neg, h, Int.cast_natCast, adel_nat]

lemma rat_product_formula (x : ℚ) :
    log |(x : ℝ)| + ∑ᶠ p : Nat.Primes, (letI : Fact p.val.Prime := ⟨p.property⟩; log ‖(x : Cp p)‖) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := adel_mul (Nat.cast_ne_zero.mpr x.den_ne_zero) hx (x := (x.den : ℚ))
  rw [Rat.den_mul_eq_num, adel_int, adel_nat, zero_add] at h
  exact h.symm

lemma psum_split {f : Place K → ℝ} (hf : ∀ᶠ v in cofinite, f v = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ᶠ p, ∑ v, f (.fin ⟨p, v⟩)) / finrank ℚ K := by
  rw [cofinite_place, cofinite_finPlace, eventually_cofinite] at hf
  have h p (hp : p ∉ hf.toFinset) : ∀ v, f (.fin ⟨p, v⟩) = 0 := by simpa using hp
  rw [psum_finite hf.toFinset h, finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
  intro p hp
  exact by_contra fun hn => hp (Finset.sum_eq_zero fun v _ => h p hn v)

private lemma sum_log_padic (q : ℕ) [Fact q.Prime] (x : K) :
    ∑ v : K →+* PadicComplex q, log ‖v x‖ = log ‖(Algebra.norm ℚ x : PadicComplex q)‖ :=
  sum_log_norm_embeddings (PadicComplex q) x

private lemma sum_log_fin_aux (p : Nat.Primes) (x : K) :
    ∑ v : FinEmb K p, log ((Place.fin ⟨p, v⟩).abs x) =
      letI : Fact p.val.Prime := ⟨p.property⟩; log ‖(Algebra.norm ℚ x : Cp p)‖ := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  exact sum_log_padic p.val x

lemma psum_log (x : K) : psum (fun v => log (v.abs x)) = 0 := by
  rw [psum_split (cofinite_log x)]
  have harch : ∑ σ : Arch K, log ((Place.arch σ).abs x) = log |(Algebra.norm ℚ x : ℝ)| := by
    change ∑ σ : K →+* ℂ, log ‖σ x‖ = _
    rw [sum_log_norm_embeddings ℂ x, Complex.norm_ratCast]
  have hfin : ∑ᶠ p : Nat.Primes, ∑ v : FinEmb K p, log ((Place.fin ⟨p, v⟩).abs x) =
      ∑ᶠ p : Nat.Primes, (letI : Fact p.val.Prime := ⟨p.property⟩; log ‖(Algebra.norm ℚ x : Cp p)‖) :=
    finsum_congr fun p => sum_log_fin_aux p x
  rw [harch, hfin, rat_product_formula (Algebra.norm ℚ x), zero_div]

end Pl

end Conjectures.Bsd.ShaAvJetsComplete
