import Conjectures.Bsd.ClosureShaAvArenaV2
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
Faithful v4.36.0 port of the place/residue/cyclotomic/avoidance base layer
for Conjectures.Bsd.ShaAvArenaV2.BlockBridgeToNoSimpleBad, directly reusing
Conjectures.Bsd.ShaAvCoarseV1 types (Cp, Arch, FinEmb, FinPlace, Place, psum,
Unram, IsInertia, IsFrobenius, rdLog, diffLog) with zero duplicate definitions.

Sources (openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0):
  OAI/Algebra/Order/MultiplicationBounds.lean
  OAI/NumberTheory/RankCircuits/Place/{Basic, Weak, Residue}.lean
  OAI/NumberTheory/ShaAV/Bridge/{Cycl, Avoid}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1

open Conjectures.Bsd.ShaAvCoarseV1
open NumberField Module Filter Topology

/-! ## OrderedMultiplication (OAI.Algebra.Order.MultiplicationBounds) -/

namespace OrderedMultiplication

variable {M : Type*} [MonoidWithZero M] [Preorder M] {a b : M}

theorem mul_le_one_of_nonneg_right [MulPosMono M]
    (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans hb

theorem mul_lt_one_of_left_lt [PosMulMono M]
    (ha₀ : 0 ≤ a) (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  (mul_le_of_le_one_right ha₀ hb).trans_lt ha

theorem mul_lt_one_of_right_lt [MulPosMono M]
    (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b < 1) : a * b < 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans_lt hb

end OrderedMultiplication

/-! ## Place.Basic (reusing ShaAvCoarseV1.{Cp, Arch, FinEmb, FinPlace, Place, psum}) -/

section PlaceBasic

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

omit [NumberField K] in
lemma place_fin_abs (e : FinPlace K) (x : K) :
    letI : Fact e.1.val.Prime := ⟨e.1.property⟩
    (Place.fin e).abs x = ‖e.2 x‖ := rfl

lemma cp_norm_rat (p : Nat.Primes) [Fact p.val.Prime] (x : ℚ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by
  have h : (x : PadicComplex p.val) = algebraMap (Padic p.val) (PadicComplex p.val) (x : Padic p.val) :=
    (map_ratCast (algebraMap (Padic p.val) (PadicComplex p.val)) x).symm
  rw [show (x : Cp p) = (x : PadicComplex p.val) from rfl, h]
  exact (norm_algebraMap (PadicComplex p.val) (x : Padic p.val)).trans (by rw [norm_one, mul_one])

lemma cp_norm_nat (p : Nat.Primes) [Fact p.val.Prime] (x : ℕ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by
  simpa using cp_norm_rat p x

lemma cp_norm_int (p : Nat.Primes) [Fact p.val.Prime] (x : ℤ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by
  simpa using cp_norm_rat p x

lemma cp_norm_p (p : Nat.Primes) [Fact p.val.Prime] :
    ‖(p.val : Cp p)‖ = (p.val : ℝ)⁻¹ :=
  (cp_norm_nat p p.val).trans Padic.norm_p

lemma cp_norm_nat_lt [Fact p.val.Prime] {x : ℕ} :
    ‖(x : Cp p)‖ < 1 ↔ p.val ∣ x := by
  rw [cp_norm_nat, lt_iff_le_and_ne]
  have h : ‖(x : Padic p.val)‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p.val) x
  simp [Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd, h]

lemma cp_norm_nat_unit [Fact p.val.Prime] {x : ℕ} :
    ‖(x : Cp p)‖ = 1 ↔ ¬ p.val ∣ x := by
  rw [cp_norm_nat, Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd]

lemma cp_norm_int_unit [Fact p.val.Prime] {x : ℤ} :
    ‖(x : Cp p)‖ = 1 ↔ ¬ (p.val : ℤ) ∣ x := by
  rw [cp_norm_int, Padic.norm_intCast_eq_one_iff,
    isCoprime_comm, (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd]

def cpInt (p : Nat.Primes) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ValuationSubring (Cp p) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  { carrier := {x | ‖x‖ ≤ 1}
    zero_mem' := by simp
    one_mem' := by simp
    mul_mem' := fun {x y} hx hy => by
      show ‖_‖ ≤ 1
      rw [norm_mul]
      exact OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
    neg_mem' := fun {x} hx => by simpa using hx, add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    mem_or_inv_mem' := fun x => by
      show ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀ }

lemma mem_cpInt {x : Cp p} :
    letI : Fact p.val.Prime := ⟨p.property⟩
    x ∈ cpInt p ↔ ‖x‖ ≤ 1 := Iff.rfl

omit [NumberField K] in
lemma finEmb_norm_le_one (v : FinEmb K p) (x : 𝓞 K) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖v x‖ ≤ 1 := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  have h : IsIntegral (cpInt p) (v x) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) v (Subsingleton.elim ..) x.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact mem_cpInt.mp y.2

lemma rat_integer {x : ℚ} (hx : ∀ p : Nat.Primes,
    letI : Fact p.val.Prime := ⟨p.property⟩; ‖(x : Cp p)‖ ≤ 1) :
    ∃ z : ℤ, (z : ℚ) = x := by
  suffices x.den = 1 from ⟨_, by simpa [this] using (Rat.den_mul_eq_num x).symm⟩
  by_contra ne
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd ne
  let p : Nat.Primes := ⟨q, hq⟩
  haveI : Fact p.val.Prime := ⟨p.property⟩
  have hn : ¬ q ∣ x.num.natAbs := hq.coprime_iff_not_dvd.mp
    (x.reduced.symm.of_dvd_left hd)
  have eq := congrArg (fun z : ℚ => ‖(z : Cp p)‖) (Rat.den_mul_eq_num x)
  push_cast at eq
  have : ‖(x.num : Cp p)‖ = 1 := cp_norm_int_unit.mpr (by rw [← Int.dvd_natAbs]; exact_mod_cast hn)
  rw [norm_mul, this] at eq
  exact ne_of_lt (OrderedMultiplication.mul_lt_one_of_left_lt
    (norm_nonneg _) (cp_norm_nat_lt.mpr hd) (hx p)) eq

open Polynomial in
lemma integral_of_fin {x : K} (hx : ∀ (p : Nat.Primes) (v : FinEmb K p),
    letI : Fact p.val.Prime := ⟨p.property⟩; ‖v x‖ ≤ 1) :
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
  haveI : Fact p.val.Prime := ⟨p.property⟩
  let R := cpInt p
  suffices h : (minpoly ℚ x).map (algebraMap ℚ (Cp p)) ∈ lifts (algebraMap R (Cp p)) by
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).mp h n
    rw [coeff_map, eq_ratCast] at hc
    rw [← hc]
    exact mem_cpInt.mp c.2
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hm.map _)]
  apply Multiset.prod_induction _ _ (fun _ _ => mul_mem) (one_mem _)
  intro b hb
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hb
  have : z ∈ (minpoly ℚ x).rootSet (Cp p) := by simpa [rootSet_def] using hz
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at this
  obtain ⟨v, rfl⟩ := this
  exact ⟨X - C (⟨v x, mem_cpInt.mpr (hx p v.toRingHom)⟩ : R), by simp⟩

def finPlaces (K : Type*) [Field K] [NumberField K] (s : Finset Nat.Primes) :
    Finset (FinPlace K) :=
  s.sigma fun p =>
    letI : Fintype (FinEmb K p) := Fintype.ofFinite _
    Finset.univ

lemma mem_finPlaces (s : Finset Nat.Primes) (v : FinPlace K) :
    v ∈ finPlaces K s ↔ v.1 ∈ s := by
  simp [finPlaces]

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
    rw [Finset.mem_coe, mem_finPlaces]
    exact h.mem_toFinset.mpr fun hv => hp (hv v)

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
    ∀ᶠ p : Nat.Primes in cofinite,
      letI : Fact p.val.Prime := ⟨p.property⟩
      ‖(n : Cp p)‖ = 1 := by
  have h : ∀ᶠ q in cofinite, q ∉ n.primeFactors := by
    simp only [eventually_cofinite, not_not]; exact n.primeFactors.finite_toSet
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h] with p hp
  haveI : Fact p.val.Prime := ⟨p.property⟩
  exact cp_norm_nat_unit.mpr fun hd => hp (Nat.mem_primeFactors.mpr ⟨p.prop, hd, hn⟩)

lemma cofinite_abs_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abs x ≤ 1 := by
  obtain ⟨n, hn, hi⟩ := integral_multiple x
  rw [cofinite_place, cofinite_finPlace]
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr hn)] with p hp v
  haveI : Fact p.val.Prime := ⟨p.property⟩
  have hu : ‖(n : Cp p)‖ = 1 := by
    rw [cp_norm_int_unit, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact cp_norm_nat_unit.mp hp
  have h : ‖v (n * x)‖ ≤ 1 := finEmb_norm_le_one v ⟨_, hi⟩
  simpa [place_fin_abs, hu, norm_mul] using h

lemma cofinite_abs_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abs x = 1 := by
  filter_upwards [cofinite_abs_le_one x, cofinite_abs_le_one x⁻¹] with v h hi
  exact h.antisymm (by rwa [map_inv₀, inv_le_one₀ (v.abs.pos hx)] at hi)

lemma cofinite_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abs x) = 0 := by
  by_cases h : x = 0
  · simp [h]
  filter_upwards [cofinite_abs_eq_one h] with v hv
  simp [hv]

/-! ## Place.Weak -/

lemma cp_p_lt (p : Nat.Primes) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(p.val : Cp p)‖ < 1 := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  exact cp_norm_nat_lt.mpr dvd_rfl

abbrev finPlaceAv (v : FinPlace K) : AbsoluteValue K ℝ := (Place.fin v).abs

lemma finPlace_nontriv (v : FinPlace K) : (finPlaceAv v).IsNontrivial := by
  haveI : Fact v.1.val.Prime := ⟨v.1.property⟩
  have h : finPlaceAv v v.1.val < 1 := by simpa [finPlaceAv, place_fin_abs] using cp_p_lt v.1
  exact ⟨_, fun hz => by
    have hz' := congrArg v.2 hz
    simp [v.1.prop.ne_zero] at hz', h.ne⟩

lemma finPlace_prime_eq {v w : FinPlace K} (h : (finPlaceAv v).IsEquiv (finPlaceAv w)) : v.1 = w.1 := by
  haveI : Fact v.1.val.Prime := ⟨v.1.property⟩
  haveI : Fact w.1.val.Prime := ⟨w.1.property⟩
  have h' : finPlaceAv w v.1.val < 1 := h.lt_one_iff.mp (by simp [finPlaceAv, place_fin_abs, cp_p_lt])
  rw [finPlaceAv, place_fin_abs, map_natCast, cp_norm_nat_lt] at h'
  exact Subtype.ext (((Nat.prime_dvd_prime_iff_eq w.1.prop v.1.prop).mp h').symm)

lemma finPlace_av_eq {v w : FinPlace K} (h : (finPlaceAv v).IsEquiv (finPlaceAv w)) :
    finPlaceAv v = finPlaceAv w := by
  haveI : Fact w.1.val.Prime := ⟨w.1.property⟩
  have h' := finPlace_prime_eq h
  obtain ⟨c, _, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have e := congrFun hc (v.1.val : K)
  simp only [finPlaceAv, place_fin_abs, map_natCast] at e
  rw [h'] at e
  have hp : 0 < ‖(w.1.val : Cp w.1)‖ := norm_pos_iff.mpr (by exact_mod_cast w.1.prop.ne_zero)
  have : c = 1 := by
    apply mul_right_cancel₀ (Real.log_neg hp (cp_p_lt _)).ne
    rw [← Real.log_rpow hp, e, one_mul]
  subst c
  ext x; simpa using congrFun hc x

lemma weak_basic (s : Finset (FinPlace K)) (b : s → K)
    (hb : ∀ v w : s, finPlaceAv v.val = finPlaceAv w.val → b v = b w)
    (r : s → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ x, ∀ v, finPlaceAv v.val (x - b v) < r v := by
  let f (v : s) := finPlaceAv v.val
  let g := fun v => Set.rangeFactorization f v
  let S := Set.range f
  let X := (u : S) → WithAbs u.val
  let U : Set X := ⋂ v, {x | dist (x (g v)) (WithAbs.toAbs _ (b v)) < r v}
  have ho : IsOpen U := isOpen_iInter_of_finite fun _ =>
    isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const
  have hg : Function.Surjective g := Set.rangeFactorization_surjective
  have hx : U.Nonempty := by
    choose j hj using hg
    refine ⟨fun u => WithAbs.toAbs _ (b (j u)), Set.mem_iInter.mpr fun v => ?_⟩
    rw [Set.mem_ofPred_eq]
    beta_reduce
    rw [hb (j (g v)) v (congrArg Subtype.val (hj (g v))), dist_self]
    exact hr _
  have hd : DenseRange (algebraMap K X) := AbsoluteValue.denseRange_algebraMap_pi
    (by rintro ⟨_, v, rfl⟩; exact finPlace_nontriv _)
    (by rintro ⟨_, v, rfl⟩ ⟨_, w, rfl⟩ hn he; exact hn (Subtype.ext (finPlace_av_eq he)))
  obtain ⟨x, hx⟩ := hd.exists_mem_open ho hx
  refine ⟨x, fun v => ?_⟩
  have h := Set.mem_iInter.mp hx v
  rw [Set.mem_ofPred_eq, dist_eq_norm_sub] at h
  exact h

lemma cp_norm_int_le_one (p : Nat.Primes) (z : ℤ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(z : Cp p)‖ ≤ 1 := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  exact (cp_norm_int p z).symm ▸ Padic.norm_int_le_one z

lemma cp_norm_int_lt (p : Nat.Primes) (z : ℤ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(z : Cp p)‖ < 1 ↔ (p.val : ℤ) ∣ z := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  rw [lt_iff_le_and_ne, eq_true (cp_norm_int_le_one _ _), true_and, ne_eq, cp_norm_int_unit, not_not]

def finRad (s : Finset Nat.Primes) : ℤ := ∏ q ∈ s, q.val

lemma finRad_ne (s : Finset Nat.Primes) : finRad s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q _ => by exact_mod_cast q.prop.ne_zero

lemma p_dvd_rad (s : Finset Nat.Primes) : (p.val : ℤ) ∣ finRad s ↔ p ∈ s := by
  rw [finRad, (Nat.prime_iff_prime_int.mp p.prop).dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, h⟩
    have : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (by exact_mod_cast h))
    rwa [this]
  · exact fun h => ⟨p, h, dvd_rfl⟩

omit [NumberField K] in
lemma finPlace_int_le (v : FinPlace K) (z : ℤ) : finPlaceAv v z ≤ 1 := by
  haveI : Fact v.1.val.Prime := ⟨v.1.property⟩
  simp [finPlaceAv, place_fin_abs, cp_norm_int_le_one]

omit [NumberField K] in
lemma finPlace_ultra (v : FinPlace K) (x y : K) :
    finPlaceAv v (x + y) ≤ max (finPlaceAv v x) (finPlaceAv v y) := by
  haveI : Fact v.1.val.Prime := ⟨v.1.property⟩
  simp only [finPlaceAv, place_fin_abs, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

lemma exists_rad_pow (s : Finset Nat.Primes) (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) (x : K) :
    ∃ n : ℕ, ∀ v : FinPlace K, v.1 ∈ s → finPlaceAv v (↑(finRad s ^ n : ℤ) * x) < r v := by
  suffices h : ∀ᶠ n : ℕ in atTop, ∀ v ∈ finPlaces K s, finPlaceAv v (↑(finRad s ^ n : ℤ) * x) < r v by
    simpa only [mem_finPlaces] using h.exists
  rw [eventually_all_finset]
  intro v hv
  haveI : Fact v.1.val.Prime := ⟨v.1.property⟩
  have h : finPlaceAv v (finRad s) < 1 := by
    rw [finPlaceAv, place_fin_abs, map_intCast, cp_norm_int_lt, p_dvd_rad]
    exact (mem_finPlaces ..).mp hv
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one ((finPlaceAv v).nonneg _) h).mul_const (finPlaceAv v x)
  rw [zero_mul] at t
  simpa only [map_mul, Int.cast_pow, map_pow] using t.eventually_lt_const (hr v)

lemma out_finset {α : Type*} {P : α → Prop} (h : ∀ᶠ a in cofinite, P a) :
    ∃ s : Finset α, ∀ a, a ∉ s → P a := by
  rw [eventually_cofinite] at h
  exact ⟨h.toFinset, by simp⟩

lemma cofinite_av_le (x : K) : ∀ᶠ v : FinPlace K in cofinite, finPlaceAv v x ≤ 1 :=
  (cofinite_place _).mp (cofinite_abs_le_one x)

lemma clear_outside (s : Finset Nat.Primes) (x : K) (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ z : ℤ, (∀ p ∈ s, letI : Fact p.val.Prime := ⟨p.property⟩; ‖(z : Cp p)‖ = 1) ∧
      (∀ v : FinPlace K, v.1 ∈ s → finPlaceAv v (z * x - x) < r v) ∧
      (∀ v : FinPlace K, v.1 ∉ s → finPlaceAv v (z * x) ≤ 1) := by
  classical
  obtain ⟨S, hS⟩ := out_finset ((cofinite_finPlace _).mp (cofinite_av_le x))
  let t := S \ s
  obtain ⟨n, hn⟩ := exists_rad_pow s r hr x
  obtain ⟨m, hm⟩ := exists_rad_pow t (fun _ => 1) (by simp) x
  have h : IsCoprime (finRad s) (finRad t) :=
    IsCoprime.prod_left fun p hp =>
      (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd.mpr (by simp [p_dvd_rad, t, hp])
  obtain ⟨a, b, e⟩ : IsCoprime (finRad s ^ (n + 1)) (finRad t ^ m) := h.pow
  refine ⟨b * finRad t ^ m, ?_, ?_, ?_⟩
  · intro p hp
    haveI : Fact p.val.Prime := ⟨p.property⟩
    rw [cp_norm_int_unit]
    intro hd
    apply (Nat.prime_iff_prime_int.mp p.prop).not_dvd_one
    rw [← e, pow_succ]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _) _) hd
  · intro v hv
    have hz : b * finRad t ^ m = 1 + (-a * finRad s) * finRad s ^ n := by linear_combination e
    rw [hz, Int.cast_add, Int.cast_one, add_mul, one_mul, add_sub_cancel_left,
      Int.cast_mul, mul_assoc, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left ((finPlaceAv v).nonneg _) (finPlace_int_le v _)) (hn v hv)
  · intro v hv
    by_cases h : v.1 ∈ S
    · rw [Int.cast_mul, mul_assoc, map_mul]
      exact OrderedMultiplication.mul_le_one_of_nonneg_right
        (finPlace_int_le v _) ((finPlaceAv v).nonneg _) (hm v (Finset.mem_sdiff.mpr ⟨h, hv⟩)).le
    · rw [map_mul]
      exact OrderedMultiplication.mul_le_one_of_nonneg_right
        (finPlace_int_le v _) ((finPlaceAv v).nonneg _) (hS _ h _)

lemma weak_finite (s : Finset Nat.Primes) (b : FinPlace K → K)
    (hb : ∀ v w : FinPlace K, v.1 ∈ s → w.1 ∈ s → finPlaceAv v = finPlaceAv w → b v = b w)
    (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ x, (∀ v : FinPlace K, v.1 ∈ s → finPlaceAv v (x - b v) < r v) ∧
      ∀ v : FinPlace K, v.1 ∉ s → finPlaceAv v x ≤ 1 := by
  obtain ⟨x, hx⟩ := weak_basic (finPlaces K s) (fun v => b v) (fun v w =>
    hb _ _ ((mem_finPlaces ..).mp v.prop) ((mem_finPlaces ..).mp w.prop)) (fun v => r v)
    (fun _ => hr _)
  obtain ⟨z, _, h, hh⟩ := clear_outside s x r hr
  refine ⟨z * x, fun v hv => ?_, hh⟩
  rw [← sub_add_sub_cancel (z * x) x]
  exact lt_of_le_of_lt (finPlace_ultra v ..) (max_lt (h v hv) (hx ⟨v, (mem_finPlaces ..).mpr hv⟩))

abbrev padAV (v : FinEmb K p) : AbsoluteValue K ℝ := finPlaceAv ⟨p, v⟩

lemma weak_int (b : FinEmb K p → K) (hb : ∀ v w, padAV v = padAV w → b v = b w)
    (h : ∀ v : FinEmb K p, letI : Fact p.val.Prime := ⟨p.property⟩; ‖v (b v)‖ ≤ 1)
    (r : FinEmb K p → ℝ) (hr : ∀ v : FinEmb K p, 0 < r v) :
    ∃ x : 𝓞 K, ∀ v : FinEmb K p, letI : Fact p.val.Prime := ⟨p.property⟩; ‖v x - v (b v)‖ < r v := by
  classical
  haveI : Fact p.val.Prime := ⟨p.property⟩
  let t (v : FinPlace K) := if hv : v.1 = p then b (hv ▸ v.2) else 0
  let s (v : FinPlace K) := if hv : v.1 = p then min (r (hv ▸ v.2)) 1 else 1
  obtain ⟨x, hx, hx'⟩ := weak_finite {p} t (by
    rintro ⟨q, v⟩ ⟨u, w⟩ hq hu he
    simp at hq hu
    subst q u
    simpa [t] using hb v w he) s (by intro v; unfold s; split <;> simp [hr])
  have hv (v : FinEmb K p) : ‖v x - v (b v)‖ < r v ∧ ‖v x - v (b v)‖ < 1 := by
    simpa [finPlaceAv, place_fin_abs, t, s] using hx ⟨p, v⟩ (by simp)
  refine ⟨⟨x, integral_of_fin fun q w => ?_⟩, fun v => (hv v).1⟩
  haveI : Fact q.val.Prime := ⟨q.property⟩
  by_cases hq : q = p
  · subst q
    rw [← sub_add_cancel (w x) (w (b w))]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hv w).2.le (h w))
  · exact hx' ⟨_, w⟩ (by simpa)

lemma weak_single (v : FinEmb K p) (x : K)
    (hx : letI : Fact p.val.Prime := ⟨p.property⟩; ‖v x‖ ≤ 1)
    (r : FinEmb K p → ℝ) (hr : ∀ w, 0 < r w) :
    ∃ y : 𝓞 K,
      (∀ w : FinEmb K p, padAV w = padAV v →
        letI : Fact p.val.Prime := ⟨p.property⟩; ‖w y - w x‖ < r w) ∧
      ∀ w : FinEmb K p, padAV w ≠ padAV v →
        letI : Fact p.val.Prime := ⟨p.property⟩; ‖w y‖ < r w := by
  classical
  haveI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨y, hy⟩ := weak_int (fun w => if padAV w = padAV v then x else 0)
    (by intros _ _ h; rw [h]) (by
      intro w; split
      · rename_i h
        change padAV w x ≤ 1; rw [h]; exact hx
      · simp) r hr
  exact ⟨y, (by intros w h; simpa [h] using hy w), by intros w h; simpa [h] using hy w⟩

/-! ## Place.Residue -/

open IsLocalRing

abbrev cpRes (p : Nat.Primes) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ResidueField (cpInt p)

abbrev cpRed (p : Nat.Primes) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  residue (cpInt p)

lemma cpRed_zero (x : cpInt p) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    cpRed p x = 0 ↔ ‖(x : Cp p)‖ < 1 := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  rw [residue_eq_zero_iff, ← not_iff_not, notMem_maximalIdeal, not_lt]
  constructor
  · rintro ⟨u, rfl⟩
    let y : cpInt p := ↑(u⁻¹)
    calc
      (1 : ℝ) = ‖(↑((↑u : cpInt p) * y) : Cp p)‖ := by simp [y]
      _ ≤ _ := by
        change ‖(↑(↑u : cpInt p) : Cp p) * y‖ ≤ _
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (mem_cpInt.mp y.prop)
  · intro hx
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : Cp p)⁻¹, mem_cpInt.mpr ?_⟩, Subtype.ext ?_⟩
    · rw [norm_inv]
      exact inv_le_one_of_one_le₀ hx
    · exact mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hx))

lemma cpRed_eq (x y : cpInt p) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    cpRed p x = cpRed p y ↔ ‖(x : Cp p) - y‖ < 1 := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  rw [← sub_eq_zero, ← map_sub, cpRed_zero]; rfl

lemma cpRes_charP (p : Nat.Primes) : CharP (cpRes p) p.val := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast (cpRed p), cpRed_zero]
  simpa using cp_p_lt p

/-! ## SAV.Bridge.Cycl -/

lemma residue_primitive {q : Nat.Primes} (ζ : cpInt q) {n : ℕ}
    (hn : ¬ q.val ∣ n)
    (hζ : letI : Fact q.val.Prime := ⟨q.property⟩; IsPrimitiveRoot (ζ : Cp q) n) :
    IsPrimitiveRoot (cpRed q ζ) n := by
  haveI : Fact q.val.Prime := ⟨q.property⟩
  haveI : CharP (cpRes q) q.val := cpRes_charP q
  have h : IsPrimitiveRoot ζ n := .of_map_of_injective
    (f := (cpInt q).subtype) hζ Subtype.val_injective
  refine ⟨by rw [← map_pow, h.pow_eq_one, map_one], fun m e => ?_⟩
  apply h.dvd_of_pow_eq_one m
  by_contra hne
  have hs := geom_sum_mul (ζ ^ m) n
  rw [pow_right_comm, h.pow_eq_one, one_pow, sub_self] at hs
  have hs0 := (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hne)
  apply hn
  have hs' := congrArg (cpRed q) hs0
  rw [← CharP.cast_eq_zero_iff (cpRes q) q.val]
  simpa [e] using hs'

lemma residue_order_ge {q : Nat.Primes} (ζ : cpInt q) {a b : ℕ}
    (ha : ¬ q.val ∣ a) (hn : 0 < a * b)
    (hζ : letI : Fact q.val.Prime := ⟨q.property⟩; IsPrimitiveRoot (ζ : Cp q) (a * b)) :
    a ≤ orderOf (cpRed q ζ) := by
  haveI : Fact q.val.Prime := ⟨q.property⟩
  have h : IsPrimitiveRoot ((ζ : Cp q) ^ b) a := hζ.pow hn (Nat.mul_comm ..)
  have hr := (residue_primitive (ζ ^ b) ha h).eq_orderOf
  rw [hr, map_pow]
  refine Nat.le_of_dvd ?_ (orderOf_pow_dvd b)
  refine orderOf_pos_iff.mpr ?_
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hn, ?_⟩
  rw [← map_pow, show ζ ^ (a * b) = 1 from Subtype.ext hζ.pow_eq_one, map_one]

lemma residue_pow_sep {q : Nat.Primes} (ζ : cpInt q) {m n : ℕ}
    (hm : m < orderOf (cpRed q ζ)) (hn : n < orderOf (cpRed q ζ))
    (hne : m ≠ n) :
    letI : Fact q.val.Prime := ⟨q.property⟩
    ‖(ζ : Cp q) ^ m - (ζ : Cp q) ^ n‖ = 1 := by
  haveI : Fact q.val.Prime := ⟨q.property⟩
  apply le_antisymm
  · exact mem_cpInt.mp (ζ ^ m - ζ ^ n : cpInt q).property
  · contrapose! hne
    apply pow_injOn_Iio_orderOf (x := cpRed q ζ) hm hn
    beta_reduce
    rw [← map_pow, ← map_pow, cpRed_eq]
    exact hne

lemma prim_norm {F : Type*} [NormedField F] {ζ : F} {n : ℕ} (hn : n ≠ 0)
    (hζ : IsPrimitiveRoot ζ n) : ‖ζ‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp
  rw [← norm_pow, hζ.pow_eq_one, norm_one, one_pow]

/-! ## SAV.Bridge.Avoid -/

open Polynomial in
private lemma avoid_red {ι : Type*} [Fintype ι] {q : Nat.Primes}
    (a : ι → ℕ) (ha : Function.Injective a) (c : ι → cpRes q)
    {j : ι} (hj : c j ≠ 0) :
    ∃ N : ℕ, ∀ z : cpRes q, N < orderOf z → (∑ i, z ^ a i * c i) ≠ 0 := by
  classical
  haveI : Fact q.val.Prime := ⟨q.property⟩
  let p := ∑ i, X ^ a i * C (c i)
  have hp : p ≠ 0 := by
    intro h
    replace h := congrArg (fun p : Polynomial (cpRes q) => p.coeff (a j)) h
    simp [p, coeff_X_pow, ha.eq_iff, hj] at h
  exact ⟨p.roots.toFinset.sup orderOf, fun z ho hz =>
    ho.not_ge (Finset.le_sup (f := orderOf)
      (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr
        (by simpa only [IsRoot, p, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C] using hz))))⟩

lemma avoid {ι : Type*} [Fintype ι] {q : Nat.Primes}
    (a : ι → ℕ) (ha : Function.Injective a) (c : ι → Cp q) :
    ∃ N : ℕ, ∀ z : cpInt q, N < orderOf (cpRed q z) → ∀ i,
      letI : Fact q.val.Prime := ⟨q.property⟩
      ‖c i‖ ≤ ‖∑ k, (z : Cp q) ^ a k * c k‖ := by
  haveI : Fact q.val.Prime := ⟨q.property⟩
  by_cases hc : ∀ i, c i = 0
  · exact ⟨0, fun _ _ i => by simp [hc]⟩
  obtain ⟨j₀, h₀⟩ := not_forall.mp hc
  have : Nonempty ι := ⟨j₀⟩
  obtain ⟨j, hj⟩ := Finite.exists_max (fun i => ‖c i‖)
  have h : 0 < ‖c j‖ := (norm_pos_iff.mpr h₀).trans_le (hj j₀)
  let d : ι → cpInt q := fun i => ⟨c i / c j, mem_cpInt.mpr (by
    rw [norm_div, div_le_one h]
    exact hj i)⟩
  have hj1 : d j = 1 := Subtype.ext (div_self (norm_pos_iff.mp h))
  obtain ⟨N, hN⟩ := avoid_red a ha (fun i => cpRed q (d i)) (j := j) (by simp [hj1])
  refine ⟨N, fun z hz i => (hj i).trans ?_⟩
  have hh := hN _ hz
  simp only [← map_pow, ← map_mul, ← map_sum, Ne, cpRed_zero] at hh
  simpa [d, ← mul_div_assoc, ← Finset.sum_div, norm_div, div_lt_one h] using hh

end PlaceBasic

end Conjectures.Bsd.ShaAvBridgeV1
