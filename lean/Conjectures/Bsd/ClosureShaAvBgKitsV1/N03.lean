import Conjectures.Bsd.ClosureShaAvBgKitsV1.N02

/-!
Good-place jet interpolation (part 3/4) for Conjectures.Bsd.ShaAvNnV1.
-/
noncomputable section
namespace Conjectures.Bsd.ShaAvNnV1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvSmoothV1

/-! ### OAI.NumberTheory.RankCircuits.Place.Height -/

section


namespace OAI.NumberTheory.RankCircuits

variable {K : Type*} [Field K]

inductive Place (K : Type*) [Field K]
  | arch (σ : Arch K)
  | fin (e : FinPlace K)

def Place.abs : Place K → AbsoluteValue K ℝ
  | .arch σ => (NormedField.toAbsoluteValue ℂ).comp σ.injective
  | .fin e => (NormedField.toAbsoluteValue _).comp e.2.injective

theorem Place.arch_abs (σ : Arch K) (x : K) :
    (Place.arch σ).abs x = ‖σ x‖ := rfl
theorem Place.fin_abs (e : FinPlace K) (x : K) :
    (Place.fin e).abs x = ‖e.2 x‖ := rfl

variable [NumberField K]

/-- Sum over places normalized by degree. -/
def psum (f : Place K → ℝ) : ℝ :=
  (∑ᶠ v, f v) / Module.finrank ℚ K

/-- Absolute logarithmic height. -/
def ht (x : K) : ℝ := psum (fun v => Real.posLog (v.abs x))

end OAI.NumberTheory.RankCircuits
end

/-! ### OAI.Algebra.Order.MultiplicationBounds -/

/-! Multiplicative bounds obtained by comparing one factor with (1). -/

section

namespace OAI.OrderedMultiplication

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

end OAI.OrderedMultiplication
end

/-! ### OAI.NumberTheory.RankCircuits.Place.Basic -/

section



namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}


lemma cp_norm_rat (p : Nat.Primes) (x : ℚ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by
  simpa using norm_algebraMap (Cp p) (x : Padic p.val)

lemma cp_norm_nat (p : Nat.Primes) (x : ℕ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x

lemma cp_norm_int (p : Nat.Primes) (x : ℤ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x

lemma cp_norm_p (p : Nat.Primes) : ‖(p.val : Cp p)‖ = (p.val : ℝ)⁻¹ :=
  (cp_norm_nat ..).trans Padic.norm_p

lemma cp_norm_nat_lt {x : ℕ} : ‖(x : Cp p)‖ < 1 ↔ p.val ∣ x := by
  rw [cp_norm_nat, lt_iff_le_and_ne]
  have h : ‖(x : Padic p.val)‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p:=p.val) x
  simp [Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd, h]

lemma cp_norm_nat_unit {x : ℕ} : ‖(x : Cp p)‖ = 1 ↔ ¬ p.val ∣ x := by
  rw [cp_norm_nat, Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd]

lemma cp_norm_int_unit {x : ℤ} : ‖(x : Cp p)‖ = 1 ↔ ¬ (p.val : ℤ) ∣ x := by
  rw [cp_norm_int, Padic.norm_intCast_eq_one_iff,
    isCoprime_comm, (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd]


def cpInt (p : Nat.Primes) : ValuationSubring (Cp p) :=
  { carrier := {x | ‖x‖ ≤ 1},
    zero_mem' := by simp,
    one_mem' := by simp,
    mul_mem' := fun {x y} hx hy => by
      show ‖_‖ ≤ 1
      rw [norm_mul]
      exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy, add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy),
    neg_mem' := fun {x} hx => by simpa using hx,
    mem_or_inv_mem' := fun x => by
      show ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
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
  exact ne_of_lt (OAI.OrderedMultiplication.mul_lt_one_of_left_lt (norm_nonneg _) (cp_norm_nat_lt.mpr hd) (hx p)) eq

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
    simp [finPlaces]; exact ⟨v,hp⟩

lemma cofinite_place (P : Place K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ v in cofinite, P (.fin v) := by
  constructor
  · exact fun h => Function.Injective.tendsto_cofinite (f := Place.fin)
      (fun _ _ => Place.fin.inj) |>.eventually h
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
    ∀ᶠ v : Place K in cofinite, v.abs x ≤ 1 := by
  obtain ⟨n, hn, hi⟩ := integral_multiple x
  rw [cofinite_place, cofinite_finPlace]
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr hn)] with p hp v
  have hu : ‖(n : Cp p)‖ = 1 := by
    rw [cp_norm_int_unit, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact cp_norm_nat_unit.mp hp
  have h : ‖v (n*x)‖ ≤ 1 := finEmb_norm_le_one v ⟨_, hi⟩
  rwa [map_mul, norm_mul, map_intCast, hu, one_mul] at h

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

variable {f g : Place K → ℝ}

lemma psum_add (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0) :
    psum (fun v => f v + g v) = psum f + psum g := by
  rw [psum, finsum_add_distrib hf hg, add_div]; rfl

lemma psum_nonneg (hf : ∀ v, 0 ≤ f v) : 0 ≤ psum f :=
  div_nonneg (finsum_nonneg hf) (by positivity)

lemma psum_mono (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0)
    (h : ∀ v, f v ≤ g v) : psum f ≤ psum g := by
  rw [psum, psum, ← sub_nonneg, ← sub_div, ← finsum_sub_distrib hg hf]
  exact psum_nonneg (f := fun v => g v - f v) fun v => sub_nonneg.mpr (h v)


lemma psum_finite_basic (s : Finset (FinPlace K))
    (hf : ∀ v, v ∉ s → f (.fin v) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ v ∈ s, f (.fin v)) / finrank ℚ K := by
  let a : Arch K ↪ Place K := ⟨_, fun _ _ => Place.arch.inj⟩
  let b : FinPlace K ↪ Place K := ⟨_, fun _ _ => Place.fin.inj⟩
  have hd : Disjoint (Finset.univ.map a) (s.map b) := by
    simp [Finset.disjoint_left, a, b]
  rw [psum, finsum_eq_sum_of_support_subset f
      (s := Finset.disjUnion _ _ hd),
    Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  · rfl
  · rintro (σ|v) h
    · exact Finset.mem_disjUnion.mpr (Or.inl (Finset.mem_map.mpr ⟨σ, Finset.mem_univ _, rfl⟩))
    · have hv : v ∈ s := by_contradiction fun h' => h (hf v h')
      exact Finset.mem_disjUnion.mpr (Or.inr (Finset.mem_map.mpr ⟨v, hv, rfl⟩))

lemma psum_finite (s : Finset Nat.Primes)
    (hf : ∀ p, p ∉ s → ∀ v, f (.fin ⟨p,v⟩) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ p ∈ s, ∑ v, f (.fin ⟨p,v⟩)) / finrank ℚ K := by
  rw [psum_finite_basic (finPlaces K s), Finset.sum_sigma']
  · rfl
  · intro v hv; exact hf _ (by simpa [finPlaces] using hv) _

end OAI.NumberTheory.RankCircuits
end

/-! ### OAI.NumberTheory.ShaAV.NN.Assembly -/

/-!
# Configuration with Hilbert bounds and interpolation
-/


namespace SAV.NN

open Filter Module

private structure Spec (X : AV) (D : NN.Config X) : Prop where
  lower (n : ℕ) :
    D.e * (n + X.g).choose X.g ≤ finrank ℂ (X.forms (n + D.slack))
  upper (n : ℕ) :
    finrank ℂ (X.forms n) ≤ D.e * (n + D.slack + X.g).choose X.g
  defined (F : Amb) : X.Defined F → D.param.Defined F
  cert : Certified (D.param.arc 0).coord (fun i => if i.val + 1 = X.g then 1 else D.e)
    D.e D.slack

variable [Normalization]

private theorem finrank_forms {X : AV} (p : Params X) (n : ℕ) :
    finrank ℂ (X.forms n) = finrank ℂ ↥(space (p.arc 0).coord ^ n) := by
  let V := MvPolynomial.homogeneousSubmodule X.ι ℂ n
  let f := X.ev.toLinearMap.domRestrict V
  let g := (MvPolynomial.aeval (p.arc 0).coord).toLinearMap.domRestrict V
  have he : f.ker = g.ker := by
    ext P
    change X.ev P.val = 0 ↔ MvPolynomial.aeval _ P.val = 0
    refine ⟨fun h => (p.arc 0).vanish P.property (fun x => ?_),
      Normalization.detect p p.reg_zero P.property⟩
    rw [← PVX.ev_apply, h]
    rfl
  rw [PV.forms, space_pow, ← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  exact f.quotKerEquivRange.finrank_eq.symm.trans (by rw [he]; exact g.quotKerEquivRange.finrank_eq)

variable [SmoothKit]

private theorem exists_config (X : AV) : ∃ D, Spec X D := by
  obtain ⟨p, c, hp, r⟩ := Normalization.exists_rec X
  haveI := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin X.g) ℂ)
  obtain ⟨e, f, he, hf, hi, d, hu⟩ := r.exists_independent
  let s := Nat.card (Fin c → X.ι) * (c + 1) + (c + d)
  have hs : Nat.card (Fin c → X.ι) * (c + 1) ≤ s := Nat.le_add_right _ _
  have axes_dim (n : ℕ) : finrank ℂ ↥(axes (Fin X.g) ℂ ^ n) =
      (n + X.g).choose X.g := by
    rw [finrank_axes_pow_eq_card, Taylor.card_degree_le, Nat.card_fin]
  have lower (n : ℕ) : e * (n + X.g).choose X.g ≤ finrank ℂ (X.forms (n + s)) := by
    rw [finrank_forms p, ← axes_dim]
    haveI := r.finite_pow (n + s)
    exact (r.lower hf hi n).trans (Submodule.finrank_mono (r.mono (by unfold s; omega)))
  have upper (n : ℕ) : finrank ℂ (X.forms n) ≤ e * (n + s + X.g).choose X.g := by
    rw [finrank_forms p]
    apply (hu n).trans
    rw [axes_dim]
    exact Nat.mul_le_mul_left e (Nat.choose_le_choose _ (by unfold s; omega))

  by_cases h : X.g = 0
  · have hempty : IsEmpty (Fin X.g) := by rw [h]; infer_instance
    exact ⟨⟨e, he, p, s⟩, ⟨lower, upper, hp, ⟨he, c, r, hs, .inl hempty⟩⟩⟩
  let z : Fin X.g := ⟨X.g - 1, by omega⟩
  obtain ⟨a, N, ha, hz, hw⟩ := exists_line_witness z r hf hi ⊥
  obtain ⟨q, hq, rq, haxis⟩ := shear p r z a ha hz
  refine ⟨⟨e, he, q, s⟩, ⟨lower, upper, fun F hF => hq F (hp F hF),
    ⟨he, c, rq, hs, .inr ⟨z, N, if_pos ?_, fun i hne => if_neg ?_, ?_⟩⟩⟩⟩
  · dsimp [z]
    omega
  · intro hi'
    apply hne
    apply Fin.ext
    dsimp [z]
    omega
  · rwa [← haxis] at hw

open OAI.NumberTheory.RankCircuits

omit [Normalization] in
private theorem interpolation [NNData] (X : AV) (h : Spec X (NNData.data X)) :
    (∀ F : Amb, X.Defined F → nn_JetSurj X (· ∈ F)) ∧
    (X.Algebraic → ∀ᶠ p in cofinite, nn_GoodJet X p) := by
  let δ := ((nn_param X).arc 0).coord
  obtain ⟨d, hd, _, hinterp⟩ :=
    (show Certified δ (nn_wt X) (nn_e X) (nn_jetSlack X) from h.cert).denominator
  have hs (T : Subring ℂ) (ht : coeffRing δ ≤ T) (hu : d⁻¹ ∈ T) : nn_JetSurj X (· ∈ T) := by
    intro n α
    obtain ⟨P, hP, hp, hinterp'⟩ := hinterp T ht hu n α
    refine ⟨P, hP, hp, fun β hβ => (hinterp' β hβ).trans ?_⟩
    by_cases he : β = α <;> simp [he]
  have hr {F : Amb} (hX : X.Defined F) : coeffRing δ ≤ F.toSubfield.toSubring :=
    coeffRing_le (Params.Defined.rat_arc_zero (h.defined F hX) hX)
  refine ⟨fun F hX => hs _ (hr hX) (F.inv_mem (hr hX hd)), fun hAlg => ?_⟩
  obtain ⟨F, _, hF⟩ := hAlg.exists_defined
  have hg := cofinite_abs_le_one (⟨d⁻¹, F.inv_mem (hr hF hd)⟩ : F)
  rw [cofinite_place, cofinite_finPlace] at hg
  filter_upwards [hg] with p hp v hv K hK
  exact hs (K.toSubfield.toSubring ⊓ (cpInt p).toSubring.comap v.toRingHom)
    (le_inf (hr hK) (coeffRing_le hv)) ⟨K.inv_mem (hr hK hd), hp (padRes F v)⟩

theorem exists_theory : ∃ D : NNData, @NNTheory D := by
  choose d hd using exists_config
  let D : NNData := ⟨d⟩
  exact ⟨D, {
    hilbert_lower := fun X => (hd X).lower
    hilbert_upper := fun X => (hd X).upper
    param_defined := fun X {_} => (hd X).defined _
    jetSurj := fun X {_} => (interpolation X (hd X)).1 _
    eventually_goodJet := fun X h => (interpolation X (hd X)).2 h
    detect := Normalization.detect
  }⟩

end SAV.NN

/-! ### OAI.NumberTheory.ShaAV.PV.Homogeneous -/

/-!
# Homogeneity of the vanishing ideal
-/

section

open MvPolynomial hiding X

variable {X : PV} {P : MvPolynomial X.ι ℂ}

theorem mem_I_cone :
    P ∈ X.I ↔ ∀ (x : X.pts) (c : ℂ), P.eval (c • X.coord x) = 0 := by
  simp [PV.I, RingHom.mem_ker]

theorem ev_eq_zero_of_mem_I (h : P ∈ X.I) : X.ev P = 0 := by
  funext x
  change aeval _ P = 0
  rw [aeval_eq_eval]
  simpa using mem_I_cone.mp h x 1

theorem mem_I_homogeneous {d : ℕ} (hp : P.IsHomogeneous d) :
    P ∈ X.I ↔ X.ev P = 0 := by
  refine ⟨ev_eq_zero_of_mem_I, fun h => mem_I_cone.mpr fun x c => ?_⟩
  rw [hp.eval_smul, ← aeval_eq_eval]
  exact mul_eq_zero_of_right _ (congrFun h x)

theorem homogeneousComponent_mem_I (h : P ∈ X.I) (d : ℕ) :
    homogeneousComponent d P ∈ X.I := by
  by_cases hd : P.totalDegree < d
  · rw [homogeneousComponent_eq_zero _ _ hd]
    exact Ideal.zero_mem _
  rw [mem_I_homogeneous (homogeneousComponent_isHomogeneous d P)]
  funext x
  change aeval (X.coord x) _ = 0
  rw [aeval_eq_eval]
  have H : ∑ i ∈ Finset.range (P.totalDegree+1), Polynomial.monomial i
      ((homogeneousComponent i P).eval (X.coord x)) = 0 := by
    have : Infinite ℂ := Infinite.of_injective _ Nat.cast_injective
    apply Polynomial.funext
    intro c
    have e := mem_I_cone.mp h x c
    rw [← sum_homogeneousComponent P, map_sum] at e
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← e]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Polynomial.eval_monomial,
        (homogeneousComponent_isHomogeneous i P).eval_smul, mul_comm]
  have hd' : d < P.totalDegree+1 := by omega
  have hH : ∑ c ∈ Finset.range (P.totalDegree + 1),
      (Polynomial.monomial c (eval (X.coord x) (homogeneousComponent c P))).coeff d = 0 := by
    simpa [Polynomial.finsetSum_coeff] using congrArg (fun q => q.coeff d) H
  rw [Finset.sum_eq_single d] at hH
  · simpa [Polynomial.coeff_monomial] using hH
  · intro c _ hcd; simp [Polynomial.coeff_monomial, hcd]
  · intro hnd; exact (hnd (Finset.mem_range.mpr hd')).elim


end

/-! ### OAI.NumberTheory.ShaAV.NN.Cone -/

/-!
# Cone primes

Some elementary ways to construct chains below evaluation ideals,
using homogeneous scaling.
-/

section

open MvPolynomial

namespace SAV.NN.Cone

variable (X : AV)

/-- Homogeneous coordinate ring. -/
abbrev R := MvPolynomial X.ι ℂ ⧸ X.I

abbrev mk : MvPolynomial X.ι ℂ →ₐ[ℂ] R X := Ideal.Quotient.mkₐ ℂ _

variable {X}

lemma mk_surjective : Function.Surjective (mk X) := Ideal.Quotient.mkₐ_surjective _ _

lemma mk_eq_zero {f : MvPolynomial X.ι ℂ} : mk X f = 0 ↔ f ∈ X.I :=
  Ideal.Quotient.eq_zero_iff_mem

lemma regular {f : MvPolynomial X.ι ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (hne : X.ev f ≠ 0) :
    mk X f ∈ nonZeroDivisors (R X) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro a
  obtain ⟨g, rfl⟩ := mk_surjective a
  rw [← map_mul, mk_eq_zero, mk_eq_zero]
  intro h
  rw [← sum_homogeneousComponent g]
  apply sum_mem
  intro i hi
  have hg j := homogeneousComponent_isHomogeneous j g
  have hv := homogeneousComponent_mem_I h (i + d)
  rw [← sum_homogeneousComponent g, Finset.sum_mul, map_sum,
    Finset.sum_eq_single_of_mem i hi,
    homogeneousComponent_eq_self ((hg i).mul hf),
    mem_I_homogeneous ((hg i).mul hf), map_mul] at hv
  · rw [mem_I_homogeneous (hg i)]
    by_contra h'
    letI := X.top
    letI := X.irred
    obtain ⟨x, hx, hx'⟩ := nonempty_preirreducible_inter
      (PVX.isOpen_support X.toPV (PVX.ev_mem X.toPV (hg i))) (PVX.isOpen_support X.toPV (PVX.ev_mem X.toPV hf))
      (Function.support_nonempty_iff.mpr h') (Function.support_nonempty_iff.mpr hne)
    exact mul_ne_zero hx hx' (congrFun hv x)
  · intro j _ hji
    rw [homogeneousComponent_of_mem ((hg j).mul hf), if_neg (by omega)]

lemma one_le_height {f : MvPolynomial X.ι ℂ} {d : ℕ} (hf : f.IsHomogeneous d)
    (hne : X.ev f ≠ 0) {I : Ideal (R X)} (hI : mk X f ∈ I) :
    1 ≤ I.height :=
  (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (regular hf hne)).trans
    (Ideal.height_mono ((Ideal.span_singleton_le_iff_mem _).mpr hI))

section eval
variable {S : Type} [CommRing S] [Algebra ℂ S] [Aug S] (ξ : Inf X.toPV S)

private lemma vanish {T : Type} [CommRing T] [Algebra ℂ T] (φ : S →ₐ[ℂ] T)
    (c : T) (f : MvPolynomial X.ι ℂ) (hf : f ∈ X.I) :
    aeval (c • fun i => φ (ξ.coord i)) f = 0 := by
  rw [← sum_homogeneousComponent f, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hg := homogeneousComponent_isHomogeneous i f
  have he := ev_eq_zero_of_mem_I (homogeneousComponent_mem_I hf i)
  rw [Inf.aeval_homogeneous_smul hg, ← comp_aeval_apply,
    ξ.vanish hg (fun y => by rw [← PVX.ev_apply X.toPV, he]; rfl), map_zero, mul_zero]

def eval : R X →ₐ[ℂ] S :=
  Ideal.Quotient.liftₐ _ (aeval ξ.coord) fun f hf => by
    simpa using vanish ξ (AlgHom.id ℂ S) 1 f hf

lemma eval_mk (f : MvPolynomial X.ι ℂ) : eval ξ (mk X f) = aeval ξ.coord f := rfl

def m : Ideal (R X) := RingHom.ker (eval ξ)

instance [IsDomain S] : (m ξ).IsPrime := RingHom.ker_isPrime _

lemma mk_mem {f : MvPolynomial X.ι ℂ} : mk X f ∈ m ξ ↔ aeval ξ.coord f = 0 := .rfl

lemma exists_lt [IsDomain S] :
    ∃ p : Ideal (R X), p.IsPrime ∧ p < m ξ ∧ ∀ {d : ℕ} {f : MvPolynomial X.ι ℂ},
      f.IsHomogeneous d → mk X f ∈ m ξ → mk X f ∈ p := by
  let φ : S →ₐ[ℂ] Polynomial S := IsScalarTower.toAlgHom ..
  let c := (Polynomial.X : Polynomial S)
  let u := c • fun i => φ (ξ.coord i)
  let ψ := Ideal.Quotient.liftₐ X.I (aeval u) (vanish ξ φ c)
  refine ⟨RingHom.ker ψ, RingHom.ker_isPrime _, ⟨?_, ?_⟩, ?_⟩
  · intro a
    obtain ⟨f, rfl⟩ := mk_surjective a
    intro (h : aeval u f = 0)
    rw [mk_mem]
    let e := (Polynomial.aeval (R := S) (1 : S)).restrictScalars ℂ
    replace h := congrArg e h
    have hu : (fun i => e (u i)) = ξ.coord := by
      funext i
      simp [u, φ, c, e]
    rwa [map_zero, comp_aeval_apply, hu] at h
  · intro h
    let i := X.lead ξ.base
    have : aeval u (MvPolynomial.X i - 1 : MvPolynomial X.ι ℂ) = 0 :=
      h ((mk_mem ξ).mpr (by simp [i, Inf.norm]))
    apply Polynomial.X_sub_C_ne_zero (1 : S)
    simpa [u, i, c, Inf.norm] using this
  · intro d f hf h
    change aeval (c • _) f = 0
    rw [Inf.aeval_homogeneous_smul hf, ← comp_aeval_apply, (mk_mem ξ).mp h,
      map_zero, mul_zero]

lemma le_base : m ξ ≤ m (Inf.liftComplex X.toPV ξ.base) := by
  intro a
  obtain ⟨f, rfl⟩ := mk_surjective a
  rw [mk_mem, mk_mem]
  intro h
  replace h := congrArg Aug.res h
  rw [map_zero, comp_aeval_apply] at h
  simpa only [Inf.reduce] using! h

end eval
end SAV.NN.Cone
end

/-! ### OAI.NumberTheory.ShaAV.NN.ConeHeight -/

/-!
# Point ideal height bound via tangent space
-/

section

open MvPolynomial Module

namespace SAV.NN.Cone

lemma exists_sep {ι : Type} [Finite ι] (S : Submodule ℂ (ι → ℂ)) :
    ∃ t : Finset ι, t.card ≤ finrank ℂ S ∧
      ∀ v ∈ S, (∀ i ∈ t, (v : ι → ℂ) i = 0) → v = 0 := by
  classical
  induction hn : finrank ℂ S using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases h : ∀ v ∈ S, (v : ι → ℂ) = 0
    · exact ⟨∅, by simp, fun v hv _ => h v hv⟩
    push Not at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    let T := S ⊓ LinearMap.ker (LinearMap.proj i)
    have hT : finrank ℂ T < n := by
      rw [← hn]
      exact Submodule.finrank_lt_finrank_of_lt ⟨inf_le_left, fun hh => hi (hh hv).2⟩
    obtain ⟨t, ht, he⟩ := ih _ hT T rfl
    exact ⟨insert i t, (Finset.card_insert_le _ _).trans (by omega),
      fun w hw hz => he w ⟨hw, hz i (by simp)⟩ fun j hj => hz j (by simp [hj])⟩

open scoped Pointwise in
private lemma minimal {A : Type} [CommRing A] [IsNoetherianRing A]
    (p : Ideal A) [hp : p.IsPrime] (I : Ideal A) (hI : I ≤ p) (hle : p ≤ I ⊔ p*p) :
    p ∈ I.minimalPrimes := by
  obtain ⟨r, hr, h⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := p) (IsNoetherian.noetherian p) le_rfl hle
  refine ⟨⟨hp, hI⟩, fun q hq hqp a ha => ?_⟩
  have : r * a ∈ q := hq.2 (h (Submodule.smul_mem_pointwise_smul _ _ _ ha))
  refine (hq.1.mem_or_mem this).resolve_left fun hf => ?_
  have := p.sub_mem (hqp hf) hr
  rw [sub_sub_cancel] at this
  exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr this)

variable {X : AV} (x : X.pts)

private noncomputable def δ (f : MvPolynomial X.ι ℂ) : R X :=
  mk X f - algebraMap ℂ (R X) (f.eval (X.coord x))

lemma point_eval (f : MvPolynomial X.ι ℂ) :
    eval (Inf.liftComplex X.toPV x) (mk X f) = f.eval (X.coord x) := by
  rw [eval_mk, aeval_eq_eval]; rfl

private lemma δ_mem (f : MvPolynomial X.ι ℂ) : δ x f ∈ m (Inf.liftComplex X.toPV x) := by
  change eval _ _ = 0
  rw [δ, map_sub, point_eval, AlgHom.commutes]
  exact sub_self _

private lemma dual_delta (φ : Dual ℂ (R X))
    (hφ : ∀ a ∈ m (Inf.liftComplex X.toPV x) * m (Inf.liftComplex X.toPV x), φ a = 0)
    (f : MvPolynomial X.ι ℂ) :
    φ (δ x f) = AV.dPol f (X.coord x) (fun i => φ (δ x (MvPolynomial.X i))) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [δ, eval_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_self, map_zero]
    exact (dPol_C ..).symm
  | add f g ih jh =>
    have e : δ x (f + g) = δ x f + δ x g := by
      simp only [δ, map_add]
      ring
    rw [e, map_add, ih, jh, dPol_add]
  | mul_X f i ih =>
    let g : MvPolynomial X.ι ℂ := MvPolynomial.X i
    have e : δ x (f * g) =
        (f.eval (X.coord x)) • δ x g +
        (g.eval (X.coord x)) • δ x f + δ x f * δ x g := by
      have hsm (c : ℂ) (a : R X) : c • a = algebraMap ℂ (R X) c * a := Algebra.smul_def c a
      rw [hsm, hsm]
      simp only [δ, map_mul]
      ring
    rw [dPol_mul, dPol_X, e, map_add,
      hφ _ (Ideal.mul_mem_mul (δ_mem ..) (δ_mem ..)), add_zero, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ih]

lemma point_height [SmoothKit] : (m (Inf.liftComplex X.toPV x)).height ≤ X.g + 1 := by
  classical
  let p := m (Inf.liftComplex X.toPV x)
  obtain ⟨t, ht, hs⟩ := exists_sep (AV.tangent X.toPV x (X.lead x))
  rw [finrank_tangent X (by simp)] at ht
  let s := (insert (X.lead x) t).image (fun i => δ x (MvPolynomial.X i))
  have hc : s.card ≤ X.g + 1 := Finset.card_image_le.trans
    ((Finset.card_insert_le ..).trans (Nat.add_le_add_right ht _))
  let I := Ideal.span (s : Set (R X))
  refine le_trans (b := (s.card : ℕ∞)) ?_ (by exact_mod_cast hc)
  apply Ideal.height_le_card_of_mem_minimalPrimes_span_finset
  apply minimal p I
  · refine Ideal.span_le.mpr fun a ha => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact δ_mem ..
  intro a ha
  change a ∈ (I ⊔ p*p : Ideal (R X)).restrictScalars ℂ
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq
    (W := (I ⊔ p*p : Ideal (R X)).restrictScalars ℂ), Submodule.mem_dualCoannihilator]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  have hd := dual_delta x φ (fun b hb => hφ b ((show p*p ≤ I ⊔ p*p from le_sup_right) hb))
  let v := fun i => φ (δ x (MvPolynomial.X i))
  have hv (i) (hi : i ∈ insert (X.lead x) t) : v i = 0 :=
    hφ _ ((show I ≤ I ⊔ p*p from le_sup_left) (Ideal.subset_span (Finset.mem_image_of_mem _ hi)))
  have htang : v ∈ AV.tangent X.toPV x (X.lead x) := by
    refine ⟨hv _ (by simp), fun d f hf hzero => ?_⟩
    have hz : mk X f = 0 := by
      rw [mk_eq_zero, mem_I_cone]
      intro y c
      rw [hf.eval_smul, hzero, mul_zero]
    rw [← hd, δ, hz, hzero, map_zero, sub_zero, map_zero]
  have hv0 := hs v htang (fun i hi => hv i (by simp [hi]))
  obtain ⟨f, rfl⟩ := mk_surjective a
  have he : f.eval (X.coord x) = 0 := (point_eval x f).symm.trans ha
  simpa only [δ, he, map_zero, sub_zero] using
    (hd f).trans (show AV.dPol f _ v = 0 by rw [hv0, map_zero])

lemma height_le [SmoothKit] {S : Type} [CommRing S] [Algebra ℂ S] [Aug S] (ξ : Inf X.toPV S) :
    (m ξ).height ≤ X.g + 1 :=
  (Ideal.height_mono (le_base ξ)).trans (point_height _)

end SAV.NN.Cone
end

/-! ### OAI.NumberTheory.ShaAV.NN.Select -/

/-!
# Basepoint-free linear parameters

Intersect the denominator hyperplane successively by g further rational
hyperplanes. Avoid finitely many bad loci at each step. Simultaneously
cut the tangent space at 0.
-/

section

open MvPolynomial Module

namespace SAV.NN.Cone

variable (X : AV)

def lin (r : X.ι → ℂ) : MvPolynomial X.ι ℂ :=
  ∑ i, C (r i) * MvPolynomial.X i

lemma lin_hom (r : X.ι → ℂ) : (lin X r).IsHomogeneous 1 :=
  (homogeneousSubmodule _ _ _).sum_mem fun _ _ => (isHomogeneous_X ..).C_mul _

lemma lin_eval (r v : X.ι → ℂ) : (lin X r).eval v = r ⬝ᵥ v := by
  simp [lin, dotProduct]

private def row (r : X.ι → ℚ) (i : X.ι) : ℂ := r i

private lemma choose_row (s : Set (X.ι → ℂ)) (hs : s.Finite) :
    ∃ r, ∀ v ∈ s, v ≠ 0 → row X r ⬝ᵥ v ≠ 0 := by
  have : Finite s := hs
  let f (v : X.ι → ℂ) : (X.ι → ℚ) →ₗ[ℚ] ℂ := {
    toFun := fun r => row X r ⬝ᵥ v
    map_add' := by simp [row, dotProduct, add_mul, Finset.sum_add_distrib]
    map_smul' := by simp [row, dotProduct, mul_assoc, Rat.smul_def, Finset.mul_sum] }
  let k (v : {v : s // v.val ≠ 0}) := LinearMap.ker (f v.val.val)
  have hk (v) : k v ≠ ⊤ := by
    intro h
    apply v.property
    funext i
    have : Pi.single i 1 ∈ k v := h.symm ▸ Submodule.mem_top
    change row X (Pi.single i 1) ⬝ᵥ v.val.val = 0 at this
    simpa [row, dotProduct, Pi.single_apply, apply_ite (fun a : ℚ => (a : ℂ)), ite_mul] using this
  obtain ⟨r, hr⟩ := Submodule.exists_forall_notMem_of_forall_ne_top k hk
  exact ⟨r, fun v hv hv' => hr ⟨⟨v, hv⟩, hv'⟩⟩

private lemma choose_rows (n : ℕ) (T : Submodule ℂ (X.ι → ℂ)) (ht : finrank ℂ T ≤ n)
    (I : Ideal (R X)) :
    ∃ r : Fin n → X.ι → ℚ,
      (∀ v ∈ T, (∀ i, row X (r i) ⬝ᵥ v = 0) → v = 0) ∧
      ∀ x (p : Ideal (R X)), p.IsPrime → p ≤ m (Inf.liftComplex X.toPV x) → I ≤ p →
        (∀ i, mk X (lin X (row X (r i))) ∈ p) →
        ∃ q : Ideal (R X), q.IsPrime ∧ I ≤ q ∧ q ≤ p ∧ q.height + n ≤ p.height := by
  induction n generalizing T I with
  | zero =>
    rw [Nat.le_zero, Submodule.finrank_eq_zero] at ht
    subst T
    exact ⟨0, fun _ h _ => h, fun _ p hp _ h _ => ⟨p, hp, h, le_rfl, by simp⟩⟩
  | succ n ih =>
    let s := {p ∈ I.minimalPrimes | ∃ x, p ≤ m (Inf.liftComplex X.toPV x)}
    have hs : s.Finite := (I.finite_minimalPrimes_of_isNoetherianRing _).sep _
    choose y hy using fun p : s => p.property.2
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ T, T ≠ ⊥ → v ≠ 0 := by
      by_cases h : T = ⊥
      · exact ⟨0, T.zero_mem, fun h' => (h' h).elim⟩
      · obtain ⟨v, h₁, h₂⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
        exact ⟨v, h₁, fun _ => h₂⟩
    have : Finite s := hs
    obtain ⟨a, ha⟩ := choose_row X (insert v (Set.range (X.coord ∘ y)))
      ((Set.finite_range _).insert _)
    let f : (X.ι → ℂ) →ₗ[ℂ] ℂ := {
      toFun := (row X a ⬝ᵥ ·)
      map_add' := dotProduct_add _
      map_smul' := fun _ _ => dotProduct_smul .. }
    have ht' : finrank ℂ ↥(T ⊓ LinearMap.ker f) ≤ n := by
      by_cases h : T = ⊥
      · have : T ⊓ LinearMap.ker f = ⊥ := bot_unique (inf_le_left.trans h.le)
        rw [Submodule.finrank_eq_zero.mpr this]
        exact Nat.zero_le _
      · apply Nat.le_of_lt_succ
        refine lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt ⟨inf_le_left, ?_⟩) ht
        exact fun e => ha v (Set.mem_insert ..) (hv' h) (e hv).2
    let b := mk X (lin X (row X a))
    obtain ⟨r, hsep, hp⟩ := ih _ ht' (I ⊔ Ideal.span {b})
    refine ⟨Fin.cons a r, fun w hw h => hsep w ⟨hw, ?_⟩ (fun i => ?_), ?_⟩
    · exact h 0
    · simpa using h i.succ
    intro x p hp' hpx hIp h
    have hb : b ∈ p := h 0
    obtain ⟨q, hq, hIq, hqp, hle⟩ := hp x p hp' hpx
      (sup_le hIp ((Ideal.span_singleton_le_iff_mem _).mpr hb)) (fun i => by simpa using h i.succ)
    obtain ⟨q', hq', hqq⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hIq)
    have := hq'.1.1
    refine ⟨q', this, hq'.1.2, hqq.trans hqp, ?_⟩
    rw [Nat.cast_succ, add_comm _ (1 : ℕ∞), ← add_assoc]
    refine le_trans (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime
      ⟨hqq, fun hqq' => ?_⟩) _) hle
    let z : s := ⟨q', hq', x, hqq.trans (hqp.trans hpx)⟩
    apply ha (X.coord (y z)) (Set.mem_insert_of_mem _ (show _ ∈ Set.range (X.coord ∘ y) from ⟨z, rfl⟩))
    · intro hz
      simpa using congrFun hz (X.lead (y z))
    · rw [← lin_eval, ← point_eval]
      exact hy z (hqq' ((Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans hIq)))

lemma select [SmoothKit] :
    ∃ p : Params X, (∀ F : Amb, X.Defined F → p.Defined F) ∧
      ∀ x, X.coord x X.den = 0 → ∃ i, p.mat i ⬝ᵥ X.coord x ≠ 0 := by
  let f := (MvPolynomial.X X.den : MvPolynomial X.ι ℂ)
  have hf : f.IsHomogeneous 1 := isHomogeneous_X ..
  have hne : X.ev f ≠ 0 := by
    intro h
    have := congrFun h 0
    rw [PVX.ev_apply X.toPV] at this
    simp [f, coord_zero_den] at this
  obtain ⟨r, hs, hp⟩ := choose_rows X X.g (AV.tangent X.toPV 0 X.den) le_rfl (Ideal.span {mk X f})
  let mat i := row X (r i) - Pi.single X.den (row X (r i) ⬝ᵥ X.coord 0)
  have hm i (v : X.ι → ℂ) (hv : v X.den = 0) : mat i ⬝ᵥ v = row X (r i) ⬝ᵥ v := by
    simp [mat, sub_dotProduct, hv]
  let p : Params X := {
    mat := mat
    center := fun i => show mat i ⬝ᵥ X.coord 0 = 0 by simp [mat, sub_dotProduct, coord_zero_den]
    sep := fun v hv h => hs v hv fun i => (hm i v hv.1).symm.trans (h i) }
  refine ⟨p, ?_, ?_⟩
  · intro F hF i j
    change mat i j ∈ F
    refine F.sub_mem (F.algebraMap_mem (r i j)) ?_
    rw [Pi.single_apply]
    split
    · exact sum_mem fun k _ => F.mul_mem (F.algebraMap_mem (r i k)) (AVH.defined_rat_zero hF k)
    · exact F.zero_mem
  intro x hx
  by_contra! h
  obtain ⟨q, hq, hlt, hh⟩ := exists_lt (Inf.liftComplex X.toPV x)
  have hfq : mk X f ∈ q := by
    apply hh hf
    change eval _ _ = 0
    rwa [point_eval, eval_X]
  have hiq i : mk X (lin X (row X (r i))) ∈ q := by
    apply hh (lin_hom ..)
    change eval _ _ = 0
    rw [point_eval, lin_eval, ← hm _ _ hx]
    exact h i
  obtain ⟨q', _, hq', _, hle⟩ :=
    hp x q hq hlt.le ((Ideal.span_singleton_le_iff_mem _).mpr hfq) hiq
  have hl := one_le_height hf hne ((Ideal.span_singleton_le_iff_mem _).mp hq')
  have : (1 : ℕ∞) + X.g + 1 ≤ X.g + 1 :=
    (add_le_add_left ((add_le_add_left hl _).trans hle) _).trans
      ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans (point_height x))
  have : 1 + X.g + 1 ≤ X.g + 1 := by exact_mod_cast this
  omega

end SAV.NN.Cone
end

/-! ### OAI.NumberTheory.ShaAV.NN.Detect -/

/-!
# Expansion at a regular point is injective on forms

Successively setting variables to zero produces a chain of primes.
-/

section

open MvPolynomial

namespace SAV.NN.Cone

variable [SmoothKit] {X : AV}

lemma height_add_card {σ : Type} (s : Finset σ) (ξ : Arc X.toPV σ)
    (h : ∀ i ∈ s, ∃ a u, IsUnit u ∧ eval ξ a = u * MvPowerSeries.X i) :
    (m ξ).height + s.card ≤ X.g + 1 := by
  classical
  induction s using Finset.induction_on generalizing ξ with
  | empty => simpa using height_le ξ
  | @insert i s hi ih =>
    let φ := MvPowerSeries.rescaleAlgHom fun j => if j = i then 0 else (1 : ℂ)
    have hφ j : φ (MvPowerSeries.X j) = if j = i then 0 else MvPowerSeries.X j := by
      unfold φ
      rw [MvPowerSeries.rescaleAlgHom, MvPowerSeries.substAlgHom_X]
      change (if j = i then 0 else (1 : ℂ)) • MvPowerSeries.X (R := ℂ) j = _
      split <;> simp
    have he a : eval (ξ.map φ) a = φ (eval ξ a) := by
      obtain ⟨f, rfl⟩ := mk_surjective a
      rw [eval_mk, eval_mk, comp_aeval_apply]
      rfl
    have hlt : m ξ < m (ξ.map φ) := by
      constructor
      · intro b (hb : eval ξ b = 0)
        change eval _ _ = 0
        rw [he, hb, map_zero]
      · intro hl
        obtain ⟨a, u, hu, ha⟩ := h i (by simp)
        have : eval (ξ.map φ) a = 0 := by rw [he, ha, map_mul, hφ, if_pos rfl, mul_zero]
        have : eval ξ a = 0 := hl this
        exact mul_ne_zero hu.ne_zero (nonZeroDivisors.ne_zero MvPowerSeries.X_mem_nonzeroDivisors)
          (ha.symm.trans this)
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℕ∞),
      ← add_assoc]
    have := NoZeroDivisors.to_isDomain (MvPowerSeries σ ℂ)
    apply le_trans (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime hlt) _)
    apply ih
    intro j hj
    obtain ⟨a, u, hu, ha⟩ := h j (by simp [hj])
    exact ⟨a, φ u, hu.map φ, by rw [he, ha, map_mul, hφ, if_neg (ne_of_mem_of_not_mem hj hi)]⟩

lemma arc_height (p : Params X) {x : X.pts} (hx : p.Reg x) : (m (p.arc x)).height ≤ 1 := by
  have h := height_add_card Finset.univ (p.arc x)
  rw [Finset.card_univ, Fintype.card_fin, add_comm _ (1 : ℕ∞)] at h
  apply (ENat.add_le_add_iff_right (by simp : (X.g : ℕ∞) ≠ ⊤)).mp
  apply h
  intro i _
  let u := (p.arc x).coord X.den
  have hu : IsUnit u := (p.arc x).unit_coord (by rw [p.arc_base]; exact hx.1)
  refine ⟨mk X ((∑ j, C (p.mat i j) * MvPolynomial.X j) -
    MvPolynomial.X X.den * C (p.eval x i)), u, hu, ?_⟩
  rw [eval_mk, map_sub, map_mul, aeval_X, aeval_C, MvPowerSeries.algebraMap_apply,
    Algebra.algebraMap_self_apply, map_sum, sub_eq_iff_eq_add, ← mul_add, ← p.evalInf_arc hx,
    Params.evalInf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_C, aeval_X, Inf.aff, mul_left_comm, mul_left_comm u,
    Ring.mul_inverse_cancel _ hu, mul_one]

lemma detect (p : Params X) {x : X.pts} (hx : p.Reg x)
    {d : ℕ} {f : MvPolynomial X.ι ℂ} (hf : f.IsHomogeneous d)
    (h : aeval (p.arc x).coord f = 0) : X.ev f = 0 := by
  by_contra hne
  have := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin X.g) ℂ)
  obtain ⟨q, _, hq, hh⟩ := exists_lt (p.arc x)
  have hl := one_le_height hf hne (hh hf ((mk_mem _).mpr h))
  have : (1 : ℕ∞) + 1 ≤ 1 :=
    (add_le_add_left hl _).trans
      ((Ideal.height_add_one_le_of_lt_of_isPrime hq).trans (arc_height p hx))
  exact absurd this (by norm_num)

end SAV.NN.Cone
end

/-! ### OAI.NumberTheory.ShaAV.AG.CI.Trace -/

/-!
# Stable diagonal determinant

An elementary residue-style calculation used for a linear degree bound.
Over a commutative ring let `x` be a tuple of elements, `X` formal variables.
Write `Xᵢ^(n+1)` as a matrix times `(Xⱼ - xⱼ)`. The determinant, modulo the
ideal `(Xᵢ^(n+1))`, kills each `Xⱼ - xⱼ`; and its coefficient at multi-index
`(n,...,n)` is a unit.
-/

section

namespace SAV.CI

open MvPolynomial Matrix

variable {σ R : Type*} [Fintype σ] [CommRing R]

/-- Constant multi-index. -/
def box (n : ℕ) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => n)

lemma box_apply (n : ℕ) (i : σ) : box n i = n := by simp [box]

lemma degree_box (n : ℕ) : (box n : σ →₀ ℕ).degree = Fintype.card σ * n := by
  simp [Finsupp.degree_eq_sum, box_apply]

omit [Fintype σ] in
private lemma coeff_pow_mul_eq_zero {d : σ →₀ ℕ} {i : σ} {a : ℕ}
    (h : d i < a) (p : MvPolynomial σ R) : (X i ^ a * p).coeff d = 0 := by
  classical
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  split
  · rename_i hle
    have := hle i
    simp only [Finsupp.single_eq_same] at this
    exact False.elim (not_le.mpr h this)
  · rfl

variable [DecidableEq σ]

lemma adj_mul_expand (M : Matrix σ σ R) (v : σ → R) (i : σ) :
    v i * M.det = ∑ j, (M j ⬝ᵥ v) * M.adjugate i j := by
  have h := mulVec_mulVec v M.adjugate M
  rw [adjugate_mul, smul_mulVec, one_mulVec] at h
  have hii := congrFun h.symm i
  rw [Pi.smul_apply, smul_eq_mul] at hii
  rw [mul_comm, hii]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma coeff_box_update {n : ℕ} {M : Matrix σ σ (MvPolynomial σ R)}
    (hM : ∀ i, M i ⬝ᵥ X = X i ^ (n + 1)) (i : σ) {v : σ → MvPolynomial σ R}
    (hv : v ⬝ᵥ X = X i ^ (n + 1)) :
    (M.updateRow i v).det.coeff (box n) = M.det.coeff (box n) := by
  rw [← sub_add_cancel v (M i), det_updateRow_add, updateRow_eq_self, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  suffices (M.updateRow i (v - M i)).det.coeff (box n) = 0 by rw [this, zero_add]
  rw [← coeff_X_mul _ i, adj_mul_expand, coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : j = i
  · subst j
    rw [updateRow_self, sub_dotProduct, hM, hv, sub_self, zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · rw [updateRow_ne h, hM]
    exact coeff_pow_mul_eq_zero (by simp [box_apply, h]) _

private lemma coeff_box_same {n : ℕ} {D : Matrix σ σ (MvPolynomial σ R)}
    (hD : ∀ i, D i ⬝ᵥ X = X i ^ (n + 1)) (s : Finset σ)
    {M : Matrix σ σ (MvPolynomial σ R)}
    (hM : ∀ i, M i ⬝ᵥ X = X i ^ (n + 1)) (he : ∀ i ∉ s, M i = D i) :
    M.det.coeff (box n) = D.det.coeff (box n) := by
  induction s using Finset.induction_on generalizing M with
  | empty =>
    rw [show M = D from Matrix.ext fun i _ => congrFun (he i (by simp)) _]
  | @insert i s _ ih =>
    rw [← coeff_box_update hM i (hD i)]
    apply ih
    · intro j
      by_cases h : j = i
      · rw [h, updateRow_self, hD]
      · rw [updateRow_ne h, hM]
    · intro j hj
      by_cases h : j = i
      · rw [h, updateRow_self]
      · rw [updateRow_ne h, he j (by simp [h, hj])]

/-- Transformation identity at the origin. -/
lemma coeff_box_eq_one {n : ℕ} {M : Matrix σ σ (MvPolynomial σ R)}
    (hM : ∀ i, M i ⬝ᵥ X = X i ^ (n + 1)) : M.det.coeff (box n) = 1 := by
  let D : Matrix σ σ (MvPolynomial σ R) := diagonal (fun i => X i ^ n)
  have hD (i) : D i ⬝ᵥ X = X i ^ (n + 1) := by
    simp [D, dotProduct, diagonal_apply, pow_succ]
  have e : D.det = monomial (box n) 1 := by
    simp [D, monomial_eq, Finsupp.prod_fintype, box_apply]
  rw [coeff_box_same hD Finset.univ hM (by simp), e]
  simp

lemma coeff_box_isUnit {n : ℕ} {M : Matrix σ σ (MvPolynomial σ R)} {x : σ → R}
    (hM : ∀ i, M i ⬝ᵥ (X - C ∘ x) = X i ^ (n + 1)) : IsUnit (M.det.coeff (box n)) := by
  rw [← Ideal.span_singleton_eq_top]
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
  have hx0 (i) : x i ^ (n + 1) = 0 := by
    have hi := congrArg (eval x) (hM i)
    simpa [dotProduct] using hi.symm
  let f := Ideal.Quotient.mk m
  have hx (i) : f (x i) = 0 := by
    have hxi := congrArg f (hx0 i)
    rw [map_pow, map_zero] at hxi
    by_contra hi
    exact pow_ne_zero _ hi hxi
  have hc : f (M.det.coeff (box n)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span rfl))
  rw [← coeff_map, RingHom.map_det] at hc
  have hh : ∀ i, (MvPolynomial.map f).mapMatrix M i ⬝ᵥ X = X i ^ (n + 1) := by
    intro i
    have hi := congrArg (MvPolynomial.map f) (hM i)
    have e : (MvPolynomial.map f) ∘ (X - C ∘ x) = X := by
      ext i : 1
      simp [hx]
    rw [RingHom.map_dotProduct, e, map_pow, map_X] at hi
    exact hi
  rw [coeff_box_eq_one hh] at hc
  exact one_ne_zero hc

/-- Coefficient extraction against the determinant computes evaluation up to
one unit independent of the polynomial. -/
lemma coeff_mul_det {n : ℕ} {M : Matrix σ σ (MvPolynomial σ R)} {x : σ → R}
    (hM : ∀ i, M i ⬝ᵥ (X - C ∘ x) = X i ^ (n + 1)) (p : MvPolynomial σ R) :
    (p * M.det).coeff (box n) = eval x p * M.det.coeff (box n) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [coeff_C_mul, eval_C]
  | add p q hp hq => rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, eval_add, add_mul]
  | mul_X p i hp =>
    have h : (((X - C ∘ x : σ → MvPolynomial σ R) i * M.det) * p).coeff (box n) = 0 := by
      rw [adj_mul_expand, Finset.sum_mul, coeff_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hM, mul_assoc]
      exact coeff_pow_mul_eq_zero (by simp [box_apply]) _
    change (((X i - C (x i)) * M.det) * p).coeff (box n) = 0 at h
    rw [mul_assoc, mul_comm M.det p, sub_mul, coeff_sub, coeff_C_mul, hp, sub_eq_zero] at h
    rw [mul_comm p (X i), mul_assoc, h, eval_mul, eval_X, mul_assoc]

private lemma det_mem (I : Ideal R) (M : Matrix σ σ R) (h : ∀ i j, M i j ∈ I) :
    M.det ∈ I ^ Fintype.card σ := by
  rw [det_apply']
  refine Ideal.sum_mem _ fun τ _ => ?_
  have hh : ∏ i, M (τ i) i ∈ I ^ Fintype.card σ := by
    simpa using Ideal.prod_mem_prod (fun i (_ : i ∈ Finset.univ) => h (τ i) i)
  exact Ideal.mul_mem_left _ _ hh

lemma eval_eq_zero {n d m : ℕ} {M : Matrix σ σ (MvPolynomial σ R)} {x : σ → R}
    (hM : ∀ i, M i ⬝ᵥ (X - C ∘ x) = X i ^ (n + 1))
    (hd : ∀ i j, M i j ∈ idealOfVars σ R ^ d)
    (hm : Fintype.card σ * n < m + d * Fintype.card σ)
    {p : MvPolynomial σ R} (hp : p ∈ idealOfVars σ R ^ m) :
    eval x p = 0 := by
  have hmem := Ideal.mul_mem_mul hp (det_mem _ M hd)
  rw [← pow_mul, ← pow_add] at hmem
  have hh := (mem_pow_idealOfVars_iff' _ _).mp hmem (box n) (by rwa [degree_box])
  rw [coeff_mul_det hM] at hh
  exact (coeff_box_isUnit hM).mul_left_eq_zero.mp hh

end SAV.CI
end

/-! ### OAI.NumberTheory.ShaAV.AG.CI.Macaulay -/

/-!
# Macaulay-type homogeneous bound

Here the crude linear-in-degree estimate suffices (we use the maximum of
the degrees rather than the individual ones). There is no dependence on
the number of generators. This will give spanning and interpolation
statements in high degree without needing to compute cohomology.

We give an elementary proof via diagonal determinants. Let homogeneous
generators in `k[Y]` of degrees at most `D` cut out at most the origin. They
generate `Yᵢ^(n+1)` for some large `n`, with homogeneous coefficients of
degrees at least `n+1-D`. Extend coefficients to the quotient ring by
the ideal and denote the universal point there by `x`. Each of the
generators is a combination of `(Yⱼ - xⱼ)`. Thus the column of the
`Yᵢ^(n+1)` is the product of a matrix (entries vanishing to order at
least `n+1-D`) with this difference column. In high degrees evaluation
at `x` vanishes by extracting coefficients against the determinant
(`eval_eq_zero`).
-/

section

namespace SAV.CI

open MvPolynomial

variable {σ ι R k : Type*} [CommRing R] [Field k]


/-- Use homogeneous generators of an ideal in a fixed degree. -/
lemma hom_induction {f : ι → MvPolynomial σ R} {d : ι → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) {m : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous m) (hm : p ∈ Ideal.span (Set.range f))
    {P : MvPolynomial σ R → Prop}
    (h0 : P 0) (hadd : ∀ p q, P p → P q → P (p + q))
    (hterm : ∀ i n q, n + d i = m → q.IsHomogeneous n → P (q * f i)) : P p := by
  suffices aux : ∀ q, P (homogeneousComponent m (q * p)) by
    simpa [homogeneousComponent_eq_self hp] using aux 1
  clear hp
  change p ∈ Submodule.span _ _ at hm
  induction hm using Submodule.span_induction with
  | mem p h =>
    obtain ⟨i, rfl⟩ := h
    intro q
    induction q using MvPolynomial.induction_on' with
    | add q r a b =>
      rw [add_mul, map_add]
      exact hadd _ _ a b
    | monomial s r =>
      have h := isHomogeneous_monomial r (show s.degree = _ from rfl)
      rw [homogeneousComponent_of_mem (h.mul (hf i))]
      split
      · exact hterm i _ _ (Eq.symm ‹_›) h
      · exact h0
  | zero => intro q; simpa using h0
  | add _ _ _ _ a b =>
    intro q
    rw [mul_add, map_add]
    exact hadd _ _ (a q) (b q)
  | smul r x _ hx =>
    intro q
    rw [smul_eq_mul, ← mul_assoc]
    exact hx _

variable [Fintype σ]

omit [Fintype σ] in
lemma mem_order {p : MvPolynomial σ R} {m n : ℕ}
    (hp : p.IsHomogeneous m) (h : n ≤ m) : p ∈ idealOfVars σ R ^ n := by
  rw [mem_pow_idealOfVars_iff']
  exact fun _ hs => hp.coeff_eq_zero (hs.trans_le h).ne

lemma eval_zero_decomp {x : σ → R} {p : MvPolynomial σ R} (h : eval x p = 0) :
    ∃ v : σ → MvPolynomial σ R, v ⬝ᵥ (X - C ∘ x) = p := by
  let I : Ideal (MvPolynomial σ R) := Ideal.span (Set.range (X - C ∘ x))
  suffices hp : p ∈ I from (Submodule.mem_span_range_iff_exists_fun _).mp hp
  let q := Ideal.Quotient.mk I
  have he : q = q.comp (C.comp (eval x)) := by
    ext
    · simp
    · rw [RingHom.comp_apply, RingHom.comp_apply, eval_X, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_,rfl⟩)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  rw [he, RingHom.comp_apply, RingHom.comp_apply, h, map_zero, map_zero]

private lemma row {A : Type*} [CommRing A]
    {f : ι → MvPolynomial σ R} {d : ι → ℕ} {D : ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, d i ≤ D)
    (g : R →+* A) (x : σ → A) (hx : ∀ i, eval x (map g (f i)) = 0)
    {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n)
    (hm : p ∈ Ideal.span (Set.range f)) :
    ∃ v : σ → MvPolynomial σ A, v ⬝ᵥ (X - C ∘ x) = map g p ∧
      ∀ i, v i ∈ idealOfVars σ A ^ (n - D) := by
  refine hom_induction (P := fun q => ∃ v : σ → MvPolynomial σ A, v ⬝ᵥ (X - C ∘ x) = map g q ∧ ∀ i, v i ∈ idealOfVars σ A ^ (n - D)) hf hp hm ⟨0, by simp, fun _ => zero_mem _⟩ ?_ ?_
  · rintro _ _ ⟨v, hv, h⟩ ⟨w, hw, h'⟩
    refine ⟨v+w, by rw [add_dotProduct, hv, hw, map_add], fun i => ?_⟩
    exact add_mem (h i) (h' i)
  · intro j m q he hq
    obtain ⟨v, hv⟩ := eval_zero_decomp (hx j)
    refine ⟨map g q • v, by rw [smul_dotProduct, hv, smul_eq_mul, map_mul], fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (mem_order (hq.map _) (by have := hd j; omega))

/-- Homogeneous ideal generation above a linear bound. -/
lemma macaulay_mem_of_pow {f : ι → MvPolynomial σ R} {d : ι → ℕ} {D n m : ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, d i ≤ D)
    (hz : ∀ i : σ, X i ^ (n + 1) ∈ Ideal.span (Set.range f))
    (hm : Fintype.card σ * (D - 1) < m)
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous m) :
    p ∈ Ideal.span (Set.range f) := by
  classical
  let q := Ideal.Quotient.mk (Ideal.span (Set.range f))
  let g := q.comp C
  let x := q ∘ X
  have he (u) : eval x (map g u) = q u := by
    induction u using MvPolynomial.induction_on with
    | C r => simp [g]
    | add _ _ a b => rw [map_add, eval_add, a, b, map_add]
    | mul_X _ i a => rw [map_mul, map_X, eval_mul, a, eval_X, map_mul]; rfl
  have hx (j) : eval x (map g (f j)) = 0 := by
    rw [he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_,rfl⟩)
  choose M hM hdeg using fun i => row hf hd g x hx (isHomogeneous_X_pow _ _) (hz i)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  rw [← he]
  refine eval_eq_zero (n := n) (M := Matrix.of M) (fun i => ?_) hdeg ?_
    (mem_order (hp.map _) le_rfl)
  · have hi := hM i
    rw [map_pow, map_X] at hi
    exact hi
  · have h : n ≤ D - 1 + (n + 1 - D) := by omega
    have hh := Nat.mul_le_mul_left (Fintype.card σ) h
    rw [mul_add, mul_comm _ (_ + 1 - _)] at hh
    omega

variable [IsAlgClosed k]

lemma macaulay_mem {f : ι → MvPolynomial σ k} {d : ι → ℕ} {D m : ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, d i ≤ D)
    (hz : ∀ x, (∀ i, eval x (f i) = 0) → x = 0)
    (hm : Fintype.card σ * (D - 1) < m)
    {p : MvPolynomial σ k} (hp : p.IsHomogeneous m) :
    p ∈ Ideal.span (Set.range f) := by
  have hv (i : σ) : ∃ n : ℕ, X i ^ n ∈ Ideal.span (Set.range f) := by
    rw [← Ideal.mem_radical_iff, ← vanishingIdeal_zeroLocus_eq_radical (K := k),
      mem_vanishingIdeal_iff]
    intro x hx
    rw [aeval_X]
    have he : x = 0 := hz x fun j => by
      rw [← aeval_eq_eval]
      exact mem_zeroLocus_iff.mp hx _ (Ideal.subset_span ⟨_,rfl⟩)
    simp [he]
  choose r hr using hv
  refine macaulay_mem_of_pow (n := Finset.univ.sup r) hf hd (fun i => ?_) hm hp
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le
    ((Finset.le_sup (f := r) (Finset.mem_univ i)).trans (Nat.le_add_right _ 1))
  rw [ha, pow_add]
  exact Ideal.mul_mem_right _ _ (hr i)

/-- Linear degree bound for empty projective zero locus, in linear span form. -/
lemma macaulay {f : ι → MvPolynomial σ k} {d : ι → ℕ} {D m : ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, d i ≤ D)
    (hz : ∀ x, (∀ i, eval x (f i) = 0) → x = 0)
    (hm : Fintype.card σ * D < m) :
    homogeneousSubmodule σ k m ≤ Submodule.span k
      {p | ∃ (i : ι) (q : MvPolynomial σ k), q.IsHomogeneous (m - d i) ∧ q * f i = p} := by
  intro p hp
  have hb : Fintype.card σ * (D - 1) < m :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hm
  refine hom_induction hf hp (macaulay_mem hf hd hz hb hp)
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) ?_
  intro i n q hn hq
  exact Submodule.subset_span ⟨i, q, (by rwa [← hn, Nat.add_sub_cancel]), rfl⟩

end SAV.CI
end

end Conjectures.Bsd.ShaAvNnV1
