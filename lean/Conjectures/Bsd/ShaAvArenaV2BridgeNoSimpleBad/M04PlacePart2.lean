import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M03TwistAndGreen
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
Mechanically bundled verbatim port of:
  - OAI.NumberTheory.RankCircuits.Place.Trace
  - OAI.NumberTheory.RankCircuits.Place.Product
  - OAI.NumberTheory.RankCircuits.Place.Divisor
  - OAI.NumberTheory.RankCircuits.Analytic.Hartley
  - OAI.NumberTheory.RankCircuits.Place.API
  - OAI.NumberTheory.RankCircuits.Place.Lattice

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1

open Conjectures.Bsd.ShaAvCoarseV1 Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

omit [NumberField K] in
lemma place_arch_abs (σ : Arch K) (x : K) : (Place.arch σ).abs x = ‖σ x‖ := rfl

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
    psum f = ((∑ σ, f (.arch σ)) + ∑ v ∈ s, f (.fin v)) / Module.finrank ℚ K := by
  let a : Arch K ↪ Place K := ⟨_, fun _ _ => Place.arch.inj⟩
  let b : FinPlace K ↪ Place K := ⟨_, fun _ _ => Place.fin.inj⟩
  have hd : Disjoint (Finset.univ.map a) (s.map b) := by
    simp [Finset.disjoint_left, a, b]
  rw [psum, finsum_eq_sum_of_support_subset f (s := Finset.disjUnion _ _ hd),
    Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  · rfl
  · rintro (σ | v) h
    · exact Finset.mem_disjUnion.mpr (.inl (Finset.mem_map.mpr ⟨σ, Finset.mem_univ _, rfl⟩))
    · have hv : v ∈ s := by_contradiction fun h' => h (hf v h')
      exact Finset.mem_disjUnion.mpr (.inr (Finset.mem_map.mpr ⟨v, hv, rfl⟩))

lemma psum_finite {f : Place K → ℝ} (s : Finset Nat.Primes)
    (hf : ∀ p, p ∉ s → ∀ v, f (.fin ⟨p, v⟩) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ p ∈ s, ∑ v, f (.fin ⟨p, v⟩)) / Module.finrank ℚ K := by
  have h := psum_finite_basic (finPlaces K s) (fun v hv => hf _ (by simpa [mem_finPlaces] using hv) _)
  rw [h]
  congr 2
  rw [finPlaces, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact Finset.sum_congr (by ext v; simp) fun _ _ => rfl

lemma clear_p (x : K)
    (hx : ∀ v : FinEmb K p, letI : Fact p.val.Prime := ⟨p.property⟩; ‖v x‖ ≤ 1) :
    ∃ z : ℤ, (letI : Fact p.val.Prime := ⟨p.property⟩; ‖(z : Cp p)‖ = 1) ∧
      IsIntegral ℤ (z * x) := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨z, hz, _, hh⟩ := clear_outside {p} x (fun _ => 1) (by simp)
  have hu := hz p (by simp)
  refine ⟨z, hu, integral_of_fin fun q w => ?_⟩
  haveI : Fact q.val.Prime := ⟨q.property⟩
  by_cases h : q = p
  · subst q; simpa [norm_mul, hu] using hx w
  · exact hh ⟨q, w⟩ (by simpa)

lemma weak_fin (b : FinPlace K → K)
    (hb : ∀ v w : FinPlace K, finPlaceAv v = finPlaceAv w → b v = b w)
    (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v)
    (hc : ∀ᶠ v in cofinite, b v = 0 ∧ r v = 1) :
    ∃ x, ∀ v, finPlaceAv v (x - b v) ≤ r v := by
  obtain ⟨s, hs⟩ := out_finset ((cofinite_finPlace _).mp hc)
  obtain ⟨x, h, h'⟩ := weak_finite s b (fun v w _ _ => hb v w) r hr
  refine ⟨x, fun v => ?_⟩
  by_cases hv : v.1 ∈ s
  · exact (h v hv).le
  · have hv' : b v = 0 ∧ r v = 1 := hs _ hv _
    simpa [hv'.1, hv'.2] using h' v hv

def ht (x : K) : ℝ := psum (fun v => Real.posLog (v.abs x))

end Conjectures.Bsd.ShaAvBridgeV1

namespace Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

def frobeniusAt {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} (v : FinEmb K p) :
    Gal(K/ℚ) :=
  Classical.epsilon (IsFrobenius v)

end Conjectures.Bsd.ShaAvBridgeV1.RC

/-! ## Source: OAI.NumberTheory.RankCircuits.Place.Trace -/

namespace Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

namespace PadTrace

abbrev Index (K : Type*) [Field K] [NumberField K] := Free.ChooseBasisIndex ℤ (𝓞 K)

/-- Determinant of the pairing between integral basis and any test tuple. -/
lemma cross (y : Index K → K) :
    (Matrix.of fun i j => Algebra.traceForm ℚ K (integralBasis K i) (y j)).det =
      discr K * ((integralBasis K).toMatrix y).det := by
  rw [coe_discr, Algebra.discr, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Algebra.traceMatrix_apply, Basis.toMatrix_apply]
  conv => lhs; rw [← (integralBasis K).sum_repr (y j)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma coord_int_le (p : Nat.Primes) (x : 𝓞 K) (i : Index K) :
    ‖((integralBasis K).repr x i : Cp p)‖ ≤ 1 := by
  change ‖((integralBasis K).repr (algebraMap _ _ x) i : Cp p)‖ ≤ 1
  rw [integralBasis_repr_apply, eq_intCast, Rat.cast_intCast]
  exact cp_norm_int_le_one ..


lemma coord_le {x : K} (hx : ∀ v : FinEmb K p, ‖v x‖ ≤ 1) (i : Index K) :
    ‖((integralBasis K).repr x i : Cp p)‖ ≤ 1 := by
  obtain ⟨z,hz,h⟩ := clear_p _ hx
  have h' : ‖((integralBasis K).repr (z * x) i : Cp p)‖ ≤ 1 := coord_int_le p ⟨_,h⟩ i
  rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, Rat.cast_mul,
    Rat.cast_intCast, norm_mul, hz, one_mul] at h'
  exact h'

lemma det_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ)
    (h : ∀ i j, ‖(M i j : Cp p)‖ ≤ 1) : ‖(M.det : Cp p)‖ ≤ 1 := by
  let N := Matrix.of fun i j => (⟨_,h i j⟩ : cpInt p)
  change ‖Rat.castHom (Cp p) M.det‖ ≤ 1
  rw [RingHom.map_det]
  change ‖((algebraMap (cpInt p) (Cp p)).mapMatrix N).det‖ ≤ 1
  rw [← RingHom.map_det]
  exact N.det.prop

def IsDual (p : Nat.Primes) (y : K) : Prop :=
  ∀ x : 𝓞 K, ‖(Algebra.trace ℚ K (x * y) : Cp p)‖ ≤ 1


lemma dual_norm {y : K} (h : IsDual p y) :
    ‖(discr K : Cp p)‖ * ‖(Algebra.norm ℚ y : Cp p)‖ ≤ 1 := by
  let b := integralBasis K
  let z i := y * b i
  have hm : b.toMatrix z = Algebra.leftMulMatrix b y := by
    ext; rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]; rfl
  rw [← norm_mul, ← Rat.cast_intCast, ← Rat.cast_mul, Algebra.norm_eq_matrix_det b,
    ← hm, ← cross]
  apply det_le
  intro i j
  rw [Matrix.of_apply, Algebra.traceForm_apply, show integralBasis K i * z j = b i * b j * y by
      dsimp [z,b]; ring]
  simp only [b, integralBasis_apply]
  exact h (RingOfIntegers.basis K i * RingOfIntegers.basis K j)

lemma basis_dual (p : Nat.Primes) (i : Index K) :
    IsDual p ((integralBasis K).traceDual i) := by
  intro x
  rw [← Algebra.traceForm_apply, ← Basis.traceDual_repr_apply, Basis.traceDual_traceDual]
  exact coord_int_le ..

lemma discr_lb (p : Nat.Primes) (a : ℚ)
    (h : ∀ y : K, IsDual p y → ∀ v : FinEmb K p, ‖v (a • y)‖ ≤ 1) :
    ‖(a : Cp p)‖ ^ finrank ℚ K ≤ ‖(discr K : Cp p)‖ := by
  let b := integralBasis K
  let y i := a • b.traceDual i
  have e := cross y
  have mat : (Matrix.of fun i j => Algebra.traceForm ℚ K (integralBasis K i) (y j)) = a • 1 := by
    ext i j
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply]
    unfold y b
    rw [map_smul, Algebra.traceForm_apply, Basis.trace_mul_traceDual]
  rw [mat, Matrix.det_smul, Matrix.det_one, mul_one, ← finrank_eq_card_basis b] at e
  rw [← norm_pow, ← Rat.cast_pow, e, Rat.cast_mul, Rat.cast_intCast, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact det_le _ fun i j => coord_le (h _ (basis_dual p j)) i

end PadTrace

end Conjectures.Bsd.ShaAvBridgeV1.RC


/-! ## Source: OAI.NumberTheory.RankCircuits.Place.Product -/

namespace Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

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
  have := hp (Rat.castHom (Cp p))
  rw [place_fin_abs] at this
  simpa using this

private lemma adel_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    adel (x*y) = adel x + adel y := by
  have h p : log ‖((x*y:ℚ):Cp p)‖ = log ‖(x:Cp p)‖ + log ‖(y:Cp p)‖ := by
    rw [Rat.cast_mul, norm_mul, log_mul] <;> simp [hx,hy]
  simp only [adel, h, finsum_add_distrib (cofinite_rat_log x) (cofinite_rat_log y)]
  rw [Rat.cast_mul, abs_mul, log_mul] <;> simp [hx,hy]
  ring

private lemma adel_nat (n : ℕ) : adel n = 0 := by
  induction n using Nat.recOnMul with
  | zero | one => simp [adel]
  | prime q hq =>
    simp only [adel, Rat.cast_natCast]
    rw [finsum_eq_single _ ⟨q,hq⟩]
    · haveI : Fact q.Prime := ⟨hq⟩
      rw [cp_norm_p (p:=⟨q,hq⟩)]
      simp
    · intro p hp
      haveI : Fact p.val.Prime := ⟨p.property⟩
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

lemma psum_log (x : K) : psum (fun v => log (v.abs x)) = 0 := by
  rw [psum_split (cofinite_log x)]
  -- Retain the two absolute-value rewrites so the kernel need not reduce p-adic norms.
  simp -implicitDefEqProofs only [place_arch_abs, place_fin_abs, sum_log_norm_embeddings]
  rw [Complex.norm_ratCast, rat_product_formula, zero_div]

lemma finsum_log (x : K) : ∑ᶠ v : Place K, log (v.abs x) = 0 := by
  simpa [psum, Module.finrank_pos.ne'] using psum_log x

end Conjectures.Bsd.ShaAvBridgeV1.RC


/-! ## Source: OAI.NumberTheory.RankCircuits.Place.Divisor -/

namespace Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Filter Real

/-- Radius data: allowed log-norms indexed by places. -/
structure Divisor (K : Type*) [Field K] where
  val : Place K → ℝ
  cofinite : ∀ᶠ v in cofinite, val v = 0
  consistent : ∀ {v w : Place K}, v.abs = w.abs → val v = val w
  realized : ∀ v : FinPlace K, ∃ x : K, ‖v.2 x‖ = exp (val (.fin v))

namespace Divisor

section
omit [NumberField K]

instance : CoeFun (Divisor K) fun _ => Place K → ℝ := ⟨val⟩

lemma injective : Function.Injective (α := Divisor K) val := by
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

lemma ext {a b : Divisor K} (h : ∀ v, a v = b v) : a = b :=
  injective (funext h)


instance : Zero (Divisor K) := ⟨{
  val := fun _ => 0
  cofinite := by simp
  consistent := by simp
  realized := fun _ => ⟨1, by simp⟩
}⟩

instance : Add (Divisor K) := ⟨fun a b => {
  val := fun v => a v + b v
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    obtain ⟨x,hx⟩ := a.realized v
    obtain ⟨y,hy⟩ := b.realized v
    exact ⟨x*y, by rw [map_mul, norm_mul, hx, hy, exp_add]⟩
}⟩

instance : Neg (Divisor K) := ⟨fun a => {
  val := fun v => -a v
  cofinite := by simpa using a.cofinite
  consistent := by intro _ _ h; rw [a.consistent h]
  realized := by
    intro v
    obtain ⟨x,hx⟩ := a.realized v
    exact ⟨x⁻¹, by rw [map_inv₀, norm_inv, hx, exp_neg]⟩
}⟩

variable (a b : Divisor K) (v : Place K)
lemma zero_apply : (0 : Divisor K) v = 0 := rfl
lemma add_apply : (a+b) v = a v + b v := rfl
lemma neg_apply : (-a) v = -a v := rfl

instance : AddCommGroup (Divisor K) :=
  { nsmul := nsmulRec
    zsmul := zsmulRec
    zero_add := fun a => Divisor.ext fun v => zero_add (a v), add_zero := fun a => Divisor.ext fun v => add_zero (a v)
    neg_add_cancel := fun a => Divisor.ext fun v => neg_add_cancel (a v), add_assoc := fun a b c => Divisor.ext fun v => add_assoc (a v) (b v) (c v)
    sub_eq_add_neg := fun a b => Divisor.ext fun v => sub_eq_add_neg (a v) (b v), add_comm := fun a b => Divisor.ext fun v => add_comm (a v) (b v) }

def eval (v : Place K) : Divisor K →+ ℝ where
  toFun a := a v
  map_zero' := rfl
  map_add' _ _ := rfl

lemma eval_apply : eval v a = a v := rfl

lemma sub_apply : (a-b) v = a v - b v := map_sub (eval v) a b
lemma nsmul_apply (n : ℕ) : (n • a) v = n • a v := map_nsmul (eval v) n a
lemma zsmul_apply (n : ℤ) : (n • a) v = n • a v := map_zsmul (eval v) n a
lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Divisor K) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := map_sum (eval v) f s

instance : LE (Divisor K) := ⟨fun a b => a.val ≤ b.val⟩
instance : LT (Divisor K) := ⟨fun a b => a.val < b.val⟩

instance : Max (Divisor K) := ⟨fun a b => {
  val := fun v => max (a v) (b v)
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    rcases max_choice (a (.fin v)) (b (.fin v)) with h|h
    · rw [h]; exact a.realized v
    · rw [h]; exact b.realized v
}⟩

instance : Min (Divisor K) := ⟨fun a b => {
  val := fun v => min (a v) (b v)
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    rcases min_choice (a (.fin v)) (b (.fin v)) with h|h
    · rw [h]; exact a.realized v
    · rw [h]; exact b.realized v
}⟩

instance : Lattice (Divisor K) :=
  injective.lattice _ .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsOrderedAddMonoid (Divisor K) :=
  Function.Injective.isOrderedAddMonoid val (fun _ _ => rfl) .rfl

lemma le_iff : a ≤ b ↔ ∀ v, a v ≤ b v := .rfl

lemma sup_apply : (a ⊔ b) v = max (a v) (b v) := rfl
lemma inf_apply : (a ⊓ b) v = min (a v) (b v) := rfl

lemma arch_fin_ne (σ : Arch K) (w : FinPlace K) :
    (Place.arch σ).abs ≠ (Place.fin w).abs := by
  intro h
  haveI : Fact w.1.val.Prime := ⟨w.1.property⟩
  have hval := congrArg (fun f : AbsoluteValue K ℝ => f (w.1.val : K)) h
  rw [place_arch_abs, place_fin_abs, map_natCast, map_natCast, Complex.norm_natCast, cp_norm_p] at hval
  have hgt : (1 : ℝ) < w.1.val := by exact_mod_cast w.1.prop.one_lt
  exact ((inv_lt_one_of_one_lt₀ hgt).trans hgt).ne' hval

/-- The predicate that the divisor covers an element. -/
def Cost (a : Divisor K) (x : K) := ∀ v : Place K, v.abs x ≤ exp (a v)

lemma cost_zero : a.Cost 0 := fun v => by rw [map_zero]; positivity
lemma cost_neg {x : K} : a.Cost (-x) ↔ a.Cost x := by simp [Cost]

lemma Cost.mono {a b : Divisor K} {x : K} (h : a.Cost x) (hle : a ≤ b) :
    b.Cost x := fun v => (h v).trans (exp_le_exp.mpr (hle v))


lemma Cost.mul {a b : Divisor K} {x y : K} (hx : a.Cost x) (hy : b.Cost y) :
    (a+b).Cost (x*y) := by
  intro v
  rw [map_mul, add_apply, exp_add]
  exact mul_le_mul (hx v) (hy v) (v.abs.nonneg _) (exp_pos _).le

end

def degree : Divisor K →+ ℝ where
  toFun a := psum a
  map_zero' := by change (∑ᶠ v : Place K, (0 : ℝ)) / Module.finrank ℚ K = 0; simp
  map_add' a b := psum_add a.cofinite b.cofinite

/-- Degree, divided by [K:ℚ]. -/
def deg (a : Divisor K) : ℝ := degree a

lemma deg_def (a : Divisor K) : a.deg = psum a := rfl

lemma degree_apply (a : Divisor K) : degree a = a.deg := rfl
lemma deg_zero : (0 : Divisor K).deg = 0 := map_zero degree
lemma deg_add (a b : Divisor K) : (a+b).deg = a.deg + b.deg := map_add degree a b
lemma deg_neg (a : Divisor K) : (-a).deg = -a.deg := map_neg degree a
lemma deg_sub (a b : Divisor K) : (a-b).deg = a.deg - b.deg := map_sub degree a b
lemma deg_sum {ι : Type*} (s : Finset ι) (f : ι → Divisor K) :
    (∑ i ∈ s, f i).deg = ∑ i ∈ s, (f i).deg := map_sum degree f s

lemma deg_mono : Monotone (deg (K := K)) :=
  fun a b h => psum_mono a.cofinite b.cofinite h


/-- Log absolute value. Sends zero to zero. -/
def prin (x : K) : Divisor K where
  val v := log (v.abs x)
  cofinite := cofinite_log x
  consistent := by intro _ _ h; rw [h]
  realized v := by
    by_cases h : x = 0
    · exact ⟨1, by simp [h]⟩
    · exact ⟨x, (exp_log ((Place.fin v).abs.pos h)).symm⟩

lemma prin_apply (x : K) (v : Place K) : prin x v = log (v.abs x) := rfl
lemma prin_zero : prin (0:K) = 0 := Divisor.ext fun v => by simp [prin_apply, zero_apply]
lemma prin_one : prin (1:K) = 0 := Divisor.ext fun v => by simp [prin_apply, zero_apply]
lemma prin_neg (x : K) : prin (-x) = prin x := Divisor.ext fun v => by simp [prin_apply]
lemma prin_inv (x : K) : prin (x⁻¹) = -prin x := Divisor.ext fun v => by simp [prin_apply, neg_apply]
lemma prin_pow (x : K) (n : ℕ) : prin (x^n) = n • prin x := Divisor.ext fun v => by
  rw [prin_apply, show (n • prin x) v = n * prin x v from by
    rw [show (n • prin x) v = eval v (n • prin x) from rfl, map_nsmul, nsmul_eq_mul, eval_apply]]
  simp [prin_apply, log_pow]

lemma prin_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : prin (x*y) = prin x + prin y := by
  apply Divisor.ext; intro v
  rw [prin_apply, map_mul, log_mul (v.abs.pos hx).ne' (v.abs.pos hy).ne']
  rfl

lemma cost_iff {a : Divisor K} {x : K} (hx : x ≠ 0) : a.Cost x ↔ prin x ≤ a :=
  forall_congr' fun v => (log_le_iff_le_exp (v.abs.pos hx)).symm

lemma cost_prin (x : K) : (prin x).Cost x := by
  classical
  exact if hx : x = 0 then hx ▸ cost_zero (prin 0) else (cost_iff hx).mpr le_rfl

lemma deg_prin (x : K) : (prin x).deg = 0 := psum_log x

lemma Cost.deg_nonneg {a : Divisor K} {x : K} (h : a.Cost x) (hx : x ≠ 0) : 0 ≤ a.deg := by
  have := deg_mono ((cost_iff hx).mp h)
  rwa [deg_prin] at this

def arch' (r : ℝ) : Divisor K where
  val
    | .arch _ => r
    | .fin _ => 0
  cofinite := (cofinite_place _).mpr (Eventually.of_forall fun _ => rfl)
  consistent := by
    rintro (σ|v) (τ|w) h
    · rfl
    · exact (arch_fin_ne _ _ h).elim
    · exact (arch_fin_ne _ _ h.symm).elim
    · rfl
  realized _ := ⟨1, by simp⟩

/-- Archimedean twist. -/
def arch : ℝ →+ Divisor K where
  toFun := arch'
  map_zero' := Divisor.ext fun v => by cases v <;> rfl
  map_add' x y := Divisor.ext fun v => by cases v <;> simp [arch', zero_apply, add_apply]

lemma arch_arch (r : ℝ) (σ : Arch K) : arch r (.arch σ) = r := rfl
lemma arch_fin (r : ℝ) (v : FinPlace K) : arch r (.fin v) = 0 := rfl

lemma arch_mono : Monotone (arch (K := K)) := by
  intro x y h v
  cases v <;> simp [arch_arch, arch_fin, h]

lemma deg_arch (r : ℝ) : (arch (K := K) r).deg = r := by
  rw [deg_def, psum_finite ∅ (by simp [arch_fin])]
  simp [Arch, Embeddings.card, arch_arch, Module.finrank_pos.ne']

lemma cost_arch {r : ℝ} {x : K} :
    (arch r).Cost x ↔ IsIntegral ℤ x ∧ ∀ σ : Arch K, ‖σ x‖ ≤ exp r := by
  constructor
  · intro h
    exact ⟨integral_of_fin fun p v => by simpa [arch_fin, place_fin_abs] using h (.fin ⟨p,v⟩),
      fun σ => by simpa [arch_arch, place_arch_abs] using h (.arch σ)⟩
  · rintro ⟨hx,h⟩ (σ|v)
    · simpa [arch_arch, place_arch_abs] using h σ
    · haveI : Fact v.1.val.Prime := ⟨v.1.property⟩
      have hv : ‖v.2 x‖ ≤ 1 := finEmb_norm_le_one v.2 ⟨x, hx⟩
      simpa [arch_fin, place_fin_abs] using hv

lemma cost_sum {a : Divisor K} {ι : Type*} (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, a.Cost (x i)) :
    (a + arch (log s.card)).Cost (∑ i ∈ s, x i) := by
  rcases Finset.eq_empty_or_nonempty s with rfl|hne
  · intro v; simp [Cost, map_zero]; positivity
  rintro (σ|v)
  · rw [add_apply, arch_arch, place_arch_abs, map_sum, exp_add, exp_log (by exact_mod_cast hne.card_pos)]
    refine (norm_sum_le ..).trans ?_
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => hx i hi (.arch σ)
  · rw [add_apply, arch_fin, add_zero, place_fin_abs, map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun i hi =>
      (place_fin_abs v _).ge.trans (hx i hi (.fin v))

lemma Cost.add {a : Divisor K} {x y : K} (hx : a.Cost x) (hy : a.Cost y) :
    (a + arch (log 2)).Cost (x+y) := by
  simpa using cost_sum Finset.univ ![x,y] (by intro i _; fin_cases i <;> assumption)


/-- Smallest nonnegative divisor covering x. -/
def bill (x : K) : Divisor K := prin x ⊔ 0

lemma bill_nonneg (x : K) : 0 ≤ bill x := le_sup_right

lemma cost_bill (x : K) : (bill x).Cost x := (cost_prin x).mono le_sup_left

lemma Cost.bill_le {a : Divisor K} {x : K} (h : a.Cost x) (ha : 0 ≤ a) :
    bill x ≤ a := by
  refine sup_le ?_ ha
  by_cases hx : x = 0
  · intro v; rw [hx, prin_zero, zero_apply]; exact ha v
  exact (cost_iff hx).mp h

lemma bill_zero : bill (0:K) = 0 := Divisor.ext fun v => by simp [bill, prin_zero, zero_apply, sup_apply]
lemma bill_one : bill (1:K) = 0 := Divisor.ext fun v => by simp [bill, prin_one, zero_apply, sup_apply]
lemma bill_neg (x : K) : bill (-x) = bill x := by simp [bill, prin_neg]

lemma bill_inv (x : K) : bill x⁻¹ = bill x - prin x := by
  apply Divisor.ext; intro v
  change max (prin x⁻¹ v) 0 = max (prin x v) 0 - prin x v
  rw [prin_inv, neg_apply]
  rcases le_total (prin x v) 0 with h | h <;> simp [h]

lemma bill_pow (x : K) (n : ℕ) : bill (x^n) = n • bill x := by
  apply Divisor.ext; intro v
  rw [bill, sup_apply, zero_apply, prin_pow,
    show (n • prin x) v = n * prin x v from by
      rw [show (n • prin x) v = eval v (n • prin x) from rfl, map_nsmul, nsmul_eq_mul, eval_apply],
    show (n • bill x) v = n * bill x v from by
      rw [show (n • bill x) v = eval v (n • bill x) from rfl, map_nsmul, nsmul_eq_mul, eval_apply],
    bill, sup_apply, zero_apply]
  calc max (↑n * (prin x).val v) 0 = max (↑n * (prin x).val v) (↑n * 0) := by rw [mul_zero]
    _ = ↑n * max ((prin x).val v) 0 := (mul_max_of_nonneg (prin x v) 0 (Nat.cast_nonneg n)).symm

lemma bill_mul_le (x y : K) : bill (x*y) ≤ bill x + bill y :=
  ((cost_bill x).mul (cost_bill y)).bill_le (add_nonneg (bill_nonneg x) (bill_nonneg y))

lemma bill_apply (x : K) (v : Place K) : bill x v = posLog (v.abs x) := by
  simp [bill, sup_apply, zero_apply, prin_apply, posLog, max_comm]


lemma ht_eq (x : K) : ht x = (bill x).deg := by simp only [ht, ← bill_apply, deg_def]

lemma Cost.ht_le {a : Divisor K} {x : K} (h : a.Cost x) (ha : 0 ≤ a) :
    ht x ≤ a.deg := by
  rw [ht_eq]; exact deg_mono (h.bill_le ha)

end Divisor
open Divisor

lemma ht_nonneg (x : K) : 0 ≤ ht x :=
  psum_nonneg fun _ => posLog_nonneg

lemma ht_zero : ht (0:K) = 0 := by rw [ht_eq, bill_zero]; exact map_zero degree
lemma ht_one : ht (1:K) = 0 := by rw [ht_eq, bill_one]; exact map_zero degree
lemma ht_neg (x : K) : ht (-x) = ht x := by rw [ht_eq, ht_eq, bill_neg]
lemma ht_inv (x : K) : ht x⁻¹ = ht x := by
  rw [ht_eq, ht_eq, bill_inv, deg, map_sub, ← deg, ← deg, deg_prin, sub_zero]
lemma ht_pow (x : K) (n : ℕ) : ht (x^n) = n * ht x := by
  rw [ht_eq, ht_eq, bill_pow, ← nsmul_eq_mul]
  exact map_nsmul degree _ _

lemma ht_mul_le (x y : K) : ht (x*y) ≤ ht x + ht y := by
  have h := deg_mono (bill_mul_le x y)
  have hd : (bill x + bill y).deg = (bill x).deg + (bill y).deg := map_add degree (bill x) (bill y)
  rw [hd] at h
  simpa only [ht_eq] using h

lemma ht_div_le (x y : K) : ht (x/y) ≤ ht x + ht y := by
  simpa [div_eq_mul_inv, ht_inv] using ht_mul_le x y⁻¹

lemma Divisor.log_nat_nonneg (n : ℕ) : 0 ≤ log n := by
  rcases n with _|n
  · simp
  · exact log_nonneg (by exact_mod_cast Nat.succ_pos n)


lemma ht_sum_le {ι : Type*} (s : Finset ι) (x : ι → K) :
    ht (∑ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) + log s.card := by
  have h i (hi : i ∈ s) : (∑ j ∈ s, bill (x j)).Cost (x i) :=
    (cost_bill _).mono (Finset.single_le_sum (fun j _ => bill_nonneg (x j)) hi)
  have h' := (cost_sum s x h).ht_le (add_nonneg (Finset.sum_nonneg fun _ _ => bill_nonneg _)
    (by simpa [map_zero] using arch_mono (K:=K) (log_nat_nonneg s.card)))
  rw [deg, map_add, map_sum, ← deg, deg_arch] at h'
  simpa only [ht_eq, deg] using h'

lemma ht_add_le (x y : K) : ht (x+y) ≤ ht x + ht y + log 2 := by
  simpa using ht_sum_le Finset.univ ![x,y]

lemma ht_sub_le (x y : K) : ht (x-y) ≤ ht x + ht y + log 2 := by
  simpa [sub_eq_add_neg, ht_neg] using ht_add_le x (-y)

lemma Divisor.bill_natCast (n : ℕ) : bill (n:K) = arch (log n) := by
  apply Divisor.ext; intro v
  cases v with
  | arch σ => simp [bill, sup_apply, prin_apply, arch_arch, place_arch_abs, zero_apply, log_nat_nonneg]
  | fin v =>
    haveI : Fact v.1.val.Prime := ⟨v.1.property⟩
    rw [bill_apply, place_fin_abs, arch_fin]
    apply max_eq_left
    exact log_nonpos (norm_nonneg _)
      (by simpa using finEmb_norm_le_one v.2 n)

lemma ht_natCast (n : ℕ) : ht (n:K) = log n := by rw [ht_eq, bill_natCast, deg_arch]

lemma ht_intCast (n : ℤ) : ht (n:K) = log n := by
  cases n with
  | ofNat => simpa using ht_natCast _
  | negSucc n =>
    rw [Int.negSucc_eq, Int.cast_neg, ht_neg, Int.cast_neg, log_neg_eq_log]
    exact_mod_cast ht_natCast (K:=K) (n+1)

end Conjectures.Bsd.ShaAvBridgeV1.RC


/-! ## Source: OAI.NumberTheory.RankCircuits.Analytic.Hartley -/

namespace Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

open NumberField Module

variable {K : Type*} [Field K]

/-- One real coordinate per embedding. -/
def hart (σ : Arch K) : K →+ ℝ where
  toFun x := (σ x).re + (σ x).im
  map_zero' := by simp
  map_add' := by intros; simp; ring

theorem hart_def (σ : Arch K) (x : K) : hart σ x = (σ x).re + (σ x).im := rfl

/-- Real coordinate restricted to algebraic integers. -/
def har (σ : Arch K) : 𝓞 K →+ ℝ where
  toFun x := hart σ x
  map_zero' := by simp
  map_add' := by simp

theorem har_def (σ : Arch K) (x : 𝓞 K) : har σ x = hart σ x := rfl

theorem hart_star (σ : Arch K) (x : K) :
    hart (star σ) x = (σ x).re - (σ x).im := by
  simp [hart_def, sub_eq_add_neg]

theorem abs_hart_le (σ : Arch K) (x : K) : |hart σ x| ≤ 2 * ‖σ x‖ := by
  rw [hart_def, two_mul]
  exact (abs_add_le ..).trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _))

theorem norm_sq_hart (σ : Arch K) (x : K) :
    ‖σ x‖ ^ 2 = (hart σ x ^ 2 + hart (star σ) x ^ 2) / 2 := by
  rw [hart_star, hart_def, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem norm_le_hart {σ : Arch K} {x : K} {r : ℝ}
    (h : |hart σ x| ≤ r) (h' : |hart (star σ) x| ≤ r) :
    ‖σ x‖ ≤ r := by
  apply le_of_sq_le_sq _ ((abs_nonneg _).trans h)
  rw [norm_sq_hart]
  linarith [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2,
    sq_le_sq' (abs_le.mp h').1 (abs_le.mp h').2]

theorem abs_har_le (σ : Arch K) (x : 𝓞 K) : |har σ x| ≤ 2 * ‖σ x‖ :=
  abs_hart_le ..

theorem norm_sq_har (σ : Arch K) (x : 𝓞 K) :
    ‖σ x‖ ^ 2 = (har σ x ^ 2 + har (star σ) x ^ 2) / 2 := norm_sq_hart ..

theorem norm_le_har {σ : Arch K} {x : 𝓞 K} {r : ℝ}
    (h : |har σ x| ≤ r) (h' : |har (star σ) x| ≤ r) :
    ‖σ x‖ ≤ r := norm_le_hart h h'

/-- Assemble real coordinates into complex values. -/
def unhart (σ : Arch K) : (Arch K → ℝ) →+ ℂ where
  toFun y := ⟨(y σ + y (star σ))/2, (y σ - y (star σ))/2⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' := by intros; apply Complex.ext <;> simp <;> ring

theorem unhart_hart (σ : Arch K) (x : K) :
    unhart σ (fun τ ↦ hart τ x) = σ x := by
  apply Complex.ext <;> simp [unhart, hart_star] <;> rw [hart_def] <;> ring

theorem unhart_har (σ : Arch K) (x : 𝓞 K) :
    unhart σ (fun τ ↦ har τ x) = σ x := unhart_hart ..

theorem norm_unhart_sq (σ : Arch K) (y : Arch K → ℝ) :
    ‖unhart σ y‖ ^ 2 = (y σ ^ 2 + y (star σ) ^ 2) / 2 := by
  simp [unhart, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem norm_unhart_le {σ : Arch K} {y : Arch K → ℝ} {r : ℝ}
    (h : |y σ| ≤ r) (h' : |y (star σ)| ≤ r) :
    ‖unhart σ y‖ ≤ r := by
  apply le_of_sq_le_sq _ ((abs_nonneg _).trans h)
  rw [norm_unhart_sq]
  linarith [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2,
    sq_le_sq' (abs_le.mp h').1 (abs_le.mp h').2]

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

/-- Log-root discriminant. -/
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

end Conjectures.Bsd.ShaAvBridgeV1.RC


/-! ## Source: OAI.NumberTheory.RankCircuits.Place.API -/

namespace Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

open NumberField Module Filter Real

def adelicCost (K : Type*) [Field K] [NumberField K] : ℝ :=
  100 * (1 + log (finrank ℚ K))^2 + rdLog K

class PlaceAPI : Prop where
  /-- Nonzero simultaneous approximation at arbitrary targets. -/
  approx {K : Type} [Field K] [NumberField K] (a : Divisor K) (ha : adelicCost K ≤ a.deg)
    (b : Place K → K) (hb : ∀ᶠ v in cofinite, b v = 0)
    (hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w) :
    ∃ x ≠ 0, ∀ v : Place K, v.abs (x - b v) ≤ exp (a v)
  unram_iff {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) :
    Unram K p ↔ ∀ σ, IsInertia v σ → σ = 1
  unram_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ (p.val : ℝ)⁻¹

  frobeniusAt_spec {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) :
    IsFrobenius v (frobeniusAt v)
  eq_frobeniusAt {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) {v : FinEmb K p} {σ} (hσ : IsFrobenius v σ) :
    σ = frobeniusAt v
  frobeniusAt_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) (x : K) :
    ‖v (frobeniusAt v x)‖ = ‖v x‖
  diffLog_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) :
    diffLog K p ≤ log p.val - log ‖(finrank ℚ K : Cp p)‖
  rdLog_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K ≤ log (finrank ℚ K) + ∑ p ∈ s, log p.val
  /-- Unboundedly many primes with a residue-degree-one prime. -/
  exists_split (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

lemma diffLog_nonneg (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    0 ≤ diffLog K p := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  rw [diffLog, zero_sub, ← neg_div, cp_norm_int]
  refine div_nonneg (neg_nonneg.mpr (log_nonpos (norm_nonneg _) (Padic.norm_int_le_one (p := p.val) (discr K)))) ?_
  have hpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  exact hpos.le

lemma Unram.diffLog_eq (h : Unram K p) : diffLog K p = 0 := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  rw [diffLog, cp_norm_int_unit.mpr h]; simp

lemma cofinite_unram (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ p in cofinite, Unram K p := by
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr (discr_ne_zero K))] with p hp
  haveI : Fact p.val.Prime := ⟨p.property⟩
  rw [Unram, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact cp_norm_nat_unit.mp hp

lemma rdLog_sum (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K = ∑ p ∈ s, diffLog K p := by
  have h := rat_product_formula (discr K)
  simp only [Rat.cast_intCast] at h
  rw [finsum_eq_sum_of_support_subset _ (s := s)] at h
  · rw [rdLog, eq_neg_of_add_eq_zero_left h]
    rw [show (-(∑ p ∈ s, Real.log ‖(discr K : Cp p)‖)) / ↑(finrank ℚ K) =
        ∑ p ∈ s, (0 - Real.log ‖(discr K : Cp p)‖ / ↑(finrank ℚ K)) by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => by ring]
    rfl
  · intro p hp
    by_contra hn
    haveI : Fact p.val.Prime := ⟨p.property⟩
    exact hp (by change log ‖(discr K : Cp p)‖ = 0; rw [cp_norm_int_unit.mpr (hs p hn), log_one])


section
variable {F : Type} [Field F] [NumberField F] [PlaceAPI]

lemma Divisor.small (a : Divisor F) (ha : adelicCost F ≤ a.deg) :
    ∃ x ≠ 0, a.Cost x := by
  simpa only [Cost, sub_zero] using PlaceAPI.approx a ha (fun _ => 0) (by simp) (by simp)

lemma exists_num_den (x : F) :
    ∃ a b : 𝓞 F, b ≠ 0 ∧ (a:F) = b * x ∧
      (∀ σ : Arch F, ‖σ a‖ ≤ exp (ht x + adelicCost F)) ∧
      (∀ σ : Arch F, ‖σ b‖ ≤ exp (ht x + adelicCost F)) := by
  let r := ht x + adelicCost F
  obtain ⟨b,hb,h⟩ := (Divisor.arch r - Divisor.bill x).small (by
    rw [Divisor.deg, map_sub, ← Divisor.deg, ← Divisor.deg, Divisor.deg_arch, ← Divisor.ht_eq]
    simp [r])
  have hbx := h.mul (Divisor.cost_bill x)
  rw [sub_add_cancel, Divisor.cost_arch] at hbx
  have hb' := Divisor.cost_arch.mp (h.mono (sub_le_self _ (Divisor.bill_nonneg x)))
  refine ⟨⟨_,hbx.1⟩, ⟨_,hb'.1⟩, ?_, rfl, hbx.2, hb'.2⟩
  exact fun hn => hb (congrArg Subtype.val hn)

end

end Conjectures.Bsd.ShaAvBridgeV1.RC


/-! ## Source: OAI.NumberTheory.RankCircuits.Place.Lattice -/

/-! # Divisor lattice -/

section

noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

open NumberField Module Filter Real

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

namespace AdFrame

def lat (a : Divisor K) : Submodule ℤ K :=
  { carrier := {x | ∀ v : FinPlace K, finPlaceAv v x ≤ exp (a (.fin v))}
    zero_mem' := fun v => by rw [map_zero]; positivity
    smul_mem' := fun z x hx v => by
      rw [zsmul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left ((finPlaceAv v).nonneg _) (finPlace_int_le v _)).trans (hx v), add_mem' := fun hx hy v => (finPlace_ultra v ..).trans (max_le (hx v) (hy v)) }

lemma mem_zero {x : K} : x ∈ lat 0 ↔ IsIntegral ℤ x := by
  constructor
  · intro hx
    exact integral_of_fin fun p v => by
      haveI : Fact p.val.Prime := ⟨p.property⟩
      simpa [finPlaceAv, place_fin_abs, Divisor.zero_apply] using hx ⟨p, v⟩
  · intro hx v
    haveI : Fact v.1.val.Prime := ⟨v.1.property⟩
    have h : ‖v.2 x‖ ≤ 1 := finEmb_norm_le_one v.2 ⟨x, hx⟩
    simpa [finPlaceAv, place_fin_abs, Divisor.zero_apply] using h

omit [NumberField K] in
lemma mul_mem_lat {a b : Divisor K} {x y : K} (hx : x ∈ lat a) (hy : y ∈ lat b) :
    x * y ∈ lat (a + b) := by
  intro v
  rw [map_mul, Divisor.add_apply, exp_add]
  exact mul_le_mul (hx v) (hy v) ((finPlaceAv v).nonneg _) (exp_pos _).le

def zeroEquiv : lat (0 : Divisor K) ≃ₗ[ℤ] 𝓞 K where
  toFun x := ⟨_,mem_zero.mp x.prop⟩
  invFun x := ⟨_,mem_zero.mpr x.prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [NumberField K] in
lemma av_eq_of_lt {v : FinPlace K} {x y : K} (h : finPlaceAv v (x - y) < finPlaceAv v y) :
    finPlaceAv v x = finPlaceAv v y := by
  apply le_antisymm
  · exact (sub_add_cancel x y) ▸ (finPlace_ultra v ..).trans (max_le h.le le_rfl)
  · have t := finPlace_ultra v (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, AbsoluteValue.map_neg] at t
    exact (le_max_iff.mp t).resolve_left h.not_ge

lemma realizes (a : Divisor K) (p : Nat.Primes) :
    ∃ x ∈ lat a, x ≠ 0 ∧ ∀ v : FinEmb K p, ‖v x‖ = exp (a (.fin ⟨p,v⟩)) := by
  classical
  obtain ⟨s,hs⟩ := out_finset ((cofinite_finPlace _).mp ((cofinite_place _).mp a.cofinite))
  let r (v : FinPlace K) := exp (a (.fin v))
  let b (v : FinPlace K) := Classical.epsilon fun x => finPlaceAv v x = r v
  obtain ⟨x,hx,hx'⟩ := weak_finite (insert p s) b (by
    intro v w _ _ h; unfold b r; rw [h,a.consistent h]) r (fun _ => exp_pos _)
  have he (v : FinPlace K) (hv : v.1 ∈ insert p s) : finPlaceAv v x = r v := by
    have hb : finPlaceAv v (b v) = r v := Classical.epsilon_spec (a.realized v)
    exact (av_eq_of_lt ((hx v hv).trans_eq hb.symm)).trans hb
  refine ⟨x,fun v => ?_,?_,fun v => he ⟨p,v⟩ (by simp)⟩
  · by_cases hv : v.1 ∈ insert p s
    · exact (he v hv).le
    · have : a (.fin v) = 0 := hs _ (fun h => hv (Finset.mem_insert_of_mem h)) _
      rw [this, exp_zero]
      exact hx' v hv
  · rintro rfl
    obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
    exact (exp_pos _).ne ((map_zero _).symm.trans (he ⟨p,v⟩ (by simp)))

lemma inject (a b : Divisor K) :
    ∃ f : lat a →ₗ[ℤ] lat b, Function.Injective f := by
  obtain ⟨x,hx,hne,_⟩ := realizes (b - a) ⟨2,Nat.prime_two⟩
  let f : lat a →ₗ[ℤ] K := (LinearMap.mulLeft ℤ x).comp (lat a).subtype
  refine ⟨f.codRestrict _ (fun y => ?_), fun _ _ h =>
    Subtype.ext (mul_left_cancel₀ hne (congrArg Subtype.val h))⟩
  change x * ↑y ∈ lat b
  simpa using mul_mem_lat hx y.prop

abbrev Chart (a : Divisor K) := Basis (Arch K) ℤ (lat a)

lemma card_arch : Fintype.card (Arch K) = finrank ℚ K := Embeddings.card ..

lemma chart_exists (a : Divisor K) : Nonempty (Chart a) := by
  obtain ⟨f,hf⟩ := inject a 0
  obtain ⟨g,hg⟩ := inject 0 a
  have : Module.Finite ℤ (lat (0 : Divisor K)) :=
    Module.Finite.of_injective zeroEquiv.toLinearMap zeroEquiv.injective
  have := Module.Finite.of_injective _ hf
  have e := le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
    (LinearMap.finrank_le_finrank_of_injective hg)
  rw [zeroEquiv.finrank_eq, RingOfIntegers.rank] at e
  let b := Free.chooseBasis ℤ (lat a)
  exact ⟨b.reindex (Fintype.equivOfCardEq (by rw [card_arch, ← finrank_eq_card_basis b,e]))⟩

def Polar (a : Divisor K) (y : K) : Prop :=
  ∀ x : lat a, ∃ z : ℤ, Algebra.traceForm ℚ K x y = z

lemma polar_vector {a : Divisor K} (b : Chart a) (v : Arch K → ℤ) :
    ∃ y, Polar a y ∧ ∀ i, Algebra.traceForm ℚ K (b i) y = v i := by
  classical
  have h : LinearIndependent ℚ (fun i => (b i : K)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' (lat a).subtype (by simp))
  let c := basisOfLinearIndependentOfCardEqFinrank h card_arch
  have hc (i) : c i = b i := by simp [c, basisOfLinearIndependentOfCardEqFinrank]
  let y := ∑ j, (v j : ℚ) • c.traceDual j
  have e (i) : Algebra.traceForm ℚ K (b i) y = v i := by
    rw [← hc]
    simp only [y, map_sum, map_smul, Algebra.traceForm_apply, Basis.trace_mul_traceDual]
    simp
  refine ⟨y,fun x => ⟨∑ i, b.repr x i * v i, ?_⟩,e⟩
  let f := (((Algebra.traceForm ℚ K).flip y).restrictScalars ℤ).comp (lat a).subtype
  change f x = _
  conv => lhs; rw [← b.sum_repr x, map_sum]
  have ef (i) : f (b i) = v i := e i
  simp only [map_smul, ef, zsmul_eq_mul, Int.cast_sum, Int.cast_mul]

/-- Polar lattice elements obey degree bounds, not necessarily individual place bounds,
because of the different. -/
def Healthy (a : Divisor K) (x : K) : Prop :=
  ∀ p : Nat.Primes, - (finrank ℚ K : ℝ) * diffLog K p ≤
    ∑ v : FinEmb K p, (a - Divisor.prin x) (.fin ⟨p,v⟩)

lemma healthy_of_mem {a : Divisor K} {x : K} (hx : x ≠ 0) (h : x ∈ lat a) : Healthy a x := by
  intro p
  calc
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (deg_cast_pos K).le) (diffLog_nonneg ..)
    _ ≤ _ := Finset.sum_nonneg fun v _ => sub_nonneg.mpr
      ((log_le_iff_le_exp ((Place.fin _).abs.pos hx)).mpr (h ⟨p,v⟩))

lemma healthy_of_polar {a : Divisor K} {y : K} (hy : y ≠ 0) (h : Polar a y) :
    Healthy (-a) y := by
  intro p
  obtain ⟨x,hx,hne,he⟩ := realizes a p
  have hd : PadTrace.IsDual p (x * y) := by
    intro t
    have hm : t * x ∈ lat a := by simpa using mul_mem_lat (x := (t:K)) (mem_zero.mpr t.prop) hx
    obtain ⟨z,hz⟩ := h ⟨_,hm⟩
    change Algebra.trace ℚ K (t * x * y) = z at hz
    rw [← mul_assoc, hz, Rat.cast_intCast]
    exact cp_norm_int_le_one ..
  have hdet := PadTrace.dual_norm hd
  have h₁ : 0 < ‖(discr K : Cp p)‖ := norm_pos_iff.mpr (by exact_mod_cast discr_ne_zero K)
  have h₂ : 0 < ‖(Algebra.norm ℚ (x*y) : Cp p)‖ := norm_pos_iff.mpr (Rat.cast_ne_zero.mpr
    (Algebra.norm_ne_zero_iff.mpr (mul_ne_zero hne hy)))
  have hlog := log_nonpos (mul_pos h₁ h₂).le hdet
  rw [log_mul h₁.ne' h₂.ne'] at hlog
  rw [neg_mul, diffLog]
  have hd0 : (finrank ℚ K : ℝ) ≠ 0 := (deg_cast_pos K).ne'
  rw [show -((finrank ℚ K : ℝ) * (0 - log ‖(discr K : Cp p)‖ / (finrank ℚ K : ℝ))) = log ‖(discr K : Cp p)‖ by
    field_simp [hd0]; ring]
  apply le_trans (le_neg_iff_add_nonpos_right.mpr hlog)
  rw [← sum_log_norm_embeddings, ← Finset.sum_neg_distrib]
  refine (Finset.sum_congr rfl (fun v _ => ?_)).le
  rw [map_mul, norm_mul, he, log_mul (exp_pos _).ne'
      (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hy)), log_exp]
  rw [Divisor.sub_apply, Divisor.neg_apply, Divisor.prin_apply, place_fin_abs]
  ring

lemma arch_min {a : Divisor K} {x : K} (hx : x ≠ 0) (h : Healthy a x) :
    ∃ σ : Arch K, exp (-a.deg - rdLog K) ≤ exp (-a (.arch σ)) * ‖σ x‖ := by
  let d := a - Divisor.prin x
  obtain ⟨s,hs⟩ := out_finset ((cofinite_unram K).and
    ((cofinite_finPlace _).mp ((cofinite_place _).mp d.cofinite)))
  have hsum := Finset.sum_le_sum (s := s) fun p _ => h p
  rw [← Finset.mul_sum, ← rdLog_sum s (fun p hp => (hs p hp).1)] at hsum
  have hdeg := psum_finite (f := d.val) s (fun p hp => (hs p hp).2)
  unfold d at hdeg
  rw [← Divisor.deg_def, Divisor.deg_sub, Divisor.deg_prin, sub_zero,
    eq_div_iff (deg_cast_pos K).ne'] at hdeg
  have hav : ∑ σ, d (.arch σ) ≤ ∑ _σ : Arch K, (a.deg + rdLog K) := by
    rw [Finset.sum_const, Finset.card_univ, card_arch, nsmul_eq_mul]
    unfold d; linarith
  obtain ⟨σ,_,hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hav
  rw [show d = a - Divisor.prin x from rfl, Divisor.sub_apply, Divisor.prin_apply, place_arch_abs] at hσ
  use σ
  rw [← exp_log (norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)), ← exp_add, exp_le_exp]
  linarith

end AdFrame
end Conjectures.Bsd.ShaAvBridgeV1.RC

