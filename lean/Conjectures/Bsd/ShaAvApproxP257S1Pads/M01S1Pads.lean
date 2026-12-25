import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Mechanically ported into Conjectures.Bsd.ShaAvApproxP257S1Pads namespace.

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S1Pads
namespace OAI.NumberTheory.ShaFiniteness
abbrev Amb := Conjectures.Bsd.ShaAvCoarseV1.Amb
abbrev AutC := Conjectures.Bsd.ShaAvCoarseV1.AutC
abbrev alg : Amb := Conjectures.Bsd.ShaAvCoarseV1.alg
abbrev Fixes (g : AutC) (K : Amb) : Prop := Conjectures.Bsd.ShaAvCoarseV1.Fixes g K
abbrev fixer (K : Amb) : Subgroup AutC := Conjectures.Bsd.ShaAvCoarseV1.fixer K
instance instFactPrimeNatPrimesSF (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
abbrev Pad (p : Nat.Primes) := ℂ ≃+* PadicComplex p.val
abbrev padRes (K : Amb) {p : Nat.Primes} (e : Pad p) : K →+* PadicComplex p.val := e.toRingHom.comp K.val.toRingHom
abbrev padMap {p : Nat.Primes} (e : Pad p) : ℚ_[p.val] →ₐ[ℚ] ℂ := (e.symm.toRingHom.comp (algebraMap ℚ_[p.val] (PadicComplex p.val))).toRatAlgHom
abbrev padQ {p : Nat.Primes} (e : Pad p) : Amb := (padMap e).fieldRange
end OAI.NumberTheory.ShaFiniteness


-- ==== SOURCE: OAI.Algebra.Order.MultiplicationBounds ====
section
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
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.Place ====
section
section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module
instance instFactPrimeNatPrimes (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
abbrev Cp (p : Nat.Primes) : Type := PadicComplex p.val
abbrev Arch (K : Type*) [Field K] := Conjectures.Bsd.ShaAvCoarseV1.Arch K
abbrev FinEmb (K : Type*) [Field K] (p : Nat.Primes) := Conjectures.Bsd.ShaAvCoarseV1.FinEmb K p
abbrev FinPlace (K : Type*) [Field K] := Conjectures.Bsd.ShaAvCoarseV1.FinPlace K
abbrev Place (K : Type*) [Field K] := Conjectures.Bsd.ShaAvCoarseV1.Place K
abbrev Place.arch {K : Type*} [Field K] := @Conjectures.Bsd.ShaAvCoarseV1.Place.arch K _
abbrev Place.fin {K : Type*} [Field K] := @Conjectures.Bsd.ShaAvCoarseV1.Place.fin K _
abbrev Place.abs {K : Type*} [Field K] := @Conjectures.Bsd.ShaAvCoarseV1.Place.abs K _
abbrev psum {K : Type*} [Field K] [NumberField K] := @Conjectures.Bsd.ShaAvCoarseV1.psum K _ _
abbrev Unram (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : Prop := Conjectures.Bsd.ShaAvCoarseV1.Unram K p
abbrev rdLog (K : Type*) [Field K] [NumberField K] : ℝ := Conjectures.Bsd.ShaAvCoarseV1.rdLog K
abbrev diffLog (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ := Conjectures.Bsd.ShaAvCoarseV1.diffLog K p
end OAI.NumberTheory.RankCircuits
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.XL.North.Prime ====
section
/-! XL indexed by primes of ℕ. -/

section
namespace OAI.NumberTheory.RankCircuits.XL

scoped instance primeFact (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩
end OAI.NumberTheory.RankCircuits.XL
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.XL.Seed.Place ====
section
/- This construction uses Mathlib’s fractional ideals. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open scoped nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

/-- Finite places. -/
abbrev V := IsDedekindDomain.HeightOneSpectrum (𝓞 K)

variable {K}

namespace V
variable (v : V K)

def e : ℕ := v.asIdeal.ramificationIdx ℤ
def f : ℕ := v.asIdeal.inertiaDeg ℤ

lemma e_pos : 0 < v.e := Ideal.ramificationIdx_pos ..
lemma f_pos : 0 < v.f := Ideal.inertiaDeg_pos ..

-- As in Zeta.Pr.of_max
def p : Nat.Primes :=
  ⟨(v.asIdeal.under ℤ).absNorm,
   (Int.prime_absNorm _).mpr (by
     have h : (v.asIdeal.under ℤ).IsMaximal := inferInstance
     exact (Ideal.prime_iff_isPrime h.ne_bot_of_isIntegral_int).mpr h.isPrime)⟩

lemma under_eq : v.asIdeal.under ℤ = Ideal.span {(v.p.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

lemma p_eq_of_under_eq {p : Nat.Primes}
    (h : v.asIdeal.under ℤ = Ideal.span {(p.val : ℤ)}) : v.p = p := by
  apply Subtype.ext
  unfold V.p
  simp [h]

lemma mem_asIdeal_natCast (n : ℕ) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.p.val ∣ n := by
  rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton, ← v.under_eq]
  simp [Ideal.under]

def q : ℕ := v.asIdeal.absNorm

lemma q_eq : v.q = v.p.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

lemma one_lt_q : 1 < v.q := v.q_eq.symm ▸ one_lt_pow₀ v.p.prop.one_lt v.f_pos.ne'
lemma q_pos : 0 < v.q := lt_trans zero_lt_one v.one_lt_q

end V

abbrev D (K : Type) [Field K] := V K →₀ ℤ

abbrev FI (K : Type) [Field K] := (FractionalIdeal (𝓞 K)⁰ K)ˣ

namespace FI
open FractionalIdeal

def fac (I : FI K) : D K := Finsupp.ofSupportFinite (fun v ↦ count K v I.val) (finite_factors I.val)

lemma fac_apply (I : FI K) (v : V K) : I.fac v = count K v I.val := rfl

lemma fac_one : fac (1 : FI K) = 0 := Finsupp.ext fun _ ↦ count_one ..
lemma fac_mul (I J : FI K) : (I * J : FI K).fac = I.fac + J.fac :=
  Finsupp.ext fun v ↦ count_mul K v I.ne_zero J.ne_zero

lemma fac_inj : Function.Injective (fac (K := K)) := by
  intro I J h
  apply Units.ext
  rw [← finprod_heightOneSpectrum_factorization' K I.ne_zero,
    ← finprod_heightOneSpectrum_factorization' K J.ne_zero]
  simp only [← fac_apply, h]

lemma fac_anti {I J : FI K} (h : I ≤ J) : J.fac ≤ I.fac :=
  fun v ↦ count_mono K v I.ne_zero h

end FI

namespace V

variable (v : V K)

def atom : D K := Finsupp.single v 1

omit [NumberField K] in
lemma atom_apply (w : V K) : v.atom w = if v = w then 1 else 0 := Finsupp.single_apply

omit [NumberField K] in
lemma atom_nn : 0 ≤ v.atom := Finsupp.single_nonneg.mpr zero_le_one

def atomFI : FI K :=
  Units.mk0 _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

lemma atomFI_fac : v.atomFI.fac = v.atom := by
  ext w
  rw [atom_apply]
  exact FractionalIdeal.count_maximal K w v

lemma atomFI_le : v.atomFI ≤ 1 := FractionalIdeal.coeIdeal_le_one

end V

namespace D
section
omit [NumberField K]

lemma atom_z (v : V K) (z : ℤ) : z • v.atom = Finsupp.single v z := by
  rw [V.atom, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma span_ind {motive : D K → Prop} (J : D K) (zero : motive 0)
    (add : ∀ I J, motive I → motive J → motive (I + J))
    (neg : ∀ I, motive I → motive (-I))
    (atom : ∀ v ∈ J.support, motive v.atom) : motive J := by
  conv => arg 1; rw [← Finsupp.sum_single J]
  unfold Finsupp.sum
  refine Finset.sum_induction _ motive add zero (fun v hv ↦ ?_)
  rw [← atom_z]
  induction J v using Int.induction_on with
  | zero => simpa using zero
  | succ _ ih => rw [add_smul, one_smul]; exact add _ _ ih (atom _ hv)
  | pred _ ih =>
    rw [sub_eq_add_neg, add_smul, neg_one_smul]
    exact add _ _ ih (neg _ (atom _ hv))


lemma induction {motive : D K → Prop} (J : D K) (zero : motive 0)
    (add : ∀ I J, motive I → motive J → motive (I + J))
    (neg : ∀ I, motive I → motive (-I))
    (atom : ∀ v : V K, motive v.atom) : motive J :=
  span_ind J zero add neg (fun v _ ↦ atom v)

lemma pos_ind {motive : D K → Prop} {J : D K} (h : 0 ≤ J)
    (zero : motive 0)
    (add : ∀ I J, motive I → motive J → motive (I + J))
    (atom : ∀ v ∈ J.support, motive v.atom) : motive J := by
  conv => arg 1; rw [← Finsupp.sum_single J]
  unfold Finsupp.sum
  refine Finset.sum_induction _ motive add zero (fun v hv ↦ ?_)
  rw [← atom_z, ← Int.toNat_of_nonneg (h v), natCast_zsmul]
  induction (J v).toNat with
  | zero => simpa using zero
  | succ _ ih => rw [succ_nsmul]; exact add _ _ ih (atom _ hv)
end
end D

lemma FI.fac_inv (I : FI K) : fac I⁻¹ = -I.fac := by
  rw [eq_neg_iff_add_eq_zero, ← fac_mul, inv_mul_cancel, fac_one]

lemma FI.surj : Function.Surjective (fac (K := K)) := by
  intro J
  induction J using D.induction with
  | zero => exact ⟨1, fac_one⟩
  | add _ _ hi hj =>
    obtain ⟨I,rfl⟩ := hi
    obtain ⟨J,rfl⟩ := hj
    exact ⟨_, fac_mul I J⟩
  | neg _ hi =>
    obtain ⟨I,rfl⟩ := hi
    exact ⟨_, fac_inv I⟩
  | atom v => exact ⟨_, v.atomFI_fac⟩

namespace D

def fi (J : D K) : FI K := (FI.surj J).choose

lemma fac_fi (J : D K) : J.fi.fac = J := (FI.surj J).choose_spec
lemma fi_fac (I : FI K) : I.fac.fi = I := FI.fac_inj (fac_fi _)

lemma fi_zero : (0 : D K).fi = 1 := FI.fac_inj (by rw [fac_fi, FI.fac_one])
lemma fi_add (I J : D K) : fi (I + J) = fi I * fi J := FI.fac_inj (by rw [fac_fi, FI.fac_mul, fac_fi, fac_fi])
lemma fi_neg (I : D K) : fi (-I) = I.fi⁻¹ := FI.fac_inj (by rw [fac_fi, FI.fac_inv, fac_fi])
lemma fi_sub (I J : D K) : fi (I-J) = fi I / fi J := by
  rw [sub_eq_add_neg,fi_add,fi_neg,div_eq_mul_inv]

lemma fi_atom (v : V K) : v.atom.fi = v.atomFI := FI.fac_inj (by rw [fac_fi, v.atomFI_fac])

local instance : MulLeftMono (FI K) :=
  ⟨fun _ _ _ h ↦ FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦
   FractionalIdeal.mul_mem_mul hx (h hy)⟩
local instance : MulRightMono (FI K) :=
  ⟨fun _ _ _ h ↦ FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦
   FractionalIdeal.mul_mem_mul (h hx) hy⟩

lemma fi_int {I : D K} (h : 0 ≤ I) : I.fi ≤ 1 :=
  pos_ind (motive := fun J ↦ J.fi ≤ 1) h (by rw [fi_zero])
    (by intros; rw [fi_add]; exact mul_le_one' (by assumption) (by assumption))
    (fun v _ ↦ by rw [fi_atom]; exact v.atomFI_le)

lemma fi_le {I J : D K} : I.fi ≤ J.fi ↔ J ≤ I := by
  refine ⟨fun h ↦ by simpa [fac_fi] using FI.fac_anti h, fun h ↦ ?_⟩
  have := fi_int (sub_nonneg.mpr h)
  rwa [fi_sub, div_le_one'] at this

/-- Corresponding fractional ideal as a lattice predicate (additive subgroup). -/
def lat (J : D K) : AddSubgroup K := (J.fi.val : Submodule (𝓞 K) K).toAddSubgroup

lemma lat_le {I J : D K} : I.lat ≤ J.lat ↔ J ≤ I := fi_le
end D

-- As in Zeta.prin.
def FI.principal : Kˣ →* FI K where
  toFun x := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
  map_one' := Units.ext FractionalIdeal.spanSingleton_one
  map_mul' _ _ := Units.ext (FractionalIdeal.spanSingleton_mul_spanSingleton ..).symm

/-- Principal divisor, on all field elements with dummy 0 at 0. -/
def divisor (x : K) : D K := if h : x = 0 then 0 else (FI.principal (Units.mk0 x h)).fac

lemma divisor_zero : divisor (0 : K) = 0 := dite_eq_left rfl

lemma fi_divisor (x : Kˣ) : (divisor (x : K)).fi = FI.principal x := by
  rw [divisor, dite_eq_right x.ne_zero, D.fi_fac]
  exact congrArg _ (Units.ext rfl)

lemma divisor_one : divisor (1 : K) = 0 := by
  simpa [D.fac_fi, FI.fac_one] using congrArg FI.fac (fi_divisor (1 : Kˣ))

lemma divisor_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    divisor (x*y) = divisor x + divisor y := by
  simp [divisor,hx,hy,Units.mk0_mul,FI.fac_mul]

lemma lat_iff {I : D K} {x : K} (hx : x ≠ 0) :
    x ∈ I.lat ↔ I ≤ divisor x := by
  rw [← D.fi_le, divisor, dite_eq_right hx, D.fi_fac]
  exact FractionalIdeal.spanSingleton_le_iff_mem.symm

lemma lat_zero {x : K} : x ∈ (0 : D K).lat ↔ ∃ y : 𝓞 K, (y : K) = x := by
  unfold D.lat
  rw [D.fi_zero]
  exact FractionalIdeal.mem_one_iff (𝓞 K)⁰

lemma divisor_int (x : 𝓞 K) : 0 ≤ divisor (x : K) := by
  by_cases h : (x : K) = 0
  · simp [h, divisor_zero]
  exact (lat_iff h).mp (lat_zero.mpr ⟨x,rfl⟩)

namespace V

variable (v : V K)

def ord (x : K) : ℤ := divisor x v

lemma ord_count {x : K} (hx : x ≠ 0) :
    v.ord x = FractionalIdeal.count K v (FractionalIdeal.spanSingleton _ x) := by
  rw [ord, divisor, dite_eq_right hx]
  rfl

omit [NumberField K] in
lemma atom_le {I : D K} (h : 0 ≤ I) : v.atom ≤ I ↔ 1 ≤ I v := by
  refine ⟨fun h ↦ by simpa [atom_apply] using h v, fun h' w ↦ ?_⟩
  rw [atom_apply]
  split
  · subst w; exact h'
  · exact h w

lemma mem_iff {x : 𝓞 K} (hx : (x : K) ≠ 0) :
    x ∈ v.asIdeal ↔ 0 < v.ord x := by
  have : (x : K) ∈ v.atom.lat ↔ x ∈ v.asIdeal := by
    unfold D.lat
    rw [D.fi_atom]
    refine (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰ (I := v.asIdeal)).trans
      ⟨?_, fun h ↦ ⟨x,h,rfl⟩⟩
    rintro ⟨y, hy, e⟩
    rwa [← Subtype.ext e]
  rw [← this, lat_iff hx, ord, Int.lt_iff_add_one_le, zero_add]
  exact v.atom_le (divisor_int x)

lemma ord_p_pos : 0 < v.ord v.p.val := by
  have ne : (v.p.val : K) ≠ 0 := Nat.cast_ne_zero.mpr v.p.prop.ne_zero
  simpa using (v.mem_iff (x := v.p.val) (by simpa using ne)).mp
    ((mem_asIdeal_natCast _ _).mpr dvd_rfl)

end V

def above (K : Type) [Field K] [NumberField K] (p : Nat.Primes) : Finset (V K) :=
  (divisor (p.val : K)).support.filter (fun v ↦ v.p = p)

lemma mem_above {p : Nat.Primes} {v : V K} : v ∈ above K p ↔ v.p = p := by
  simp only [above, Finset.mem_filter, Finsupp.mem_support_iff, and_iff_right_iff_imp]
  rintro rfl
  exact v.ord_p_pos.ne'

def overPrimes (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) : Finset (V K) :=
  S.biUnion (above K)

lemma mem_over {S : Finset Nat.Primes} {v : V K} : v ∈ overPrimes K S ↔ v.p ∈ S := by
  simp [overPrimes, mem_above]
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.Analytic.Hartley ====
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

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

lemma rdLog_nonneg : 0 ≤ rdLog K :=
  div_nonneg
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K)))
    (by positivity)

lemma deg_cast_pos : 0 < (finrank ℚ K : ℝ) := by
  exact_mod_cast (finrank_pos (R := ℚ) (M := K))

lemma exp_rdLog : Real.exp (finrank ℚ K * rdLog K) = |(discr K : ℝ)| := by
  change Real.exp (finrank ℚ K * (Real.log |(discr K : ℝ)| / finrank ℚ K)) = _
  rw [mul_div_cancel₀ _ (deg_cast_pos K).ne', Real.exp_log]
  exact abs_pos.mpr (by exact_mod_cast discr_ne_zero K)

end OAI.NumberTheory.RankCircuits
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.EC.Extend ====
section
/-!
# Extending embeddings

A little field theory over countable subfields of the complex numbers.
Includes extension of places via embeddings in ℂ and Cp.
-/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Cardinal

private lemma dense_le {X Y : Type} [MetricSpace Y] {f : X → Y}
    (hf : DenseRange f) (h : #X ≤ 𝔠) : #Y ≤ 𝔠 := by
  choose s hs using show ∀ y, ∃ s : ℕ → X, Filter.Tendsto (f ∘ s) Filter.atTop (nhds y) from by
    intro y
    obtain ⟨t,tin,ht⟩ := mem_closure_iff_seq_limit.mp (hf y)
    choose s hs using tin
    exact ⟨s,by rwa [show f ∘ s = t from funext hs]⟩
  have hi : Function.Injective s :=
    fun y z e => tendsto_nhds_unique (hs y) (e.symm ▸ hs z)
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right h).trans continuum_power_aleph0.le

lemma mk_Cp (p : Nat.Primes) : #(Cp p) = 𝔠 := by
  refine le_antisymm (dense_le (X:=PadicAlgCl p.val)
    UniformSpace.Completion.denseRange_coe ?_)
    (continuum_le_cardinal_of_nontriviallyNormedField _)
  exact (Algebra.IsAlgebraic.cardinalMk_le_max (Padic p.val) _).trans (max_le
    (dense_le (Padic.denseRange_ratCast p.val)
      (mk_le_aleph0.trans aleph0_lt_continuum.le)) aleph0_lt_continuum.le)

variable {K L M : Type}
  [Field L] [IsAlgClosed L]
  [Field M] [IsAlgClosed M]

/-- Extend a pair of embeddings of a countable ring in algebraically
closed fields of continuum cardinality, by transcendence bases. -/
lemma extend_pair_inj [CommRing K] [Nontrivial K] [Countable K]
    (i : K →+* L) (j : K →+* M)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hL : #L = 𝔠) (hM : #M = 𝔠) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := (faithfulSMul_iff_algebraMap_injective K L).mpr hi
  let := (faithfulSMul_iff_algebraMap_injective K M).mpr hj
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis K M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := by
    apply Cardinal.eq.mp
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ hs mk_le_aleph0 (by rw [hL]; exact aleph0_lt_continuum),
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ ht mk_le_aleph0 (by rw [hM]; exact aleph0_lt_continuum), hL,hM]
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap K _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

variable [Field K] [Countable K]

lemma extend_pair (i : K →+* ℂ) (j : K →+* ℂ) :
    ∃ g : ℂ ≃+* ℂ, ∀ x, g (i x) = j x :=
  extend_pair_inj i j i.injective j.injective mk_complex mk_complex

lemma extend_pair_Cp {p} (i : K →+* ℂ) (j : K →+* Cp p) :
    ∃ g : ℂ ≃+* Cp p, ∀ x, g (i x) = j x :=
  extend_pair_inj i j i.injective j.injective mk_complex (mk_Cp _)

instance (p) : Nonempty (ℂ ≃+* Cp p) :=
  (extend_pair_Cp (algebraMap ℚ ℂ) (algebraMap ℚ (Cp p))).nonempty

open Polynomial IntermediateField in
lemma exists_of_fixed (i : K →+* ℂ) {z : ℂ}
    (h : ∀ g : ℂ ≃+* ℂ, (∀ x, g (i x) = i x) → g z = z) :
    ∃ x, i x = z := by
  let := i.toAlgebra
  let := i.charZero
  have hz : IsAlgebraic K z := by
    by_contra e
    have e' : Transcendental K (z+1) :=
      fun ha => e (by simpa using ha.sub isAlgebraic_one)
    let : Countable K[X] := mk_le_aleph0_iff.mp
      (Polynomial.cardinalMk_le_max.trans (max_le mk_le_aleph0 le_rfl))
    obtain ⟨g,hg⟩ := extend_pair_inj
      (aeval (R:=K) z).toRingHom (aeval (R:=K) (z+1)).toRingHom
      (transcendental_iff_injective.mp e) (transcendental_iff_injective.mp e')
      mk_complex mk_complex
    have hx := h g (fun x => by simpa using! hg (C x))
    simpa [hx] using hg X
  let := adjoin.finiteDimensional hz.isIntegral
  let : Countable K⟮z⟯ := mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max K _).trans (max_le mk_le_aleph0 le_rfl))
  have e : K⟮z⟯ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← AlgHom.card _ _ ℂ, Fintype.card_eq_one_iff]
    refine ⟨K⟮z⟯.val, fun j => adjoin_algHom_ext _ ?_⟩
    intro u hu
    obtain rfl : z = u := (Set.mem_singleton_iff.mp hu).symm
    obtain ⟨g,hg⟩ := extend_pair K⟮z⟯.val.toRingHom j.toRingHom
    exact (hg _).symm.trans (h g fun x => (hg (algebraMap K _ x)).trans (j.commutes x))
  exact (e ▸ mem_adjoin_simple_self _ _ : z ∈ (⊥ : IntermediateField K ℂ))

end OAI.NumberTheory.RankCircuits.EC
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.Place.Frobenius ====
section
section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module
variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
abbrev IsInertia (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop := Conjectures.Bsd.ShaAvCoarseV1.IsInertia v σ
abbrev IsFrobenius (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop := Conjectures.Bsd.ShaAvCoarseV1.IsFrobenius v σ
def frobeniusAt (v : FinEmb K p) : Gal(K/ℚ) := Classical.epsilon (IsFrobenius v)
end OAI.NumberTheory.RankCircuits
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.Place.Height ====
section
section
namespace OAI.NumberTheory.RankCircuits
variable {K : Type*} [Field K]
theorem Place.arch_abs (σ : Arch K) (x : K) : (Place.arch σ).abs x = ‖σ x‖ := rfl
theorem Place.fin_abs (e : FinPlace K) (x : K) : (Place.fin e).abs x = ‖e.2 x‖ := rfl
variable [NumberField K]
def ht (x : K) : ℝ := psum (fun v => Real.posLog (v.abs x))
end OAI.NumberTheory.RankCircuits
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.XL.North.Sky ====
section
/-!
# Base fields for XL

Convenient choices of fields and embeddings, especially local-global
compatibility. No need for a topology/absolute value on the global
algebraic closure QB: use embeddings at places.
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North

/-- Global Qbar. -/
def QB : Type := AlgebraicClosure ℚ

instance : Field QB := inferInstanceAs (Field (AlgebraicClosure ℚ))
instance : CharZero QB := inferInstanceAs (CharZero (AlgebraicClosure ℚ))
instance : IsAlgClosure ℚ QB := by
  convert! AlgebraicClosure.instIsAlgClosure ℚ
instance : IsAlgClosed QB := IsAlgClosure.isAlgClosed ℚ

open Cardinal in
instance : Countable QB := mk_le_aleph0_iff.mp <| by
  simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ QB

instance : Algebra QB ℂ := (IsAlgClosed.lift : QB →ₐ[ℚ] ℂ).toRingHom.toAlgebra

abbrev arch : QB →+* ℂ := algebraMap QB ℂ

/-- Algebraic closure of ℚp. -/
def QL (p : Nat.Primes) : Type := PadicAlgCl p

variable (p : Nat.Primes)

instance : NontriviallyNormedField (QL p) :=
  inferInstanceAs (NontriviallyNormedField (PadicAlgCl p))
instance : CharZero (QL p) := inferInstanceAs (CharZero (PadicAlgCl p))
instance : NormedAlgebra ℚ_[p] (QL p) :=
  inferInstanceAs (NormedAlgebra ℚ_[p] (PadicAlgCl p))
instance : IsAlgClosure ℚ_[p] (QL p) := inferInstanceAs (IsAlgClosure ℚ_[p] (PadicAlgCl p))
instance : IsAlgClosed (QL p) := IsAlgClosure.isAlgClosed ℚ_[p]
instance : IsUltrametricDist (QL p) := inferInstanceAs (IsUltrametricDist (PadicAlgCl p))

instance : Algebra ℤ_[p] (QL p) :=
  Algebra.compHom (QL p) (algebraMap ℤ_[p] ℚ_[p])

instance : IsScalarTower ℤ_[p] ℚ_[p] (QL p) := IsScalarTower.of_algebraMap_eq fun _ => rfl

open Cardinal Filter Topology

lemma mk_closure_le_pow {A B : Type} [MetricSpace B]
    (i : A → B) (hi : DenseRange i) : #B ≤ #A ^ ℵ₀ := by
  have (b : B) : ∃ s : ℕ → A, Tendsto (i ∘ s) atTop (𝓝 b) := by
    obtain ⟨t, h, ht⟩ := mem_closure_iff_seq_limit.mp (hi b)
    choose s hs using h
    exact ⟨s, by rw [show i ∘ s = t from funext hs]; exact ht⟩
  choose s hs using this
  have hinj : Function.Injective s :=
    fun x y h => tendsto_nhds_unique (hs x) (h.symm ▸ hs y)
  simpa using mk_le_of_injective hinj

lemma mk_padic : #ℚ_[p] = 𝔠 := by
  apply le_antisymm _ (continuum_le_cardinal_of_nontriviallyNormedField _)
  simpa using mk_closure_le_pow _ (Padic.denseRange_ratCast p)

lemma mk_QL : #(QL p) = 𝔠 := by
  apply le_antisymm
  · simpa only [mk_padic p, max_eq_left aleph0_lt_continuum.le] using
      Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (QL p)
  rw [← mk_padic p]
  exact mk_le_of_injective (algebraMap ℚ_[p] (QL p)).injective

lemma sky_isomorphism {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (h : #K = 𝔠) : Nonempty (ℂ ≃ₐ[ℚ] K) := by
  obtain ⟨e⟩ : Nonempty (ℂ ≃+* K) :=
    IsAlgClosed.ringEquiv_of_equiv_of_charZero (by simp [aleph0_lt_continuum]) (Cardinal.eq.mp (by simp [h]))
  exact ⟨{ e with commutes' := fun r => by simp }⟩

def beam : ℂ ≃ₐ[ℚ] QL p := (sky_isomorphism (mk_QL p)).some

instance : Algebra QB (QL p) :=
  ((beam p).toAlgHom.toRingHom.comp arch).toAlgebra

abbrev via : QB →+* QL p := algebraMap QB (QL p)

lemma beam_arch (x : QB) : beam p (arch x) = via p x := by rfl
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.XL.Seed.Approx ====
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-! Ultrametric inequality and approximation. -/

variable {K : Type} [Field K] [NumberField K]

variable {x y : K}

lemma divisor_inv (x : K) : divisor x⁻¹ = -divisor x := by
  by_cases h : x = 0
  · simp [h, divisor_zero]
  rw [eq_neg_iff_add_eq_zero, ← divisor_mul (inv_ne_zero h) h, inv_mul_cancel₀ h, divisor_one]

lemma divisor_div (hx : x ≠ 0) (hy : y ≠ 0) :
    divisor (x/y) = divisor x - divisor y := by
  rw [div_eq_mul_inv, divisor_mul hx (inv_ne_zero hy), divisor_inv, sub_eq_add_neg]

lemma divisor_pow (x : K) (n : ℕ) : divisor (x^n) = n • divisor x := by
  induction n with
  | zero => simp [divisor_one]
  | succ n ih =>
    by_cases h : x = 0
    · simp [h, divisor_zero]
    rw [pow_succ,divisor_mul (pow_ne_zero _ h) h,ih,succ_nsmul]

lemma divisor_zpow (x : K) (n : ℤ) : divisor (x^n) = n • divisor x := by
  cases n with
  | ofNat n => simp [divisor_pow]
  | negSucc n => simp [divisor_pow,divisor_inv]

lemma divisor_neg (x : K) : divisor (-x) = divisor x := by
  ext v
  have h := congrArg (fun I : D K ↦ I v)
    (congrArg divisor (neg_sq x))
  simp only [divisor_pow, Finsupp.smul_apply] at h
  simpa [nsmul_eq_mul] using h

namespace V

def Halo (v : V K) (n : ℤ) (x : K) : Prop :=
  x ≠ 0 → n ≤ divisor x v

def At (v : V K) (n : ℤ) (x : K) : Prop :=
  x ≠ 0 ∧ divisor x v = n

variable {v : V K} {m n : ℤ}

lemma zero_halo (v : V K) (n : ℤ) : v.Halo n 0 := fun ne ↦ (ne rfl).elim
lemma self_halo (v : V K) (x : K) : v.Halo (divisor x v) x := fun _ ↦ le_rfl

lemma Halo.mono (hx : v.Halo n x) (h : m ≤ n) : v.Halo m x := fun ne ↦ h.trans (hx ne)
lemma At.halo (hx : v.At n x) : v.Halo n x := hx.2 ▸ v.self_halo x

lemma lat {I : D K} : x ∈ I.lat ↔ ∀ v : V K, v.Halo (I v) x := by
  by_cases h : x = 0
  · simp [h, zero_halo]
  rw [lat_iff h]
  exact ⟨fun h v _ ↦ h v, fun hx v ↦ hx v h⟩

lemma Halo.add (hx : v.Halo n x) (hy : v.Halo n y) : v.Halo n (x+y) := by
  by_cases h : x = 0
  · simpa [h] using hy
  by_cases h' : y = 0
  · simpa [h'] using hx
  have : x+y ∈ D.lat (divisor x ⊓ divisor y) :=
    (add_mem ((lat_iff h).mpr inf_le_left) ((lat_iff h').mpr inf_le_right))
  exact (lat.mp this v).mono (le_min (hx h) (hy h'))

lemma Halo.neg (hx : v.Halo n x) : v.Halo n (-x) := by simpa [Halo, divisor_neg]
lemma Halo.sub (hx : v.Halo n x) (hy : v.Halo n y) : v.Halo n (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Halo.mul (hx : v.Halo m x) (hy : v.Halo n y) : v.Halo (m+n) (x*y) := by
  intro h
  obtain ⟨nx,ny⟩ := mul_ne_zero_iff.mp h
  rw [divisor_mul nx ny]
  exact add_le_add (hx nx) (hy ny)

lemma At.mul (hx : v.At m x) (hy : v.At n y) : v.At (m+n) (x*y) :=
  ⟨mul_ne_zero hx.1 hy.1, by rw [divisor_mul hx.1 hy.1,Finsupp.add_apply,hx.2,hy.2]⟩

lemma At.inv (hx : v.At m x) : v.At (-m) x⁻¹ :=
  ⟨inv_ne_zero hx.1, by rw [divisor_inv,Finsupp.neg_apply,hx.2]⟩

lemma At.div (hx : v.At m x) (hy : v.At n y) : v.At (m-n) (x/y) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

lemma Halo.div (hx : v.Halo m x) (hy : v.At n y) : v.Halo (m-n) (x/y) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.halo

lemma one_at (v : V K) : v.At 0 1 := ⟨one_ne_zero, by simp [divisor_one]⟩

lemma Halo.at_iff (hx : v.Halo m x) : v.At m x ↔ ¬ v.Halo (m+1) x := by
  simp only [Halo, At, not_forall, not_le, Int.lt_add_one_iff, exists_prop]
  exact ⟨fun h ↦ ⟨h.1,h.2.le⟩, fun h ↦ ⟨h.1,h.2.antisymm (hx h.1)⟩⟩

lemma At.close (hx : v.At m x) (hy : v.Halo n (y-x)) (h : m < n) : v.At m y := by
  have : v.Halo m y := by simpa using (hy.mono h.le).add hx.halo
  rw [this.at_iff]
  refine fun h' ↦ hx.halo.at_iff.mp hx ?_
  simpa using h'.sub (hy.mono h)

lemma exists_at (v : V K) (m : ℤ) : ∃ x, v.At m x := by
  let i (n : ℤ) : D K := Finsupp.single v n
  have : ¬ (i m).lat ≤ (i (m+1)).lat := by
    rw [D.lat_le]
    intro h
    simpa [i] using h v
  obtain ⟨x,hx,ne⟩ := Set.not_subset.mp this
  have h := lat.mp hx
  have : v.Halo m x := by simpa [i] using h v
  refine ⟨x,this.at_iff.mpr fun h' ↦ ne (lat.mpr fun w ↦ ?_)⟩
  by_cases he : v = w
  · subst w; simpa [i] using h'
  · simpa [i,he] using h w

end V

namespace D

lemma mul_lat {I J : D K} (hx : x ∈ I.lat) (hy : y ∈ J.lat) :
    x*y ∈ lat (I+J) :=
  V.lat.mpr fun v ↦ (V.lat.mp hx v).mul (V.lat.mp hy v)

lemma exists_ne (I : D K) : ∃ x ∈ I.lat, x ≠ 0 := by
  by_contra! h
  exact I.fi.ne_zero (bot_unique fun _ hx ↦ by rw [h _ hx]; exact FractionalIdeal.zero_mem _)

open scoped nonZeroDivisors in
lemma split {I J : D K} (hx : x ∈ lat (I ⊓ J)) : ∃ y ∈ I.lat, ∃ z ∈ J.lat, y+z = x := by
  have hne : I.fi.val ⊔ J.fi.val ≠ 0 := fun h ↦ I.fi.ne_zero
    (bot_unique (le_sup_left.trans (le_of_eq h)))
  let U : FI K := Units.mk0 _ hne
  have le : U.fac ≤ I ⊓ J := le_inf
    (by rw [← fi_le,fi_fac]; exact (le_sup_left (α := FractionalIdeal (𝓞 K)⁰ K)))
    (by rw [← fi_le,fi_fac]; exact (le_sup_right (α := FractionalIdeal (𝓞 K)⁰ K)))
  have h := lat_le.mpr le hx
  rw [lat,fi_fac] at h
  exact (Submodule.mem_sup (p := (I.fi.val : Submodule (𝓞 K) K))
    (p' := (J.fi.val : Submodule (𝓞 K) K))).mp h

end D

private lemma singleApprox (I : D K) (v : V K) (x : K) :
    ∃ z, v.Halo (I v) (z-x) ∧ ∀ w : V K, w ≠ v → w.Halo (I w) z := by
  let A := I.update v (divisor x v)
  let B := (divisor x).update v (I v)
  have : x ∈ D.lat (A ⊓ B) := V.lat.mpr fun w ↦ (w.self_halo x).mono (by
    by_cases h : w = v <;> simp [A,B,h])
  obtain ⟨z,hz,y,hy,e⟩ := D.split this
  refine ⟨z, ?_, fun w h ↦ by simpa [A,h] using V.lat.mp hz w⟩
  rw [show z-x = -y by rw [← e]; abel]
  simpa [B] using (V.lat.mp hy v).neg

lemma approxD (I : D K) (t : Finset (V K)) (a : V K → K) :
    ∃ x : Kˣ, (∀ v ∈ t, v.Halo (I v) ((x : K)-a v)) ∧
      ∀ v : V K, v ∉ t → v.Halo (I v) x := by
  have aux : ∃ x : K, (∀ v ∈ t, v.Halo (I v) (x-a v)) ∧
      ∀ v : V K, v ∉ t → v.Halo (I v) x := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp [V.zero_halo]⟩
    | insert v t hv ih =>
      obtain ⟨x,hx,hx'⟩ := ih
      obtain ⟨y,hy,hy'⟩ := singleApprox I v (a v)
      refine ⟨x+y,fun w hw ↦ ?_,fun w hw ↦ ?_⟩
      · rcases Finset.mem_insert.mp hw with rfl|h
        · rw [add_sub_assoc]
          exact (hx' w hv).add hy
        · rw [add_comm,add_sub_assoc]
          exact (hy' w (by rintro rfl; contradiction)).add (hx w h)
      · simp only [Finset.mem_insert,not_or] at hw
        exact (hx' w hw.2).add (hy' w hw.1)
  obtain ⟨x,hx,hx'⟩ := aux
  by_cases h : x = 0
  · subst x
    obtain ⟨y,hy,ne⟩ := I.exists_ne
    refine ⟨Units.mk0 y ne, fun v hv ↦ ?_, fun v _ ↦ V.lat.mp hy v⟩
    simpa [sub_eq_add_neg] using (V.lat.mp hy v).add (hx v hv)
  exact ⟨Units.mk0 x h,hx,hx'⟩

section
omit [NumberField K]

def D.fill (I : D K) (t : Finset (V K)) (m : V K → ℤ) : D K :=
  Finsupp.ofSupportFinite (fun v ↦ if v ∈ t then m v else I v)
    ((t ∪ I.support).finite_toSet.subset (by intro v; simp; split <;> simp_all))

lemma D.fill_apply (I : D K) (t : Finset (V K)) (m : V K → ℤ) (v : V K) :
    I.fill t m v = if v ∈ t then m v else I v := rfl
end

/-- Approximation with integrality constraint outside. -/
lemma approximate (I : D K) (t : Finset (V K)) (a : V K → K) (m : V K → ℤ) :
    ∃ x : Kˣ, (∀ v ∈ t, v.Halo (m v) ((x : K)-a v)) ∧
      ∀ v ∉ t, I v ≤ divisor (x : K) v := by
  obtain ⟨x,h,h'⟩ := approxD (I.fill t m) t a
  exact ⟨x,fun v hv ↦ by simpa [D.fill_apply,hv] using h v hv,
    fun v hv ↦ by simpa [D.fill_apply,hv] using h' v hv x.ne_zero⟩

lemma hit (I : D K) (t : Finset (V K)) :
    ∃ x : Kˣ, I ≤ divisor (x : K) ∧ ∀ v ∈ t, divisor (x : K) v = I v := by
  choose a ha using (fun v : V K ↦ v.exists_at (I v))
  obtain ⟨x,h,h'⟩ := approximate I t a (fun v ↦ I v + 1)
  have e := fun v hv ↦ ((ha v).close (h v hv) (by simp)).2
  refine ⟨x,fun v ↦ ?_,e⟩
  by_cases hv : v ∈ t
  · exact (e v hv).ge
  exact h' v hv
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaFiniteness.Green.Galois ====
section
/-!
# Field theory in ℂ

Extension over a possibly uncountable subfield. For extension over a
countable subfield into Cp see OAI.NumberTheory.RankCircuits.EC.Extend.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Cardinal IntermediateField

-- Adapted from OAI.NumberTheory.RankCircuits.EC.extend_pair_inj; compare relative
-- transcendence degrees instead of absolute cardinalities.
private lemma extendCore {F R L M : Type}
    [Field F] [CommRing R] [Algebra F R] [Nontrivial R]
    [Field L] [IsAlgClosed L] [Algebra F L]
    [Field M] [IsAlgClosed M] [Algebra F M]
    (h : Algebra.trdeg F R < ℵ₀) (h' : Algebra.trdeg F L = Algebra.trdeg F M)
    (i : R →ₐ[F] L) (j : R →ₐ[F] M) (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  let := i.toRingHom.toAlgebra
  let := j.toRingHom.toAlgebra
  let := (faithfulSMul_iff_algebraMap_injective R L).mpr hi
  let := (faithfulSMul_iff_algebraMap_injective R M).mpr hj
  have : IsScalarTower F R L := .of_algebraMap_eq fun x => (i.commutes x).symm
  have : IsScalarTower F R M := .of_algebraMap_eq fun x => (j.commutes x).symm
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.mp (Cardinal.eq_of_add_eq_add_left
    (by rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg, trdeg_add_eq, trdeg_add_eq, h']) h)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap R _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

variable {K : Amb}

/-- Conjugacy, over an arbitrary base. -/
lemma extendAlg {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (i j : L →ₐ[K] ℂ) :
    ∃ g : AutC, Fixes g K ∧ ∀ x, g (i x) = j x := by
  obtain ⟨g,hg⟩ := extendCore (by rw [trdeg_eq_zero]; exact aleph0_pos) rfl i j i.injective j.injective
  refine ⟨g, fun z hz => ?_, hg⟩
  simpa using hg (algebraMap K _ ⟨z,hz⟩)

-- Also useful to detect algebraicity by orbit finiteness.
open Polynomial in
lemma extendTrans {z z' : ℂ} (hz : Transcendental K z) (hz' : Transcendental K z') :
    ∃ g : AutC, Fixes g K ∧ g z = z' := by
  obtain ⟨g,hg⟩ := extendCore (by simp) rfl (aeval z) (aeval z')
    (transcendental_iff_injective.mp hz) (transcendental_iff_injective.mp hz')
  refine ⟨g, fun w hw => ?_, by simpa using hg X⟩
  simpa using hg (C ⟨w,hw⟩)

lemma isAlgebraic_of_finite_orbit {z : ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : AutC, Fixes g K → g z ∈ s) : IsAlgebraic K z := by
  by_contra hz
  apply Set.infinite_range_of_injective (f := fun n : ℕ => z+n) (by intro m n; simp)
  refine hs.subset ?_
  rintro _ ⟨n,rfl⟩
  change z+n ∈ s
  have hn : IsAlgebraic K (n:ℂ) := mem_algebraicClosure_iff.mp ((algebraicClosure K ℂ).natCast_mem n)
  obtain ⟨g,hg,e⟩ := extendTrans hz (z' := z+n) fun he =>
    hz (by simpa using he.sub hn)
  exact e ▸ h _ hg

lemma mem_iff_fixed {z : ℂ} :
    z ∈ K ↔ ∀ g : AutC, Fixes g K → g z = z := by
  refine ⟨fun hz _ hg => hg _ hz, fun h => ?_⟩
  let := adjoin.finiteDimensional (isAlgebraic_of_finite_orbit (Set.finite_singleton z) h).isIntegral
  have e : K⟮z⟯ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← AlgHom.card _ _ ℂ, Fintype.card_eq_one_iff]
    refine ⟨K⟮z⟯.val, fun j => adjoin_algHom_ext _ ?_⟩
    rintro u (rfl : u = z)
    obtain ⟨g,hg,hj⟩ := extendAlg K⟮u⟯.val j
    exact (hj _).symm.trans (h g hg)
  obtain ⟨x,rfl⟩ := (e ▸ mem_adjoin_simple_self _ _ : z ∈ (⊥ : IntermediateField K ℂ))
  exact x.property

/-- Invariants; no closure assumption needed. -/
def invariants (s : Set AutC) : Amb where
  carrier := {x | ∀ g ∈ s, g x = x}
  zero_mem' := fun _ _ => map_zero _
  one_mem' := fun _ _ => map_one _; add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  mul_mem' hx hy g hg := by rw [map_mul, hx g hg, hy g hg]
  inv_mem' _ hx g hg := by rw [map_inv₀, hx g hg]
  algebraMap_mem' x g _ := by simp

lemma mem_invariants {s : Set AutC} {x} :
    x ∈ invariants s ↔ ∀ g ∈ s, g x = x := Iff.rfl

variable {L : Amb} {g h : AutC}

lemma fixes_iff_le : Fixes g K ↔ K ≤ invariants {g} := by
  simp [Fixes, Conjectures.Bsd.ShaAvCoarseV1.Fixes, IsConcreteLE.le_iff, mem_invariants]

lemma fixes_bot (g : AutC) : Fixes g ⊥ := fixes_iff_le.mpr bot_le

lemma fixes_sup : Fixes g (K ⊔ L) ↔ Fixes g K ∧ Fixes g L := by
  simp [fixes_iff_le]

lemma fixes_adjoin {s : Set ℂ} :
    Fixes g (adjoin ℚ s) ↔ ∀ x ∈ s, g x = x := by
  simp [fixes_iff_le, adjoin_le_iff, Set.subset_def, mem_invariants]

lemma Fixes.mono (hg : Fixes g L) (e : K ≤ L) : Fixes g K :=
  fun x hx => hg x (e hx)

lemma Fixes.sup (hg : Fixes g K) (hg' : Fixes g L) : Fixes g (K ⊔ L) :=
  fixes_sup.mpr ⟨hg,hg'⟩

lemma Fixes.one (K : Amb) : Fixes 1 K := fun _ _ => rfl

lemma Fixes.mul (hg : Fixes g K) (hh : Fixes h K) : Fixes (g*h) K :=
  fun x hx => (congrArg g (hh x hx)).trans (hg x hx)

lemma Fixes.inv (hg : Fixes g K) : Fixes g⁻¹ K :=
  fun x hx => g.injective ((g.apply_symm_apply x).trans (hg x hx).symm)

lemma map_mem_alg (g : AutC) {x} : g x ∈ alg ↔ x ∈ alg :=
  map_mem_algebraicClosure_iff g.toRingHom.toRatAlgHom

lemma exists_rat_of_fixed {z : ℂ} (h : ∀ g : AutC, g z = z) :
    ∃ q : ℚ, ↑q = z :=
  mem_iff_fixed (K := ⊥) |>.mpr fun g _ => h g

end OAI.NumberTheory.ShaFiniteness
end
end
end


end Conjectures.Bsd.ShaAvApproxP257S1Pads
