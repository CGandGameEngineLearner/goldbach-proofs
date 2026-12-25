import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1

/-!
Isolated port part 1/5 (29 upstream modules).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarsePoincareDescent

namespace OAI.NumberTheory.ShaFiniteness
abbrev Amb := Conjectures.Bsd.ShaAvCoarseV1.Amb
abbrev AutC := Conjectures.Bsd.ShaAvCoarseV1.AutC
abbrev alg : Amb := Conjectures.Bsd.ShaAvCoarseV1.alg
abbrev Fixes (g : AutC) (K : Amb) : Prop := Conjectures.Bsd.ShaAvCoarseV1.Fixes g K
end OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.ShaFiniteness
abbrev Pad (p : Nat.Primes) := Conjectures.Bsd.ShaAvCoarseV1.Pad p
abbrev padRes (K : Amb) {p : Nat.Primes} (e : Pad p) := Conjectures.Bsd.ShaAvCoarseV1.padRes K e
abbrev padMap {p : Nat.Primes} (e : Pad p) := Conjectures.Bsd.ShaAvCoarseV1.padMap e
abbrev padQ {p : Nat.Primes} (e : Pad p) : Amb := Conjectures.Bsd.ShaAvCoarseV1.padQ e
abbrev padContact {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (v w : OAI.NumberTheory.RankCircuits.FinEmb K p) : ℝ :=
  Conjectures.Bsd.ShaAvCoarseV1.padContact v w
abbrev localDiffAt {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (v : OAI.NumberTheory.RankCircuits.FinEmb K p) : ℝ :=
  Conjectures.Bsd.ShaAvCoarseV1.localDiffAt v
abbrev localDiff (K : Amb) [NumberField K] {p : Nat.Primes} (e : Pad p) : ℝ :=
  Conjectures.Bsd.ShaAvCoarseV1.localDiff K e
end OAI.NumberTheory.ShaFiniteness

-- === BEGIN OAI.Algebra.Order.MultiplicationBounds ===
section
/-! Multiplicative bounds obtained by comparing one factor with (1). -/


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
-- === END OAI.Algebra.Order.MultiplicationBounds ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Mist.Absolute ===
section
/-! Mist trigger rules for `v x`, where `v` is an absolute value on a field. -/


namespace OAI.NumberTheory.RankCircuits.Mist

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K)

class Ultra : Prop where
  na : IsNonarchimedean v

namespace Abs

lemma basic : 0 ≤ v x ∧ (v x = 0 ↔ x = 0) :=
  ⟨v.nonneg _, v.eq_zero⟩
lemma zero : v 0 = 0 := map_zero _
lemma one : v 1 = 1 := map_one _
lemma neg : v (-x) = v x := v.map_neg _
lemma mul : v (x*y) = v x * v y := map_mul _ _ _
lemma div : v (x/y) = v x / v y := map_div₀ _ _ _
lemma inv : v x⁻¹ = (v x)⁻¹ := map_inv₀ _ _
lemma pow (n : ℕ) : v (x^n) = v x ^ n := map_pow _ _ _
lemma zpow (n : ℤ) : v (x^n) = v x ^ n := map_zpow₀ _ _ _

end Abs

namespace Ultra

variable [Ultra v]

lemma nat (n : ℕ) : v (n:K) ≤ 1 := na.apply_natCast_le_one (by simp) (map_one _)
lemma int (n : ℤ) : v (n:K) ≤ 1 := na.apply_intCast_le_one (by simp) (map_one _) v.map_neg
lemma num (n : ℕ) [Nat.AtLeastTwo n] : v (OfNat.ofNat n) ≤ 1 :=
  nat v n

lemma add :
    (v (x+y) ≤ v x ∨ v y = v (x+y)) ∧
    (v y ≤ v (x+y) ∨ v x = v y) ∧
    (v x ≤ v y ∨ v (x+y) = v x) := by
  rcases eq_or_ne (v x) (v y) with h | h
  · exact ⟨.inl ((na x y).trans (by rw [h]; exact max_le le_rfl le_rfl)),.inr h,.inl h.le⟩
  · rw [na.add_eq_max_of_ne v.map_neg h]
    rcases le_total (v x) (v y) with e|e
    · rw [max_eq_right e]
      exact ⟨.inr rfl,.inl le_rfl,.inl e⟩
    · rw [max_eq_left e]
      exact ⟨.inl le_rfl,.inl e,.inr rfl⟩

lemma sub :
    (v (x-y) ≤ v x ∨ v y = v (x-y)) ∧
    (v y ≤ v (x-y) ∨ v x = v y) ∧
    (v x ≤ v y ∨ v (x-y) = v x) := by
  simpa only [sub_eq_add_neg,v.map_neg] using add v x (-y)

end Ultra
end OAI.NumberTheory.RankCircuits.Mist
end
-- === END OAI.NumberTheory.RankCircuits.Mist.Absolute ===

namespace OAI.NumberTheory.RankCircuits
scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
abbrev Cp (p : Nat.Primes) := PadicComplex p.val
abbrev Arch (K : Type*) [Field K] := Conjectures.Bsd.ShaAvCoarseV1.Arch K
abbrev FinEmb (K : Type*) [Field K] (p : Nat.Primes) := K →+* Cp p
abbrev FinPlace (K : Type*) [Field K] := Σ p : Nat.Primes, FinEmb K p
end OAI.NumberTheory.RankCircuits

-- === BEGIN OAI.NumberTheory.RankCircuits.XL.North.Prime ===
section
/-! XL indexed by primes of ℕ. -/

namespace OAI.NumberTheory.RankCircuits.XL

scoped instance primeFact (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩
end OAI.NumberTheory.RankCircuits.XL
end
-- === END OAI.NumberTheory.RankCircuits.XL.North.Prime ===

-- === BEGIN OAI.NumberTheory.RankCircuits.XL.Seed.Place ===
section
/- This construction uses Mathlib’s fractional ideals. -/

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

@[simp] lemma fac_one : fac (1 : FI K) = 0 := Finsupp.ext fun _ ↦ count_one ..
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

@[simp] lemma fac_fi (J : D K) : J.fi.fac = J := (FI.surj J).choose_spec
@[simp] lemma fi_fac (I : FI K) : I.fac.fi = I := FI.fac_inj (fac_fi _)

@[simp] lemma fi_zero : (0 : D K).fi = 1 := FI.fac_inj (by simp)
lemma fi_add (I J : D K) : fi (I + J) = fi I * fi J := FI.fac_inj (by simp [FI.fac_mul])
lemma fi_neg (I : D K) : fi (-I) = I.fi⁻¹ := FI.fac_inj (by simp [FI.fac_inv])
lemma fi_sub (I J : D K) : fi (I-J) = fi I / fi J := by
  rw [sub_eq_add_neg,fi_add,fi_neg,div_eq_mul_inv]

lemma fi_atom (v : V K) : v.atom.fi = v.atomFI := FI.fac_inj (by simp [v.atomFI_fac])

local instance : MulLeftMono (FI K) :=
  ⟨fun _ _ _ h ↦ FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦
   FractionalIdeal.mul_mem_mul hx (h hy)⟩
local instance : MulRightMono (FI K) :=
  ⟨fun _ _ _ h ↦ FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦
   FractionalIdeal.mul_mem_mul (h hx) hy⟩

lemma fi_int {I : D K} (h : 0 ≤ I) : I.fi ≤ 1 :=
  pos_ind (motive := fun J ↦ J.fi ≤ 1) h (by simp)
    (by intros; rw [fi_add]; exact mul_le_one' (by assumption) (by assumption))
    (fun v _ ↦ by rw [fi_atom]; exact v.atomFI_le)

@[simp] lemma fi_le {I J : D K} : I.fi ≤ J.fi ↔ J ≤ I := by
  refine ⟨fun h ↦ by simpa using FI.fac_anti h, fun h ↦ ?_⟩
  have := fi_int (sub_nonneg.mpr h)
  rwa [fi_sub, div_le_one'] at this

/-- Corresponding fractional ideal as a lattice predicate (additive subgroup). -/
def lat (J : D K) : AddSubgroup K := (J.fi.val : Submodule (𝓞 K) K).toAddSubgroup

@[simp] lemma lat_le {I J : D K} : I.lat ≤ J.lat ↔ J ≤ I := fi_le
end D

-- As in Zeta.prin.
def FI.principal : Kˣ →* FI K where
  toFun x := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
  map_one' := Units.ext FractionalIdeal.spanSingleton_one
  map_mul' _ _ := Units.ext (FractionalIdeal.spanSingleton_mul_spanSingleton ..).symm

/-- Principal divisor, on all field elements with dummy 0 at 0. -/
def divisor (x : K) : D K := if h : x = 0 then 0 else (FI.principal (Units.mk0 x h)).fac

@[simp] lemma divisor_zero : divisor (0 : K) = 0 := dite_eq_left rfl

lemma fi_divisor (x : Kˣ) : (divisor (x : K)).fi = FI.principal x := by
  rw [divisor, dite_eq_right x.ne_zero, D.fi_fac]
  exact congrArg _ (Units.ext rfl)

@[simp] lemma divisor_one : divisor (1 : K) = 0 := by
  simpa using congrArg FI.fac (fi_divisor (1 : Kˣ))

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
  · simp [h]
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

@[simp] lemma mem_above {p : Nat.Primes} {v : V K} : v ∈ above K p ↔ v.p = p := by
  simp only [above, Finset.mem_filter, Finsupp.mem_support_iff, and_iff_right_iff_imp]
  rintro rfl
  exact v.ord_p_pos.ne'

def placesOver (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) : Finset (V K) :=
  S.biUnion (above K)

@[simp] lemma mem_over {S : Finset Nat.Primes} {v : V K} : v ∈ placesOver K S ↔ v.p ∈ S := by
  simp [placesOver]
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
-- === END OAI.NumberTheory.RankCircuits.XL.Seed.Place ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Basic ===
section
/-!
# Classical projective geometry over the complex field

We work directly on points, retaining normalized homogeneous coordinates.
This file contains the lightweight core only.
-/

noncomputable section

private abbrev _pv_nhds {α : Type*} [TopologicalSpace α] := @nhds α _
private abbrev _pv_IsClosed {α : Type*} [TopologicalSpace α] := @IsClosed α _
private abbrev _pv_IsOpen {α : Type*} [TopologicalSpace α] := @IsOpen α _
private abbrev _pv_Dense {α : Type*} [TopologicalSpace α] := @Dense α _
private abbrev _pv_closure {α : Type*} [TopologicalSpace α] := @closure α _
private abbrev _pv_Irred (α : Type*) [TopologicalSpace α] := @IrreducibleSpace α _

namespace SAV

/-- First nonzero coordinate is 1. -/
def PV.Normalized {ι : Type} [LinearOrder ι] (u : ι → ℂ) : Prop :=
  ∃ i, u i = 1 ∧ ∀ j < i, u j = 0

/-- Classical projective algebraic set over ℂ (not assumed irreducible). -/
structure PV where
  pts : Type
  ι : Type
  [fin : Fintype ι]
  [ord : LinearOrder ι]
  coord : pts → ι → ℂ
  coord_injective : Function.Injective coord
  normalized : ∀ x, PV.Normalized (coord x)
  cut : ∀ {u}, PV.Normalized u →
    (∀ (d : ℕ) (P : MvPolynomial ι ℂ), P.IsHomogeneous d →
      (∀ x, P.eval (coord x) = 0) → P.eval u = 0) →
    ∃ x, coord x = u

namespace PV

instance instPVFin (X : PV) : Fintype X.ι := X.fin
instance instPVOrd (X : PV) : LinearOrder X.ι := X.ord

instance : CoeSort PV Type := ⟨pts⟩

variable (X Y : PV)

def lead (x : X) : X.ι :=
  (X.normalized x).choose

abbrev var (i : X.ι) (x : X) : ℂ := X.coord x i

/-- Evaluate on normalized coordinates. -/
def ev : MvPolynomial X.ι ℂ →ₐ[ℂ] (X → ℂ) :=
  AlgHom.pi fun x => MvPolynomial.aeval (X.coord x)

/-- Homogeneous polynomials as functions on normalized coordinates. -/
def forms (d : ℕ) : Submodule ℂ (X → ℂ) :=
  (MvPolynomial.homogeneousSubmodule X.ι ℂ d).map X.ev.toLinearMap

/-- Ideal of the punctured cone. -/
def I : Ideal (MvPolynomial X.ι ℂ) :=
  ⨅ x : X, ⨅ c : ℂ, RingHom.ker (MvPolynomial.eval (c • X.coord x))

/-- Zariski topology; not an instance. Product topology is not Zariski. -/
def top : TopologicalSpace X :=
  TopologicalSpace.generateFrom {s | ∃ d f, f ∈ X.forms d ∧ s = Function.support f}

protected abbrev nhds (x : X) : Filter X := @_pv_nhds _ X.top x

protected abbrev IsClosed (s : Set X) : Prop := @_pv_IsClosed _ X.top s

protected abbrev IsOpen (s : Set X) : Prop := @_pv_IsOpen _ X.top s

protected abbrev Dense (s : Set X) : Prop := @_pv_Dense _ X.top s

protected abbrev closure (s : Set X) : Set X := @_pv_closure _ X.top s

abbrev Irred : Prop := @_pv_Irred _ X.top

/-- Regularity of a scalar function at a point. -/
def RegAt (x : X) (f : X → ℂ) : Prop :=
  ∃ d g, g ∈ X.forms d ∧ g x ≠ 0 ∧ g * f ∈ X.forms d

/-- Regularity of a map. -/
def Reg (f : X → Y) : Prop :=
  ∀ x, ∃ (d : ℕ) (g : X → ℂ), g x ≠ 0 ∧ ∀ i, g * (Y.var i ∘ f) ∈ X.forms d

end PV

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.PV.Basic ===

-- === BEGIN OAI.NumberTheory.ShaAV.Statement.AbVar ===
section
/-!
# Abelian varieties

An abelian variety over `k` means a proper geometrically integral group scheme over `k`
(the usual definition as in the Stacks Project).
-/


noncomputable section


namespace SAV

open AlgebraicGeometry CategoryTheory
open scoped MonObj

/-- Abelian variety over a field. -/
structure AbVar (k : Type) [Field k] where
  sch : Over (Spec (.of k))
  [proper : IsProper sch.hom]
  [integral : GeometricallyIntegral sch.hom]
  [group : GrpObj sch]

instance instAbVarProper {k : Type} [Field k] (A : AbVar k) : IsProper A.sch.hom := A.proper
instance instAbVarIntegral {k : Type} [Field k] (A : AbVar k) : GeometricallyIntegral A.sch.hom := A.integral
instance instAbVarGroup {k : Type} [Field k] (A : AbVar k) : GrpObj A.sch := A.group

/-- `Spec R` viewed as a scheme over `k`. -/
abbrev spec (k R : Type) [Field k] [CommRing R] [Algebra k R] :
    Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

variable {k : Type} [Field k]
variable {R S T : Type} [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]

/-- `Spec` in schemes over `k`, on arrows. -/
def specMap (f : R →ₐ[k] S) : spec k S ⟶ spec k R :=
  (algSpec (.of k)).map (CommAlgCat.ofHom f).op

lemma specMap_id : specMap (AlgHom.id k R) = 𝟙 _ := by
  ext1; exact Spec.map_id _

lemma specMap_comp (g : S →ₐ[k] T) (f : R →ₐ[k] S) :
    specMap (g.comp f) = specMap g ≫ specMap f := by
  ext1
  exact Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)

namespace AbVar

variable (A : AbVar k)

instance : IsCommMonObj A.sch :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.sch

/-- Points of `A` over a `k`-algebra; additive style. -/
def Point (R : Type) [CommRing R] [Algebra k R] : Type :=
  Additive (spec k R ⟶ A.sch)

instance : AddCommGroup (A.Point R) := by unfold Point; infer_instance

/-- Map of point groups induced by a `k`-algebra homomorphism. -/
def map (f : R →ₐ[k] S) : A.Point R →+ A.Point S where
  toFun P := Additive.ofMul (specMap f ≫ Additive.toMul P)
  map_zero' := MonObj.comp_one (M := A.sch) (specMap f)
  map_add' P Q := MonObj.comp_mul _ (Additive.toMul P) (Additive.toMul Q)

lemma map_comp (g : S →ₐ[k] T) (f : R →ₐ[k] S) (P : A.Point R) :
    A.map (g.comp f) P = A.map g (A.map f P) := by
  change specMap (g.comp f) ≫ Additive.toMul P = _
  rw [specMap_comp, Category.assoc]; rfl

lemma map_id (P : A.Point R) : A.map (AlgHom.id k R) P = P := by
  change specMap (AlgHom.id k R) ≫ Additive.toMul P = Additive.toMul P
  rw [specMap_id, Category.id_comp]

end AbVar

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Statement.AbVar ===

-- === BEGIN OAI.NumberTheory.ShaAV.Statement.Galois ===
section
/-!
# Absolute Galois group maps

A `Lift k K L` bundles a `k`-embedding `K → L` and an extension to the
algebraic closures. We use it to specify all maps involved in localization.
Helpers for continuity follow the strategy of `ShaFiniteness.Statement`.
-/


noncomputable section


namespace SAV

open Filter Topology

/-- For a characteristic-zero field `K`, the absolute Galois group.
We use the Krull topology. -/
abbrev GK (K : Type) [Field K] := Gal(AlgebraicClosure K/K)

/-- Embedding and lift, for extension fields of `k`. -/
structure Lift (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] where
  base : K →ₐ[k] L
  top : AlgebraicClosure K →ₐ[k] AlgebraicClosure L
  comm : ∀ x, top (algebraMap K _ x) = algebraMap L _ (base x)

variable {k K L M : Type} [Field k] [Field K] [Field L] [Field M]
  [Algebra k K] [Algebra k L] [Algebra k M]

/-- View an absolute Galois element as a hom fixing the smaller field `k`. -/
def galHom (k : Type) [Field k] [Algebra k K] (σ : GK K) :
    AlgebraicClosure K →ₐ[k] AlgebraicClosure K :=
  σ.toAlgHom.restrictScalars k

lemma galHom_apply (σ : GK K) (x) : galHom k σ x = σ x := rfl

open IntermediateField in
lemma eventually_fixed (x : AlgebraicClosure K) :
    ∀ᶠ σ : GK K in 𝓝 1, σ x = x := by
  refine (krullTopology_mem_nhds_one_iff ..).mpr
    ⟨adjoin K {x}, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x), ?_⟩
  exact fun σ h => (IntermediateField.mem_fixingSubgroup_iff ..).mp h x
    (mem_adjoin_simple_self K x)

lemma embeddings_differ (f g : AlgebraicClosure K →ₐ[k] L)
    (h : ∀ x, f (algebraMap K _ x) = g (algebraMap K _ x)) :
    ∃ σ : GK K, ∀ x, f (σ x) = g x := by
  letI := f.toRingHom.toAlgebra
  letI := (f.toRingHom.comp (algebraMap K _)).toAlgebra
  haveI : IsScalarTower K (AlgebraicClosure K) L :=
    .of_algebraMap_eq fun _ => rfl
  let i : AlgebraicClosure K →ₐ[K] L := { g.toRingHom with commutes' := fun x => (h x).symm }
  exact ⟨i.restrictNormal' (AlgebraicClosure K), i.restrictNormal_commutes _⟩

lemma extend_embedding [IsAlgClosed L] (f : K →ₐ[k] L) :
    ∃ g : AlgebraicClosure K →ₐ[k] L, ∀ x, g (algebraMap K _ x) = f x := by
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k K L := .of_algebraMap_eq fun x => (f.commutes x).symm
  let g : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
  exact ⟨g.restrictScalars k, g.commutes⟩

namespace Lift

/-- Choose a lift. -/
def of (f : K →ₐ[k] L) : Lift k K L where
  base := f
  top := (extend_embedding ((IsScalarTower.toAlgHom k L (AlgebraicClosure L)).comp f)).choose
  comm := (extend_embedding ((IsScalarTower.toAlgHom k L (AlgebraicClosure L)).comp f)).choose_spec

lemma of_base (f : K →ₐ[k] L) : (of f).base = f := rfl

variable (f : Lift k K L)

lemma exists_res (σ : GK L) :
    ∃ τ : GK K, ∀ x, f.top (τ x) = σ (f.top x) := by
  apply embeddings_differ f.top ((galHom k σ).comp f.top)
  intro x
  rw [AlgHom.comp_apply, galHom_apply, f.comm, AlgEquiv.commutes]

/-- Restrict an automorphism via `f.top`. -/
def res : GK L →* GK K :=
  MonoidHom.mk' (fun σ => (f.exists_res σ).choose) (by
    intro σ τ
    ext x
    apply (show Function.Injective f.top from f.top.injective)
    rw [AlgEquiv.mul_apply, (f.exists_res σ).choose_spec, (f.exists_res τ).choose_spec,
      (f.exists_res (σ * τ)).choose_spec]
    rfl)

lemma res_spec (σ : GK L) (x) : f.top (f.res σ x) = σ (f.top x) :=
  (f.exists_res σ).choose_spec x

lemma continuous_res : Continuous f.res := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, h⟩ := (krullTopology_mem_nhds_one_iff ..).mp hs
  let b := Module.finBasis K E
  have hevent : ∀ᶠ σ : GK L in 𝓝 1, ∀ i, σ (f.top (b i)) = f.top (b i) :=
    eventually_all.mpr fun _ => eventually_fixed _
  change ∀ᶠ σ in 𝓝 1, f.res σ ∈ s
  filter_upwards [hevent] with σ hσ
  have eq : ((f.res σ).toAlgHom.comp E.val).toLinearMap = E.val.toLinearMap :=
    b.ext fun i => f.top.injective ((f.res_spec σ (b i)).trans (hσ i))
  exact h ((E.mem_fixingSubgroup_iff _).mpr fun x hx => DFunLike.congr_fun eq ⟨x, hx⟩)

/-- Compose lifts. -/
def comp (g : Lift k L M) (f : Lift k K L) : Lift k K M where
  base := g.base.comp f.base
  top := g.top.comp f.top
  comm x := by rw [AlgHom.comp_apply, AlgHom.comp_apply, f.comm, g.comm]

lemma res_comp (g : Lift k L M) (f : Lift k K L) (σ : GK M) :
    (g.comp f).res σ = f.res (g.res σ) := by
  ext x
  apply (g.comp f).top.injective
  refine ((g.comp f).res_spec σ x).trans ?_
  change σ (g.top (f.top x)) = g.top (f.top _)
  rw [f.res_spec, g.res_spec]

/-- Identity lift. -/
def id (k K : Type) [Field k] [Field K] [Algebra k K] : Lift k K K where
  base := AlgHom.id _ _
  top := AlgHom.id _ _
  comm _ := rfl

lemma res_id (σ : GK K) : (id k K).res σ = σ := by
  ext x
  exact (id k K).res_spec σ x

lemma exists_conjugate (g : Lift k K L) (h : f.base = g.base) :
    ∃ τ : GK K, ∀ x, f.top (τ x) = g.top x :=
  embeddings_differ _ _ (by intro; rw [f.comm, g.comm, h])

lemma conjugate_res (g : Lift k K L) {τ : GK K}
    (h : ∀ x, f.top (τ x) = g.top x) (σ : GK L) :
    f.res σ * τ = τ * g.res σ := by
  ext x
  apply (show Function.Injective f.top from f.top.injective)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, f.res_spec, h, h, g.res_spec]

end Lift

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Statement.Galois ===

-- === BEGIN OAI.NumberTheory.ShaAV.Statement.Place ===
section
/-! # Places of a number field -/


noncomputable section


namespace SAV

open NumberField IsDedekindDomain

/-- Places of a number field: infinite places and nonzero primes. -/
inductive Place (K : Type) [Field K] [NumberField K]
  | infinite (v : InfinitePlace K)
  | finite (v : HeightOneSpectrum (𝓞 K))

namespace Place

variable {K : Type} [Field K] [NumberField K]

/-- The completion at a place. -/
def Completion : Place K → Type
  | .infinite v => v.Completion
  | .finite v => v.adicCompletion K

instance (v : Place K) : NormedField v.Completion := match v with
  | .infinite w => inferInstanceAs (NormedField w.Completion)
  | .finite w => inferInstanceAs (NormedField (w.adicCompletion K))

variable {k : Type} [Field k] [Algebra k K]

instance (v : Place K) : Algebra k v.Completion := match v with
  | .infinite w => inferInstanceAs (Algebra k w.Completion)
  | .finite w => inferInstanceAs (Algebra k (w.adicCompletion K))

instance (v : Place K) : IsScalarTower k K v.Completion := match v with
  | .infinite _ => .of_algebraMap_eq fun _ => rfl
  | .finite w => inferInstanceAs (IsScalarTower k K (w.adicCompletion K))

instance (v : Place K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

end Place

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Statement.Place ===

-- === BEGIN OAI.NumberTheory.ShaAV.Torus.Basic ===
section
/-!
# Torus torsion

We use real circle coordinates for interpolation and the finite grids.
-/

noncomputable section

namespace SAV

abbrev Torus (g : ℕ) := Fin (2 * g) → AddCircle (1 : ℝ)

namespace Torus

variable {g : ℕ}

theorem small_root (n : ℕ) (hn : 0 < n) (x : Torus g) :
    ∃ y : Torus g, n • y = x ∧ ‖y‖ < 1 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  choose z hz he using fun i => AddCircle.eq_coe_Ico (x i)
  refine ⟨fun i => ↑(z i / n), ?_, ?_⟩
  · funext i
    rw [Pi.smul_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne', he]
  · rw [pi_norm_lt_iff (by positivity)]
    intro i
    refine QuotientAddGroup.norm_mk_le_norm.trans_lt ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hz i).1 hn'.le)]
    exact div_lt_div_of_pos_right (hz i).2 hn'

theorem dense_torsion (g : ℕ) (ℓ : ℕ) (h : 1 < ℓ) :
    Dense {x : Torus g | ∃ k : ℕ, (ℓ ^ k) • x = 0} := by
  apply Metric.dense_iff.mpr
  intro x r hr
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/r) (show 1 < (ℓ : ℝ) by exact_mod_cast h)
  have hp : 0 < ℓ ^ k := pow_pos (by omega) _
  obtain ⟨y,hy,hy'⟩ := small_root _ hp ((ℓ ^ k) • x)
  refine ⟨x - y, ?_, k, by rw [smul_sub, hy, sub_self]⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, sub_sub_cancel]
  apply hy'.trans
  rw [div_lt_comm₀ (by positivity) hr, Nat.cast_pow]
  exact hk

variable {A : Type*} [AddCommGroup A]

theorem nsmul_surjective (e : A ≃+ Torus g) (n : ℕ) (hn : 0 < n) :
    Function.Surjective fun x : A => n • x := by
  intro x
  obtain ⟨y,hy,_⟩ := small_root n hn (e x)
  exact ⟨e.symm y, e.injective <| by rw [map_nsmul, e.apply_symm_apply, hy]⟩

theorem pos_iff (e : A ≃+ Torus g) : 0 < g ↔ Nontrivial A := by
  constructor
  · intro h
    haveI : Nonempty (Fin (2*g)) := Fin.pos_iff_nonempty.mp (by omega)
    haveI : Nontrivial (AddCircle (1 : ℝ)) := (ZMod.toAddCircle_injective 2).nontrivial
    exact e.symm.injective.nontrivial
  · intro h
    obtain ⟨x,y,hxy⟩ := exists_pair_ne A
    by_contra! hz
    exact hxy <| e.injective <| funext fun i => by have := i.isLt; omega

def torsionEquiv (e : A ≃+ Torus g) (n : ℕ) (hn : 0 < n) :
    ((nsmulAddMonoidHom (α := A) n).ker) ≃+ (Fin (2*g) → ZMod n) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let f : (Fin (2*g) → ZMod n) →+ Torus g :=
    AddMonoidHom.pi fun i => ZMod.toAddCircle.comp (Pi.evalAddMonoidHom _ i)
  have hf z : n • f z = 0 := by
    have : n • z = 0 := by
      funext i
      simp [nsmul_eq_mul]
    rw [← map_nsmul, this, map_zero]
  refine AddEquiv.symm (AddEquiv.ofBijective
    ((e.symm.toAddMonoidHom.comp f).codRestrict _ ?_) ⟨?_,?_⟩)
  · intro z
    change n • e.symm (f z) = 0
    rw [← map_nsmul, hf, map_zero]
  · intro x y he
    have he' : f x = f y := e.symm.injective (congr_arg Subtype.val he)
    funext i
    exact ZMod.toAddCircle_injective _ (congr_fun he' i)
  · rintro ⟨x,hx⟩
    change n • x = 0 at hx
    have he : n • e x = 0 := by rw [← map_nsmul, hx, map_zero]
    choose z _ hz using fun i => (AddCircle.nsmul_eq_zero_iff hn (u := e x i)).mp (congr_fun he i)
    refine ⟨fun i => z i, Subtype.ext ?_⟩
    change e.symm (f _) = x
    rw [e.symm_apply_eq]
    funext i
    change ZMod.toAddCircle (z i : ZMod n) = _
    rw [ZMod.toAddCircle_natCast]
    simpa only [mul_one] using hz i

end Torus

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Torus.Basic ===

-- === BEGIN OAI.NumberTheory.RankCircuits.EC.World (SHIM) ===
namespace OAI.NumberTheory.RankCircuits.EC
abbrev World := Conjectures.Bsd.ShaAvCoarseV1.World
namespace World
abbrev v : World → AbsoluteValue ℂ ℝ := Conjectures.Bsd.ShaAvCoarseV1.World.v
abbrev loss : World → ℝ → ℝ := Conjectures.Bsd.ShaAvCoarseV1.World.loss
variable (w : World) (g : ℂ ≃+* ℂ) {p : Nat.Primes} (e : ℂ ≃+* Cp p)
lemma v_inf (x) : (Conjectures.Bsd.ShaAvCoarseV1.World.inf g).v x = ‖g x‖ := rfl
lemma v_fin (x) : (Conjectures.Bsd.ShaAvCoarseV1.World.fin e).v x = ‖e x‖ := rfl
instance instUltraFin : Mist.Ultra (Conjectures.Bsd.ShaAvCoarseV1.World.fin e).v :=
  ⟨fun x y => by simp only [v_fin, map_add]; exact PadicComplex.isNonarchimedean ..⟩
lemma inf_nat (n : ℕ) : (Conjectures.Bsd.ShaAvCoarseV1.World.inf g).v (n : ℂ) = n := by rw [v_inf]; simp
lemma inf_int (n : ℤ) : (Conjectures.Bsd.ShaAvCoarseV1.World.inf g).v (n : ℂ) = |(n : ℝ)| := by rw [v_inf]; simp
lemma not_ultra : ¬ Mist.Ultra (Conjectures.Bsd.ShaAvCoarseV1.World.inf g).v := by
  intro h
  have h2 := Mist.Ultra.nat (v := (Conjectures.Bsd.ShaAvCoarseV1.World.inf g).v) 2
  rw [inf_nat] at h2; norm_num at h2
lemma v_rat_inf (q : ℚ) : (Conjectures.Bsd.ShaAvCoarseV1.World.inf g).v (q : ℂ) = |(q : ℝ)| := by rw [v_inf]; simp
lemma v_rat_fin (q : ℚ) : (Conjectures.Bsd.ShaAvCoarseV1.World.fin e).v (q : ℂ) = ‖(q : ℚ_[p.val])‖ := by
  rw [v_fin, map_ratCast, ← PadicComplex.norm_extends']
  congr 1; exact (map_ratCast (algebraMap ℚ_[p.val] (Cp p)) _).symm
lemma v_int_fin (n : ℤ) : (Conjectures.Bsd.ShaAvCoarseV1.World.fin e).v (n : ℂ) = ‖(n : ℚ_[p.val])‖ := by
  simpa using v_rat_fin e n
lemma v_nat_fin (n : ℕ) : (Conjectures.Bsd.ShaAvCoarseV1.World.fin e).v (n : ℂ) = ‖(n : ℚ_[p.val])‖ := by
  simpa using v_rat_fin e n
lemma v_int_unit (n : ℤ) : (Conjectures.Bsd.ShaAvCoarseV1.World.fin e).v (n : ℂ) = 1 ↔ ¬ (p.val : ℤ) ∣ n := by
  have hlt : (Conjectures.Bsd.ShaAvCoarseV1.World.fin e).v (n : ℂ) < 1 ↔ (p.val : ℤ) ∣ n := by
    rw [v_int_fin, Padic.norm_intCast_lt_one_iff]
  have hle : (Conjectures.Bsd.ShaAvCoarseV1.World.fin e).v (n : ℂ) ≤ 1 := Mist.Ultra.int _ n
  exact ⟨fun he => by rw [← hlt, he]; norm_num, fun hn => le_antisymm hle (not_lt.mp (by rwa [hlt]))⟩
lemma v_nat_unit (n : ℕ) : (Conjectures.Bsd.ShaAvCoarseV1.World.fin e).v (n : ℂ) = 1 ↔ ¬ p.val ∣ n := by
  exact_mod_cast v_int_unit e n
@[simp] lemma loss_inf (r) : (Conjectures.Bsd.ShaAvCoarseV1.World.inf g).loss r = r := rfl
@[simp] lemma loss_fin (r) : (Conjectures.Bsd.ShaAvCoarseV1.World.fin e).loss r = 1 := rfl
lemma loss_ultra [Mist.Ultra w.v] (r) : w.loss r = 1 := by
  cases w with
  | inf g => exact (not_ultra g inferInstance).elim
  | fin _ => rfl
lemma loss_cases (r) :
    (w.loss r = r ∧ ¬ Mist.Ultra w.v) ∨ (w.loss r = 1 ∧ Mist.Ultra w.v) := by
  cases w with
  | inf g => exact .inl ⟨rfl, not_ultra g⟩
  | fin _ => exact .inr ⟨rfl, inferInstance⟩
lemma loss_pos {r : ℝ} (hr : 0 < r) : 0 < w.loss r := by
  cases w with
  | inf _ => exact hr
  | fin _ => exact one_pos
lemma one_le_loss {r : ℝ} (hr : 1 ≤ r) : 1 ≤ w.loss r := by
  cases w with
  | inf _ => exact hr
  | fin _ => exact le_rfl
lemma v_add (x y) : w.v (x + y) ≤ w.loss 2 * max (w.v x) (w.v y) := by
  cases w with
  | inf g =>
    change (Conjectures.Bsd.ShaAvCoarseV1.World.inf g).v (x + y) ≤
      2 * max ((Conjectures.Bsd.ShaAvCoarseV1.World.inf g).v x)
              ((Conjectures.Bsd.ShaAvCoarseV1.World.inf g).v y)
    have := (Conjectures.Bsd.ShaAvCoarseV1.World.inf g).v.add_le x y
    linarith [le_max_left ((Conjectures.Bsd.ShaAvCoarseV1.World.inf g).v x) ((Conjectures.Bsd.ShaAvCoarseV1.World.inf g).v y),
              le_max_right ((Conjectures.Bsd.ShaAvCoarseV1.World.inf g).v x) ((Conjectures.Bsd.ShaAvCoarseV1.World.inf g).v y)]
  | fin e =>
    change (Conjectures.Bsd.ShaAvCoarseV1.World.fin e).v (x + y) ≤
      1 * max ((Conjectures.Bsd.ShaAvCoarseV1.World.fin e).v x)
              ((Conjectures.Bsd.ShaAvCoarseV1.World.fin e).v y)
    rw [one_mul]
    exact Mist.Ultra.na x y
lemma v_sub (x y) : w.v (x - y) ≤ w.loss 2 * max (w.v x) (w.v y) := by
  simpa [sub_eq_add_neg] using w.v_add x (-y)
lemma v_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, w.v (f i) ≤ r) :
    w.v (∑ i ∈ s, f i) ≤ w.loss s.card * r := by
  cases w with
  | inf _ =>
    simp only [v_inf, map_sum, loss_inf] at *
    exact (norm_sum_le_of_le s (n := fun _ => r) h).trans (by simp)
  | fin _ =>
    simp only [loss_fin, one_mul]
    rcases s.eq_empty_or_nonempty with rfl | sn
    · simpa
    exact (Mist.Ultra.na.apply_sum_le_sup sn).trans (Finset.sup'_le _ _ h)
end World
end OAI.NumberTheory.RankCircuits.EC
-- === END OAI.NumberTheory.RankCircuits.EC.World ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Analytic.Hartley ===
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

end OAI.NumberTheory.RankCircuits
end
end
-- === END OAI.NumberTheory.RankCircuits.Analytic.Hartley ===

-- === BEGIN OAI.NumberTheory.RankCircuits.EC.Extend ===
section
/-!
# Extending embeddings

A little field theory over countable subfields of the complex numbers.
Includes extension of places via embeddings in ℂ and Cp.
-/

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
-- === END OAI.NumberTheory.RankCircuits.EC.Extend ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Frobenius ===
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

/-- Unramified at p. -/
def Unram (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : Prop :=
  ¬ (p.val : ℤ) ∣ discr K

def IsInertia (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x‖ < 1

def IsFrobenius (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ p.val‖ < 1

/-- A lift of Frobenius in the Galois case. -/
def frobeniusAt (v : FinEmb K p) : Gal(K/ℚ) :=
  Classical.epsilon (IsFrobenius v)

/-- Local contribution to log-root discriminant. -/
def diffLog (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  -Real.log ‖(discr K : Cp p)‖ / finrank ℚ K

end OAI.NumberTheory.RankCircuits
end
end
-- === END OAI.NumberTheory.RankCircuits.Place.Frobenius ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Height ===
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

variable {K : Type*} [Field K]

abbrev Place (K : Type*) [Field K] := Conjectures.Bsd.ShaAvCoarseV1.Place K
abbrev Place.arch {K : Type*} [Field K] := @Conjectures.Bsd.ShaAvCoarseV1.Place.arch K _
abbrev Place.fin {K : Type*} [Field K] := @Conjectures.Bsd.ShaAvCoarseV1.Place.fin K _
lemma Place.arch.inj {K : Type*} [Field K] {a b : Arch K}
    (h : Place.arch a = Place.arch b) : a = b := Conjectures.Bsd.ShaAvCoarseV1.Place.arch.inj h
lemma Place.fin.inj {K : Type*} [Field K] {a b : FinPlace K}
    (h : Place.fin a = Place.fin b) : a = b := Conjectures.Bsd.ShaAvCoarseV1.Place.fin.inj h
lemma Place.arch.injEq {K : Type*} [Field K] (a b : Arch K) :
    (Place.arch a = Place.arch b) = (a = b) := propext ⟨Place.arch.inj, congrArg Place.arch⟩
lemma Place.fin.injEq {K : Type*} [Field K] (a b : FinPlace K) :
    (Place.fin a = Place.fin b) = (a = b) := propext ⟨Place.fin.inj, congrArg Place.fin⟩

def Place.abs : Place K → AbsoluteValue K ℝ
  | .arch σ => (NormedField.toAbsoluteValue ℂ).comp σ.injective
  | .fin e => (NormedField.toAbsoluteValue _).comp e.2.injective

@[simp] theorem Place.arch_abs (σ : Arch K) (x : K) :
    (Place.arch σ).abs x = ‖σ x‖ := rfl
@[simp] theorem Place.fin_abs (e : FinPlace K) (x : K) :
    (Place.fin e).abs x = ‖e.2 x‖ := rfl

variable [NumberField K]

/-- Sum over places normalized by degree. -/
def psum (f : Place K → ℝ) : ℝ :=
  (∑ᶠ v, f v) / Module.finrank ℚ K

/-- Absolute logarithmic height. -/
def ht (x : K) : ℝ := psum (fun v => Real.posLog (v.abs x))

end OAI.NumberTheory.RankCircuits
end
end
-- === END OAI.NumberTheory.RankCircuits.Place.Height ===

-- === BEGIN OAI.NumberTheory.RankCircuits.XL.North.Sky ===
section
/-!
# Base fields for XL

Convenient choices of fields and embeddings, especially local-global
compatibility. No need for a topology/absolute value on the global
algebraic closure QB: use embeddings at places.
-/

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
-- === END OAI.NumberTheory.RankCircuits.XL.North.Sky ===

-- === BEGIN OAI.NumberTheory.RankCircuits.XL.Seed.Approx ===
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
  · simp [h]
  rw [eq_neg_iff_add_eq_zero, ← divisor_mul (inv_ne_zero h) h, inv_mul_cancel₀ h, divisor_one]

lemma divisor_div (hx : x ≠ 0) (hy : y ≠ 0) :
    divisor (x/y) = divisor x - divisor y := by
  rw [div_eq_mul_inv, divisor_mul hx (inv_ne_zero hy), divisor_inv, sub_eq_add_neg]

lemma divisor_pow (x : K) (n : ℕ) : divisor (x^n) = n • divisor x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ,divisor_mul (pow_ne_zero _ h) h,ih,succ_nsmul]

lemma divisor_zpow (x : K) (n : ℤ) : divisor (x^n) = n • divisor x := by
  cases n with
  | ofNat n => simp [divisor_pow]
  | negSucc n => simp [divisor_pow,divisor_inv]

@[simp] lemma divisor_neg (x : K) : divisor (-x) = divisor x := by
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

@[simp] lemma zero_halo (v : V K) (n : ℤ) : v.Halo n 0 := fun ne ↦ (ne rfl).elim
lemma self_halo (v : V K) (x : K) : v.Halo (divisor x v) x := fun _ ↦ le_rfl

lemma Halo.mono (hx : v.Halo n x) (h : m ≤ n) : v.Halo m x := fun ne ↦ h.trans (hx ne)
lemma At.halo (hx : v.At n x) : v.Halo n x := hx.2 ▸ v.self_halo x

lemma lat {I : D K} : x ∈ I.lat ↔ ∀ v : V K, v.Halo (I v) x := by
  by_cases h : x = 0
  · simp [h]
  rw [lat_iff h]
  exact ⟨fun h v _ ↦ h v, fun hx v ↦ hx v h⟩

lemma Halo.add (hx : v.Halo n x) (hy : v.Halo n y) : v.Halo n (x+y) := by
  by_cases h : x = 0
  · simpa [h]
  by_cases h' : y = 0
  · simpa [h']
  have : x+y ∈ D.lat (divisor x ⊓ divisor y) := add_mem ((lat_iff h).mpr inf_le_left) ((lat_iff h').mpr inf_le_right)
  exact (lat.mp this v).mono (le_min (hx h) (hy h'))

lemma Halo.neg (hx : v.Halo n x) : v.Halo n (-x) := by simpa [Halo]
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

lemma one_at (v : V K) : v.At 0 1 := ⟨one_ne_zero, by simp⟩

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
  · subst w; simpa [i]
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
    | empty => exact ⟨0, by simp⟩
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
-- === END OAI.NumberTheory.RankCircuits.XL.Seed.Approx ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Full ===
section

namespace SAV.PV

/-- Every section of O(d) for d ≥ 0 is given by a degree d form, phrased locally
in coordinate trivializations. This is the saturation property of projective
normality; no normality assumption on X. -/
def Full (X : PV) : Prop :=
  ∀ (d : ℕ) (f : X → ℂ),
    (∀ x i, X.var i x ≠ 0 → X.RegAt x (f / X.var i ^ d)) →
      f ∈ X.forms d

end SAV.PV
end
-- === END OAI.NumberTheory.ShaAV.Line.Full ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Coord ===
section
/-! # Normalized coordinates -/

noncomputable section

theorem pv_mv_eval_smul
    {ι R : Type*} [CommSemiring R] {P : MvPolynomial ι R} {d : ℕ} (h : P.IsHomogeneous d)
    (c : R) (u : ι → R) :
    P.eval (c • u) = c ^ d * P.eval u := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvd : Finsupp.degree v = d := by rw [Finsupp.degree_eq_weight_one]; exact h (MvPolynomial.mem_support_iff.mp hv)
  change (∑ i ∈ v.support, v i) = d at hvd
  simp_rw [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hvd, mul_left_comm]

namespace SAV.PV

section

variable {ι : Type} [LinearOrder ι] {u v : ι → ℂ}

theorem Normalized.ne_zero (h : Normalized u) : u ≠ 0 := by
  rintro rfl
  obtain ⟨i, hi, -⟩ := h
  exact zero_ne_one hi

theorem Normalized.unique {i j : ι}
    (h : u i = 1 ∧ ∀ k < i, u k = 0)
    (k : u j = 1 ∧ ∀ k < j, u k = 0) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'

  · exact (one_ne_zero (h.1.symm.trans (k.2 _ h'))).elim
  · exact h'
  · exact (one_ne_zero (k.1.symm.trans (h.2 _ h'))).elim

theorem Normalized.ext (h : Normalized u) (k : Normalized v)
    (e : ∀ i j, u i * v j = u j * v i) : u = v := by
  obtain ⟨i, hi, i0⟩ := h
  obtain ⟨j, hj, j0⟩ := k
  have q : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · simpa [hi, hj, j0 _ h] using e i j
    · exact h
    · simpa [hi, hj, i0 _ h] using e i j
  subst j
  funext l
  simpa [hi, hj] using e l i

end

variable (X : PV)

@[simp] theorem coord_lead (x : X) : X.coord x (X.lead x) = 1 :=
  (X.normalized x).choose_spec.1

theorem coord_before (x : X) {i : X.ι} (h : i < X.lead x) : X.coord x i = 0 :=
  (X.normalized x).choose_spec.2 i h

theorem ext {x y : X}
    (e : ∀ i j, X.coord x i * X.coord y j = X.coord x j * X.coord y i) : x = y :=
  X.coord_injective ((X.normalized x).ext (X.normalized y) e)
end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.PV.Coord ===

-- === BEGIN OAI.NumberTheory.ShaAV.Smooth.Tangent ===
section
/-!
# Tangent spaces

We model a projective tangent space concretely by vectors in an affine coordinate
hyperplane annihilating the derivatives of all homogeneous vanishing polynomials.
-/

noncomputable section

namespace SAV

section Differential

variable {σ : Type*} [Fintype σ]
open MvPolynomial

/-- Differential of a polynomial at a point. -/
def dPol (f : MvPolynomial σ ℂ) (z : σ → ℂ) : (σ → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ i, v i * eval z (pderiv i f)
  map_add' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by simp [mul_assoc, Finset.mul_sum]

theorem dPol_apply (f : MvPolynomial σ ℂ) (z v : σ → ℂ) :
    dPol f z v = ∑ i, v i * eval z (pderiv i f) := rfl

end Differential

namespace PV

/-- Tangent vectors in chart `i`. Use when `X.coord x i ≠ 0`. -/
def tangent (X : PV) (x : X) (i : X.ι) : Submodule ℂ (X.ι → ℂ) where
  carrier := {v | v i = 0 ∧ ∀ (d : ℕ) (f : MvPolynomial X.ι ℂ),
    f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → dPol f (X.coord x) v = 0}
  zero_mem' := (by simp); add_mem' := by
    rintro a b ⟨ai, ha⟩ ⟨bi, hb⟩
    refine ⟨by simp [ai, bi], fun d f hf hv => ?_⟩
    rw [map_add, ha d f hf hv, hb d f hf hv, zero_add]
  smul_mem' := by
    rintro c a ⟨ai, ha⟩
    refine ⟨by simp [ai], fun d f hf hv => ?_⟩
    rw [map_smul, ha d f hf hv, smul_zero]

theorem mem_tangent (X : PV) {x : X} {i : X.ι} {v : X.ι → ℂ} :
    v ∈ X.tangent x i ↔
      v i = 0 ∧ ∀ (d : ℕ) (f : MvPolynomial X.ι ℂ),
        f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → dPol f (X.coord x) v = 0 :=
  Iff.rfl

end PV
end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Smooth.Tangent ===

-- === BEGIN OAI.NumberTheory.ShaAV.Statement.Spec ===
section
/-!
# Open affine patches

Full faithfulness of `specMap` as used here, and basic lemmas for working
with maps into schemes over a field chart-by-chart.
-/

noncomputable section
namespace SAV

open AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k]
variable {R S : Type} [CommRing R] [CommRing S]
variable [Algebra k R] [Algebra k S]

lemma specMap_injective :
    Function.Injective (specMap : (R →ₐ[k] S) → _) := by
  intro f g h
  have he : CommRingCat.ofHom f.toRingHom = CommRingCat.ofHom g.toRingHom :=
    Spec.map_injective (congrArg (fun h => h.left) h)
  ext x
  exact congrArg (fun h => CommRingCat.Hom.hom h x) he

lemma specMap_surjective :
    Function.Surjective (specMap : (R →ₐ[k] S) → _) := by
  intro f
  let g : CommRingCat.of R ⟶ CommRingCat.of S := Spec.preimage f.left
  have hg : Spec.map g = f.left := Spec.map_preimage _
  have hc : CommRingCat.ofHom (algebraMap k R) ≫ g =
      CommRingCat.ofHom (algebraMap k S) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hg]
    exact f.w
  refine ⟨⟨g.hom, fun x => congrArg (fun h => CommRingCat.Hom.hom h x) hc⟩, ?_⟩
  ext1
  exact hg

variable {X : Over (Spec (.of k))}

/-- Cover a point by an affine open over the ground field. -/
lemma exists_spec_patch (x : X.left) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (i : spec k R ⟶ X),
      IsOpenImmersion i.left ∧ x ∈ Set.range i.left := by
  obtain ⟨R, f, hf, hx, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x ∈ (⊤ : X.left.Opens) from trivial)
  letI : Algebra k R := (Spec.preimage (f ≫ X.hom)).hom.toAlgebra
  have h : f ≫ X.hom = (spec k R).hom := (Spec.map_preimage _).symm
  exact ⟨R, inferInstance, inferInstance, Over.homMk f h, hf, hx⟩

lemma finiteType_patch [LocallyOfFiniteType X.hom]
    (i : spec k R ⟶ X) [IsOpenImmersion i.left] : Algebra.FiniteType k R := by
  have h : LocallyOfFiniteType (spec k R).hom := by rw [← i.w]; infer_instance
  exact RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp h)

/-- Lift a plot through an open patch. -/
lemma lift_spec_patch (i : spec k R ⟶ X) [IsOpenImmersion i.left]
    (p : spec k S ⟶ X) (h : Set.range p.left ⊆ Set.range i.left) :
    ∃ f : R →ₐ[k] S, specMap f ≫ i = p := by
  let m : spec k S ⟶ spec k R := Over.homMk (IsOpenImmersion.lift _ _ h)
    (by rw [← i.w, ← Category.assoc, IsOpenImmersion.lift_fac, p.w])
  obtain ⟨f, hf⟩ := specMap_surjective m
  refine ⟨f, ?_⟩
  rw [hf]
  ext1
  exact IsOpenImmersion.lift_fac _ _ h

lemma specMap_patch_injective (i : spec k R ⟶ X) [IsOpenImmersion i.left] :
    Function.Injective (fun f : R →ₐ[k] S => specMap f ≫ i) := by
  have := Over.mono_of_mono_left i
  exact fun _ _ h => specMap_injective ((cancel_mono i).mp h)

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Statement.Spec ===

-- === BEGIN OAI.NumberTheory.ShaAV.Place.Extension ===
section
namespace OAI.NumberTheory.StrongArtin
lemma exists_extend_field {D E F : Type*} [Field D] [NormedField E] [NormedField F]
    [CompleteSpace F] (f : D →+* E) (g : D →+* F)
    (hf : DenseRange f) (h : ∀ x, ‖f x‖ < 1 → ‖g x‖ < 1) :
    ∃ e : E →+* F, Continuous e ∧ ∀ x, e (f x) = g x := by
  letI : UniformSpace D := UniformSpace.comap f inferInstance
  have hu : IsUniformInducing f := ⟨rfl⟩
  have hg : UniformContinuous g := by
    rw [UniformContinuous, ← hu.comap_uniformity,
      (Metric.uniformity_basis_dist.comap _).tendsto_iff Metric.uniformity_basis_dist]
    intro ε hε
    by_cases ht : ∃ x : D, x ≠ 0 ∧ ‖f x‖ < 1
    · obtain ⟨x, hx, hfx⟩ := ht
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (h x hfx)
      let y := x ^ n
      have hy : y ≠ 0 := pow_ne_zero _ hx
      have hfy : 0 < ‖f y‖ := by simpa using hy
      have hgy : 0 < ‖g y‖ := by simpa using hy
      refine ⟨‖f y‖, hfy, ?_⟩
      rintro ⟨a, b⟩ (hab : dist (f _) (f _) < _)
      change dist (g _) (g _) < ε
      have hx' := h ((a - b) / y)
      simp only [map_div₀, map_sub, norm_div, ← dist_eq_norm,
        div_lt_one hfy, div_lt_one hgy] at hx'
      exact (hx' hab).trans (by simpa [y])
    · refine ⟨1, one_pos, ?_⟩
      rintro ⟨a, b⟩ (hab : dist (f _) (f _) < _)
      change dist (g _) (g _) < ε
      have : a = b := by
        by_contra hx
        exact ht ⟨a - b, sub_ne_zero.mpr hx, by rwa [map_sub, ← dist_eq_norm]⟩
      rwa [this, dist_self]
  exact ⟨IsDenseInducing.extendRingHom hu hf hg,
    (uniformContinuous_uniformly_extend hu hf hg).continuous,
    (hu.isDenseInducing hf).extend_eq hg.continuous⟩

lemma infinite_dense {A : Type*} [Field A] (w : NumberField.InfinitePlace A) :
    DenseRange (algebraMap A w.Completion) := by
  refine Dense.mono ?_ (NumberField.InfinitePlace.Completion.denseRange_coe w)
  exact fun _ ⟨x, e⟩ => ⟨x.ofAbs, e⟩

lemma infinite_norm {A : Type*} [Field A] (w : NumberField.InfinitePlace A) (x) :
    ‖algebraMap A w.Completion x‖ = w x :=
  NumberField.InfinitePlace.Completion.norm_coe w ((WithAbs.equiv _).symm x)
end OAI.NumberTheory.StrongArtin

/-! # Embedding fields and completion maps at places

Following `StrongArtin.Arithmetic.Place` and
`StrongArtin.Arithmetic.ClassicalPlaces`; parts adapted from there. -/


noncomputable section

namespace SAV

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

theorem denseRange_completionMap (v : Place K) :
    DenseRange (algebraMap K v.Completion) := by
  cases v with
  | infinite v => exact OAI.NumberTheory.StrongArtin.infinite_dense v
  | finite v => exact v.denseRange_algebraMap K

instance (v : Place K) : CompleteSpace v.Completion := by
  cases v with
  | infinite v => exact inferInstanceAs (CompleteSpace v.Completion)
  | finite v => exact inferInstanceAs (CompleteSpace (v.adicCompletion K))

variable {E : Type} [NormedField E]

open scoped NNReal in
private theorem match_finite [IsUltrametricDist E] (f : K →+* E)
    (q : ℕ) (hq : q ≠ 0) (hq' : ‖(q : E)‖ < 1) :
    ∃ v : HeightOneSpectrum (𝓞 K), ∀ x : K,
      ‖FinitePlace.embedding v x‖ < 1 ↔ ‖f x‖ < 1 := by
  let φ : 𝓞 K →+* E := f.comp (algebraMap (𝓞 K) _)
  have small (x : 𝓞 K) : ‖φ x‖ ≤ 1 := by
    letI : Valued E ℝ≥0 := NormedField.toValued
    change Valued.v (f x) ≤ (1 : ℝ≥0)
    exact (Valuation.integer.integers _).isIntegral_iff_v_le_one.mp
      (x.prop.map f.toIntAlgHom).tower_top
  let I : Ideal (𝓞 K) :=
    { carrier := {x | ‖φ x‖ < 1}
      zero_mem' := by simp, add_mem' := by
        rintro x y hx hy
        change ‖φ (x + y)‖ < 1
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hx hy)
      smul_mem' := by
        rintro x y hy
        change ‖φ (x * y)‖ < 1
        rw [map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (small x)).trans_lt hy }
  have mem (x) : x ∈ I ↔ ‖φ x‖ < 1 := Iff.rfl
  let v : HeightOneSpectrum (𝓞 K) := {
    asIdeal := I
    isPrime := by
      refine ⟨(Ideal.ne_top_iff_one _).mpr (by simp [mem]), ?_⟩
      intro x y
      rw [mem, mem, mem, map_mul, norm_mul]
      contrapose!
      exact fun h => one_le_mul_of_one_le_of_one_le h.1 h.2
    ne_bot := by
      have h : ↑q ∈ I := by simpa [mem] using hq'
      intro e
      rw [e, Ideal.mem_bot] at h
      exact (Nat.cast_ne_zero.mpr hq) h }
  refine ⟨v, fun x => ?_⟩
  obtain ⟨n, ⟨d, hd⟩, h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq x
  have h₁ := (FinitePlace.norm_eq_one_iff_notMem K v d).mpr hd
  have h₂ : ‖f (algebraMap (𝓞 K) K d)‖ = 1 :=
    le_antisymm (small d) (not_lt.mp hd)
  rcases h with h|h
  · have h₃ := FinitePlace.norm_lt_one_iff_mem K v n
    change _ ↔ ‖f (algebraMap (𝓞 K) K n)‖ < 1 at h₃
    rwa [← h, map_mul, map_mul, norm_mul, norm_mul, h₁, h₂, mul_one, mul_one] at h₃
  · rw [← h, map_mul, norm_mul] at h₁ h₂
    exact iff_of_false
      (not_lt.mpr (h₁ ▸ mul_le_of_le_one_right (norm_nonneg _) (FinitePlace.norm_le_one ..)))
      (not_lt.mpr (h₂ ▸ mul_le_of_le_one_right (norm_nonneg _) (small n)))

/-- Infinite (archimedean) place. -/
def Arch (v : Place K) : Prop := ∃ w, v = .infinite w

@[simp]
theorem arch_infinite (w : InfinitePlace K) : (infinite w).Arch := ⟨w, rfl⟩

@[simp]
theorem not_arch_finite (w : HeightOneSpectrum (𝓞 K)) : ¬ (finite w).Arch := by
  rintro ⟨_, h⟩
  cases h

theorem norm_map_infinite (v : InfinitePlace K) (x) :
    ‖algebraMap K (infinite v).Completion x‖ = v x :=
  OAI.NumberTheory.StrongArtin.infinite_norm _ _

/-- Extensionality via topologically nilpotent elements (assuming the same archimedean kind). -/
theorem eq_of_lt_one {v w : Place K} (ha : v.Arch ↔ w.Arch)
    (h : ∀ x, ‖algebraMap K v.Completion x‖ < 1 ↔ ‖algebraMap K w.Completion x‖ < 1) :
    v = w := by
  cases v <;> cases w <;> simp at ha
  · simp only [norm_map_infinite] at h
    exact congrArg _ (InfinitePlace.eq_iff_isEquiv.mpr
      (AbsoluteValue.isEquiv_iff_lt_one_iff.mpr h))
  · refine congrArg _ (HeightOneSpectrum.ext (Ideal.ext fun x => ?_))
    rw [← FinitePlace.norm_lt_one_iff_mem K, ← FinitePlace.norm_lt_one_iff_mem K]
    exact h _

theorem exists_under (f : K →+* L) (w : Place L) :
    ∃ v : Place K, (v.Arch ↔ w.Arch) ∧
      ∀ x, ‖algebraMap K v.Completion x‖ < 1 ↔
        ‖algebraMap L w.Completion (f x)‖ < 1 := by
  cases w with
  | infinite w =>
    refine ⟨.infinite (w.comap f), by simp, fun x => ?_⟩
    rw [norm_map_infinite, norm_map_infinite, InfinitePlace.comap_apply]
  | finite w =>
    have hq := (FinitePlace.norm_lt_one_iff_mem L w _).mpr w.asIdeal.absNorm_mem
    rw [map_natCast, map_natCast] at hq
    obtain ⟨v, h⟩ := match_finite ((FinitePlace.embedding w).comp f)
      _ (lt_trans zero_lt_one (HeightOneSpectrum.one_lt_absNorm w)).ne' hq
    exact ⟨.finite v, by simp, h⟩

/-- Restriction of a place to a subfield. -/
def under (f : K →+* L) (w : Place L) : Place K :=
  (exists_under f w).choose

@[simp]
theorem arch_under (f : K →+* L) (w : Place L) : (w.under f).Arch ↔ w.Arch :=
  (exists_under f w).choose_spec.1

theorem under_lt_one (f : K →+* L) (w : Place L) (x) :
    ‖algebraMap K (w.under f).Completion x‖ < 1 ↔
      ‖algebraMap L w.Completion (f x)‖ < 1 :=
  (exists_under f w).choose_spec.2 x

/-- Transport of places along a field isomorphism (contravariant). -/
def underEquiv (e : K ≃+* L) : Place L ≃ Place K where
  toFun := under e
  invFun := under e.symm
  left_inv w := eq_of_lt_one (by simp) fun x => by simp [under_lt_one]
  right_inv v := eq_of_lt_one (by simp) fun x => by simp [under_lt_one]

end Place

/-- A number-field embedding over k induces a completion embedding over k. -/
theorem exists_place_map {k : Type} [Field k] [Algebra k K] [Algebra k L]
    (f : K →ₐ[k] L) (v : Place L) :
    ∃ (w : Place K) (g : w.Completion →ₐ[k] v.Completion),
      ∀ x, g (algebraMap K _ x) = algebraMap L _ (f x) := by
  let w := v.under f.toRingHom
  obtain ⟨g, -, h⟩ := OAI.NumberTheory.StrongArtin.exists_extend_field (algebraMap K w.Completion)
    ((algebraMap L v.Completion).comp f.toRingHom)
    w.denseRange_completionMap (fun x => (v.under_lt_one _ x).mp)
  change ∀ x, g (algebraMap K _ x) = algebraMap L _ (f x) at h
  refine ⟨w, { g with commutes' := ?_ }, h⟩
  intro x
  change g _ = _
  rw [IsScalarTower.algebraMap_apply k K, IsScalarTower.algebraMap_apply k L v.Completion,
    h, f.commutes]

/-- A number-field embedding into Cp extends to some completion. -/
theorem exists_place_cp {p : ℕ} [Fact p.Prime] (f : K →+* PadicComplex p) :
    ∃ (v : Place K) (g : v.Completion →+* PadicComplex p),
      Continuous g ∧ ∀ x, g (algebraMap K _ x) = f x := by
  have hp : ‖(p : PadicComplex p)‖ < 1 := by
    rw [← map_natCast (algebraMap (Padic p) (PadicComplex p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨w, h⟩ := Place.match_finite f p (Fact.out : p.Prime).ne_zero hp
  exact ⟨.finite w, OAI.NumberTheory.StrongArtin.exists_extend_field _ _ (Place.denseRange_completionMap _) (fun x => (h x).mp)⟩

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Place.Extension ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Green.Galois ===
section
/-!
# Field theory in ℂ

Extension over a possibly uncountable subfield. For extension over a
countable subfield into Cp see OAI.NumberTheory.RankCircuits.EC.Extend.
-/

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
  exact ⟨fun h x hx => mem_invariants.mpr (fun _ hmem => by rw [Set.mem_singleton_iff.mp hmem]; exact h x hx),
  fun h x hx => mem_invariants.mp (h hx) g (Set.mem_singleton g)⟩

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
-- === END OAI.NumberTheory.ShaFiniteness.Green.Galois ===

-- === BEGIN OAI.NumberTheory.ShaAV.Metric.Sup ===
section
/-!
# Sup norm at a world

We write `w.sup x` for the maximum of the absolute values `w.v` across a
finite tuple `x`. For the empty tuple, this is zero. No instance is built in
order to vary the world smoothly.
-/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

variable (w : World) {ι : Type*}

/-- Maximum absolute value in a finite tuple (zero if empty). -/
def sup (x : ι → ℂ) : ℝ := ⨆ i, w.v (x i)

lemma sup_of_isEmpty [IsEmpty ι] (x : ι → ℂ) : w.sup x = 0 := by
  simp [sup]

lemma sup_le_of_nonempty [Nonempty ι] {x : ι → ℂ} {r : ℝ} (h : ∀ i, w.v (x i) ≤ r) :
    w.sup x ≤ r := ciSup_le h

lemma sup_le {x : ι → ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, w.v (x i) ≤ r) :
    w.sup x ≤ r := by
  cases isEmpty_or_nonempty ι
  · simpa [sup_of_isEmpty] using hr
  · exact w.sup_le_of_nonempty h

lemma sup_congr {w' : World} {x y : ι → ℂ} (h : ∀ i, w.v (x i) = w'.v (y i)) :
    w.sup x = w'.sup y := by simp only [sup, h]

@[simp] lemma sup_neg (x : ι → ℂ) : w.sup (-x) = w.sup x :=
  w.sup_congr (fun _ => w.v.map_neg _)

lemma sup_sub_comm (x y : ι → ℂ) : w.sup (x - y) = w.sup (y - x) := by
  rw [← neg_sub y, sup_neg]


@[simp] lemma sup_zero : w.sup (0 : ι → ℂ) = 0 := by
  cases isEmpty_or_nonempty ι
  · exact w.sup_of_isEmpty _
  · simp [sup]

variable [Finite ι]

lemma exists_eq_sup [Nonempty ι] (x : ι → ℂ) :
    ∃ i, w.v (x i) = w.sup x :=
  exists_eq_ciSup_of_finite

lemma le_sup (x : ι → ℂ) (i : ι) : w.v (x i) ≤ w.sup x :=
  le_ciSup (Set.finite_range (fun i => w.v (x i))).bddAbove i

lemma sup_lt_of_nonempty [Nonempty ι] {x : ι → ℂ} {r : ℝ} (h : ∀ i, w.v (x i) < r) :
    w.sup x < r := by
  obtain ⟨i, hi⟩ := w.exists_eq_sup x
  exact hi ▸ h i

lemma sup_lt {x : ι → ℂ} {r : ℝ} (hr : 0 < r) (h : ∀ i, w.v (x i) < r) :
    w.sup x < r := by
  cases isEmpty_or_nonempty ι
  · simpa [sup_of_isEmpty] using hr
  · exact w.sup_lt_of_nonempty h

lemma sup_nonneg (x : ι → ℂ) : 0 ≤ w.sup x := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [sup_of_isEmpty]
  · exact (w.v.nonneg _).trans (w.le_sup x h.some)

@[simp] lemma sup_eq_zero {x : ι → ℂ} : w.sup x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun i => ?_, by rintro rfl; exact w.sup_zero⟩
  exact w.v.eq_zero.mp (le_antisymm ((w.le_sup x i).trans h.le) (w.v.nonneg _))



lemma sup_pos {x : ι → ℂ} : 0 < w.sup x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne]; exact ⟨fun h hx => h.2 (by simp [hx]), fun hx => ⟨w.sup_nonneg x, fun h0 => hx (w.sup_eq_zero.mp h0.symm)⟩⟩

@[simp] lemma sup_smul (a : ℂ) (x : ι → ℂ) :
    w.sup (a • x) = w.v a * w.sup x := by
  cases isEmpty_or_nonempty ι
  · simp [sup_of_isEmpty]
  apply le_antisymm
  · refine w.sup_le_of_nonempty fun i => ?_
    change w.v (a * x i) ≤ _
    rw [map_mul]; exact mul_le_mul_of_nonneg_left (w.le_sup x i) (w.v.nonneg a)
  · obtain ⟨i, hi⟩ := w.exists_eq_sup x
    rw [← hi, ← map_mul]
    exact w.le_sup (a • x) i

lemma sup_add (x y : ι → ℂ) :
    w.sup (x + y) ≤ w.loss 2 * max (w.sup x) (w.sup y) := by
  refine w.sup_le (mul_nonneg (w.loss_pos two_pos).le (le_trans (w.sup_nonneg x) (le_max_left _ _))) fun i => ?_
  rw [Pi.add_apply]
  exact (w.v_add _ _).trans (mul_le_mul_of_nonneg_left
    (max_le_max (w.le_sup x i) (w.le_sup y i)) (w.loss_pos two_pos).le)

lemma sup_sub (x y : ι → ℂ) :
    w.sup (x - y) ≤ w.loss 2 * max (w.sup x) (w.sup y) := by
  simpa only [sub_eq_add_neg, sup_neg] using w.sup_add x (-y)

lemma sup_add_le (x y : ι → ℂ) :
    w.sup (x + y) ≤ w.sup x + w.sup y :=
  w.sup_le (add_nonneg (w.sup_nonneg _) (w.sup_nonneg _)) fun i =>
    (w.v.add_le _ _).trans (add_le_add (w.le_sup x i) (w.le_sup y i))


lemma sup_sub_le (x y : ι → ℂ) :
    w.sup (x - y) ≤ w.sup x + w.sup y := by
  simpa only [sub_eq_add_neg, sup_neg] using w.sup_add_le x (-y)

lemma sup_sum {κ : Type*} (s : Finset κ) (x : κ → ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, w.sup (x i) ≤ r) :
    w.sup (∑ i ∈ s, x i) ≤ w.loss s.card * r := by
  refine w.sup_le (mul_nonneg (by cases w <;> simp [loss]) hr) fun i => ?_
  rw [Finset.sum_apply]
  exact w.v_sum _ _ hr fun j hj => (w.le_sup (x j) i).trans (h j hj)

section Ultra

variable [Mist.Ultra w.v]

lemma sup_add_ultra (x y : ι → ℂ) :
    w.sup (x + y) ≤ max (w.sup x) (w.sup y) := by
  simpa only [w.loss_ultra, one_mul] using w.sup_add x y

lemma sup_sub_ultra (x y : ι → ℂ) :
    w.sup (x - y) ≤ max (w.sup x) (w.sup y) := by
  simpa only [w.loss_ultra, one_mul] using w.sup_sub x y

lemma sup_add_ultra' (x y : ι → ℂ) :
    w.sup (x + y) ≤ max (w.sup x) (w.sup y) ∧
    w.sup x ≤ max (w.sup (x + y)) (w.sup y) ∧
    w.sup y ≤ max (w.sup (x + y)) (w.sup x) :=
  ⟨w.sup_add_ultra _ _, by simpa using w.sup_sub_ultra (x+y) y,
    by simpa using w.sup_sub_ultra (x+y) x⟩


lemma sup_sub_ultra' (x y : ι → ℂ) :
    w.sup (x - y) ≤ max (w.sup x) (w.sup y) ∧
    w.sup x ≤ max (w.sup (x - y)) (w.sup y) ∧
    w.sup y ≤ max (w.sup (x - y)) (w.sup x) := by
  simpa only [sub_eq_add_neg, sup_neg] using w.sup_add_ultra' x (-y)

lemma sup_eq_of_sub_lt {x y : ι → ℂ} (h : w.sup (x - y) < w.sup y) :
    w.sup x = w.sup y := by
  have h1 : w.sup x ≤ max (w.sup (x - y)) (w.sup y) := by
    simpa [sub_add_cancel] using w.sup_add_ultra (x - y) y
  have h2 : w.sup y ≤ max (w.sup (x - y)) (w.sup x) := (w.sup_sub_ultra' x y).2.2
  rw [max_eq_right h.le] at h1
  apply le_antisymm h1
  by_contra hlt; push_neg at hlt
  have : max (w.sup (x - y)) (w.sup x) < w.sup y := max_lt h hlt
  linarith

end Ultra

omit [Finite ι]

section Arch

lemma sup_eq_norm_map [Fintype ι] (g : ℂ ≃+* ℂ) (x : ι → ℂ) :
    World.sup (Conjectures.Bsd.ShaAvCoarseV1.World.inf g) x = ‖fun i => g (x i)‖ := by
  apply le_antisymm
  · exact sup_le (Conjectures.Bsd.ShaAvCoarseV1.World.inf g) (norm_nonneg _) fun i => norm_le_pi_norm (fun i => g (x i)) i
  · exact (pi_norm_le_iff_of_nonneg (sup_nonneg (Conjectures.Bsd.ShaAvCoarseV1.World.inf g) _)).mpr fun i => le_sup (Conjectures.Bsd.ShaAvCoarseV1.World.inf g) x i

lemma sup_one_eq_norm [Fintype ι] (x : ι → ℂ) :
    (Conjectures.Bsd.ShaAvCoarseV1.World.inf 1).sup x = ‖x‖ :=
  sup_eq_norm_map 1 x

end Arch

end OAI.NumberTheory.RankCircuits.EC.World
end
end
-- === END OAI.NumberTheory.ShaAV.Metric.Sup ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Basic ===
section

noncomputable section


namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}


lemma cp_norm_rat (p : Nat.Primes) (x : ℚ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by
  have h := PadicComplex.norm_extends' p.val (x : ℚ_[p.val])
  have hc : ((x : ℚ_[p.val]) : Cp p) = (x : Cp p) :=
    map_ratCast (algebraMap ℚ_[p.val] (Cp p)) x
  rw [← hc]
  change ‖((algebraMap ℚ_[p.val] (PadicAlgCl p.val) (x : ℚ_[p.val]) : PadicAlgCl p.val) : Cp p)‖ = _
  rw [UniformSpace.Completion.norm_coe]
  simpa using h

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


def cpInt (p : Nat.Primes) : ValuationSubring (Cp p) where
  carrier := {x | ‖x‖ ≤ 1}; add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by simp
  one_mem' := (by simp)
  mul_mem' {x y} hx hy := by
    show ‖_‖ ≤ 1
    rw [norm_mul]; exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
  neg_mem' {x} hx := by simpa using hx
  mem_or_inv_mem' x := by
    show ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    rw [norm_inv]
    exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀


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

@[simp] lemma mem_finPlaces (s : Finset Nat.Primes) (v : FinPlace K) :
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
    simp
    exact ⟨v,hp⟩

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
  change ‖v x‖ ≤ 1
  simpa [hu, norm_mul] using h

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
    · exact Finset.mem_disjUnion.mpr (.inl (Finset.mem_map.mpr ⟨σ, Finset.mem_univ _, rfl⟩))
    · have hv : v ∈ s := by_contradiction fun h' => h (hf v h')
      exact Finset.mem_disjUnion.mpr (.inr (Finset.mem_map.mpr ⟨v, hv, rfl⟩))

lemma psum_finite (s : Finset Nat.Primes)
    (hf : ∀ p, p ∉ s → ∀ v, f (.fin ⟨p,v⟩) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ p ∈ s, ∑ v, f (.fin ⟨p,v⟩)) / finrank ℚ K := by
  rw [psum_finite_basic (finPlaces K s), Finset.sum_sigma']
  · rfl
  · intro v hv; exact hf _ (by simpa using hv) _

end OAI.NumberTheory.RankCircuits
end
end
-- === END OAI.NumberTheory.RankCircuits.Place.Basic ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Green.Base (SHIM) ===
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
abbrev wact : World → AutC → World := Conjectures.Bsd.ShaAvCoarseV1.wact
abbrev place (K : Amb) (w : World) : Place K := Conjectures.Bsd.ShaAvCoarseV1.place K w
abbrev Over (K : Amb) {α} (f : World → α) : Prop := Conjectures.Bsd.ShaAvCoarseV1.Over K f
abbrev WFinite (f : World → ℝ) : Prop := Conjectures.Bsd.ShaAvCoarseV1.WFinite f
abbrev asum : (World → ℝ) →ₗ[ℝ] ℝ := Conjectures.Bsd.ShaAvCoarseV1.asum
end OAI.NumberTheory.ShaFiniteness
-- === END OAI.NumberTheory.ShaFiniteness.Green.Base ===

-- === BEGIN OAI.NumberTheory.RankCircuits.XL.North.Pole ===
section
/-! # Global and local Galois choices for XL -/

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
-- === END OAI.NumberTheory.RankCircuits.XL.North.Pole ===

end Conjectures.Bsd.ShaAvCoarsePoincareDescent
