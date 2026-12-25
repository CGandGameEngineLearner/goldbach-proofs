import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M07aXLNorth
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Norm.Transitivity

/-!
Mechanically bundled verbatim port of:
  - OAI.NumberTheory.RankCircuits.XL.Seed.Place
  - OAI.NumberTheory.RankCircuits.XL.Seed.NFBridge
  - OAI.NumberTheory.RankCircuits.XL.Seed.Approx
  - OAI.NumberTheory.RankCircuits.XL.North.Neck
  - OAI.NumberTheory.RankCircuits.XL.Seed.DNorm
  - OAI.NumberTheory.RankCircuits.XL.North.Spot

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! ## Source: OAI.NumberTheory.RankCircuits.XL.Seed.Place -/

/- This construction uses Mathlib’s fractional ideals. -/

section
noncomputable section
namespace Conjectures.Bsd.ShaAvBridgeV1.RC.XL.Seed
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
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

lemma fi_zero : (0 : D K).fi = 1 := FI.fac_inj (by simp [fac_fi, FI.fac_one])
lemma fi_add (I J : D K) : fi (I + J) = fi I * fi J := FI.fac_inj (by simp [fac_fi, FI.fac_mul])
lemma fi_neg (I : D K) : fi (-I) = I.fi⁻¹ := FI.fac_inj (by simp [fac_fi, FI.fac_inv])
lemma fi_sub (I J : D K) : fi (I-J) = fi I / fi J := by
  rw [sub_eq_add_neg,fi_add,fi_neg,div_eq_mul_inv]

lemma fi_atom (v : V K) : v.atom.fi = v.atomFI := FI.fac_inj (by simp [fac_fi, v.atomFI_fac])

local instance : MulLeftMono (FI K) :=
  ⟨fun _ _ _ h ↦ FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦
   FractionalIdeal.mul_mem_mul hx (h hy)⟩
local instance : MulRightMono (FI K) :=
  ⟨fun _ _ _ h ↦ FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦
   FractionalIdeal.mul_mem_mul (h hx) hy⟩

lemma fi_int {I : D K} (h : 0 ≤ I) : I.fi ≤ 1 :=
  pos_ind (motive := fun J ↦ J.fi ≤ 1) h (by simp [fi_zero])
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

def overSet (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) : Finset (V K) :=
  S.biUnion (above K)

lemma mem_over {S : Finset Nat.Primes} {v : V K} : v ∈ overSet K S ↔ v.p ∈ S := by
  simp [overSet, mem_above]


end Conjectures.Bsd.ShaAvBridgeV1.RC.XL.Seed

/-! ## Source: OAI.NumberTheory.RankCircuits.XL.Seed.NFBridge -/

namespace Conjectures.Bsd.ShaAvBridgeV1.RC.XL.Seed
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open NumberField
open scoped Classical

open North
open scoped Topology

/-! Embeddings of number fields in the algebraic closure, and
specification for the orbit labels at primes. -/

def Emb (K : Type) [Field K] := K →+* QB

namespace Emb

variable {K L M : Type} [Field K] [Field L] [Field M]

instance : FunLike (Emb K) K QB := inferInstanceAs (FunLike (K →+* QB) K QB)
instance : RingHomClass (Emb K) K QB := inferInstanceAs (RingHomClass (K →+* QB) K QB)

/-- As a ring hom. -/
def hom (a : Emb K) : K →+* QB := a

lemma hom_apply (a : Emb K) (x : K) : a.hom x = a x := rfl
lemma injective (a : Emb K) : Function.Injective a := a.hom.injective

lemma ext {a b : Emb K} (h : ∀ x, a x = b x) : a = b := DFunLike.ext _ _ h

def comp (a : Emb L) (f : K →+* L) : Emb K := a.hom.comp f

lemma comp_apply (a : Emb L) (f : K →+* L) (x : K) : a.comp f x = a (f x) := rfl

instance : MulAction GQ (Emb K) where
  smul g a := g.toAlgHom.toRingHom.comp a.hom
  one_smul _ := ext fun _ ↦ rfl
  mul_smul _ _ _ := ext fun _ ↦ rfl

lemma smul_apply (g : GQ) (a : Emb K) (x : K) : (g • a) x = g (a x) := rfl

lemma smul_comp (g : GQ) (a : Emb L) (f : K →+* L) :
    (g • a).comp f = g • a.comp f := rfl

def alg [CharZero K] : Emb K ≃ (K →ₐ[ℚ] QB) := RingHom.equivRatAlgHom K QB
lemma alg_apply [CharZero K] (a : Emb K) (x : K) : alg a x = a x := rfl

variable [NumberField K]

instance : Fintype (Emb K) := Fintype.ofEquiv _ alg.symm

lemma card (K : Type) [Field K] [NumberField K] :
    Fintype.card (Emb K) = Module.finrank ℚ K :=
  (Fintype.card_congr alg).trans (AlgHom.card ..)

instance : Nonempty (Emb K) := Fintype.card_pos_iff.mp (by rw [card]; exact Module.finrank_pos)

lemma trans (a b : Emb K) : ∃ g : GQ, g • a = b := by
  let := a.hom.toAlgebra
  exact ⟨AlgEquiv.ofBijective ((alg b).liftNormal QB) (AlgHom.normal_bijective ℚ QB QB _),
    ext ((alg b).liftNormal_commutes QB)⟩

lemma extend [NumberField L] (a : Emb K) (f : K →+* L) : ∃ b : Emb L, b.comp f = a := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (Emb L))
  obtain ⟨g,h⟩ := trans (b.comp f) a
  exact ⟨g • b,h⟩

lemma generator (K : Type) [Field K] [NumberField K] :
    ∃ x : K, Function.Injective (fun a : Emb K ↦ a x) := by
  obtain ⟨x,h⟩ := Field.exists_primitive_element ℚ K
  exact ⟨x,fun {a b} e ↦ alg.injective
    ((Field.primitive_element_iff_algHom_eq_of_eval ℚ QB
      (fun _ ↦ IsAlgClosed.splits _) x (alg a)).mp h (alg b) e)⟩

lemma eventually_smul (a : Emb K) (g : GQ) : ∀ᶠ h in 𝓝 g, h • a = g • a := by
  obtain ⟨x,h⟩ := generator K
  exact (eventually_eval ℚ g (a x)).mono (fun _ e ↦ h e)

end Emb

structure IsPlaceMap {K : Type} [Field K] [NumberField K] (p : Nat.Primes)
    (v : Emb K → V K) : Prop where
  prime : ∀ a, (v a).p = p
  norm_pow : ∀ a : Emb K, ∀ x : K, x ≠ 0 →
    ‖via p (a x)‖ ^ (v a).e = (p.val : ℝ) ^ (-(v a).ord x)
  fiber : ∀ a b, v a = v b ↔ ∃ g : GLoc p, loc p g • a = b
  count : ∀ w : V K, w.p = p → Set.ncard {a | v a = w} = w.e * w.f
  inertia_count : ∀ a, Set.ncard {b | ∃ g ∈ inertia p, loc p g • a = b} = (v a).e

class NFBridge : Prop where
  places (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    ∃ v : Emb K → V K, IsPlaceMap p v
  approx {K : Type} [Field K] [NumberField K] (p : Nat.Primes) (a : Emb K)
    (y : QL p) : (∀ g : GLoc p, loc p g • a = a → g y = y) →
    ∀ ε : ℝ, 0 < ε → ∃ x : K, ‖via p (a x) - y‖ < ε


end Conjectures.Bsd.ShaAvBridgeV1.RC.XL.Seed

/-! ## Source: OAI.NumberTheory.RankCircuits.XL.Seed.Approx -/

namespace Conjectures.Bsd.ShaAvBridgeV1.RC.XL.Seed
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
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
  · rwa [h, zero_add]
  by_cases h' : y = 0
  · rwa [h', add_zero]
  have : x+y ∈ D.lat (divisor x ⊓ divisor y) := add_mem ((lat_iff h).mpr inf_le_left) ((lat_iff h').mpr inf_le_right)
  exact (lat.mp this v).mono (le_min (hx h) (hy h'))

lemma Halo.neg (hx : v.Halo n x) : v.Halo n (-x) := by simpa [Halo, divisor_neg] using hx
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
    | empty => exact ⟨0, by simp, fun v _ => V.zero_halo v _⟩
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


end Conjectures.Bsd.ShaAvBridgeV1.RC.XL.Seed

/-! ## Source: OAI.NumberTheory.RankCircuits.XL.North.Neck -/

/-! Place label attached to an embedding; norm characterization. -/

section
noncomputable section
namespace Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North.Neck
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Function Filter Topology

variable (p : Nat.Primes)
open Seed NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

lemma ord_p (v : V K) : v.ord (v.p : ℕ) = v.e := by
  have he : (v.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 K)) =
      Ideal.span {((v.p : ℕ) : 𝓞 K)} := by
    rw [v.under_eq, Ideal.map_span, Set.image_singleton, map_natCast]
  have hi : Ideal.span {((v.p : ℕ) : 𝓞 K)} ≠ ⊥ := by simp [v.p.2.ne_zero]
  rw [v.ord_count (Nat.cast_ne_zero.mpr v.p.2.ne_zero), V.e,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ) v.asIdeal
      (by rwa [he]), he,
    ← map_natCast (algebraMap (𝓞 K) K), ← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe K v hi]
  have h := congrArg Ideal.absNorm (v.maxPowDividing_eq_pow_multiplicity hi)
  rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, map_pow, map_pow] at h
  exact congrArg _ ((pow_right_strictMono₀ v.one_lt_q).injective h)

abbrev here (a : Emb K) : K →+* QL p := (via p).comp a.hom

section
omit [NumberField K]

lemma bound_here (a : Emb K) (x : 𝓞 K) : ‖here p a x‖ ≤ 1 :=
  (integral_iff p _).mp (IsIntegral.tower_top
    ((isIntegral_algHom_iff (here p a).toIntAlgHom (here p a).injective).mpr x.2))

def spot (a : Emb K) : 𝓞 K →+* kL p :=
  (red p).comp (OL.restrict p ((here p a).comp (algebraMap _ K)) (bound_here p a))

lemma spot_eq (a : Emb K) (x : 𝓞 K) : spot p a x = small p (here p a x) := by
  unfold spot
  rw [RingHom.comp_apply, ← small_coe, OL.coe_restrict]; rfl

lemma here_smul (a : Emb K) (g : GLoc p) (x : K) :
    here p (loc p g • a) x = g (here p a x) := via_loc p g _

lemma spot_smul (a : Emb K) (g : GLoc p) (x : 𝓞 K) :
    spot p (loc p g • a) x = air p g (spot p a x) := by
  rw [spot_eq, spot_eq, here_smul, air_small]

end

omit [NumberField K] in
private lemma p_mem (a : Emb K) : ((p : ℕ) : 𝓞 K) ∈ RingHom.ker (spot p a) := by
  rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]

def label (a : Emb K) : V K :=
  ⟨RingHom.ker (spot p a), RingHom.ker_isPrime _, by
    intro h
    have := p_mem p a
    rw [h, Ideal.mem_bot] at this
    exact Nat.cast_ne_zero.mpr p.2.ne_zero this⟩

lemma label_ideal (a : Emb K) : (label p a).asIdeal = RingHom.ker (spot p a) := by rfl

lemma label_smul (a : Emb K) (g : GLoc p) : label p (loc p g • a) = label p a := by
  ext x
  rw [label_ideal, label_ideal, RingHom.mem_ker, RingHom.mem_ker, spot_smul, map_eq_zero]

lemma prime_label (a : Emb K) : (label p a).p = p :=
  Subtype.ext (((Nat.dvd_prime p.2).mp (((label p a).mem_asIdeal_natCast _).mp
    (p_mem p a))).resolve_left (label p a).p.2.ne_one)

lemma unit_integral (a : Emb K) {x : K} (hx : x ≠ 0)
    (hi : 0 ≤ divisor x) (h : divisor x (label p a) = 0) : ‖here p a x‖ = 1 := by
  obtain ⟨z,rfl⟩ := lat_zero.mp ((lat_iff hx).mpr hi)
  rw [← small_ne_zero, ← spot_eq, Ne, ← RingHom.mem_ker, ← label_ideal, V.mem_iff _ hx]
  exact not_lt.mpr h.le

lemma unit (a : Emb K) {x : K} (hx : x ≠ 0) (h : (label p a).ord x = 0) :
    ‖here p a x‖ = 1 := by
  change divisor x (label p a) = 0 at h
  obtain ⟨y,hy,e⟩ := hit (0 ⊔ -divisor x) {label p a}
  have e0 : divisor (y : K) (label p a) = 0 := by
    simp [e _ (Finset.mem_singleton_self _), h]

  have wy := unit_integral p a y.ne_zero (le_sup_left.trans hy) e0
  have wx : ‖here p a (x*y)‖ = 1 := by
    apply unit_integral p a (mul_ne_zero hx y.ne_zero) <;> rw [divisor_mul hx y.ne_zero]
    · exact neg_le_iff_add_nonneg'.mp (le_sup_right.trans hy)
    · simp [e0, h]
  rwa [map_mul, norm_mul, wy, mul_one] at wx

theorem norm_pow_p (a : Emb K) {x : K} (hx : x ≠ 0) :
    ‖here p a x‖ ^ (label p a).e =
      ‖((p : ℕ) : QL p)‖ ^ (label p a).ord x := by
  let v := label p a
  have he : divisor ((p : ℕ) : K) v = v.e := by
    have := ord_p (label p a)
    rw [prime_label] at this
    exact this
  have h₁ := pow_ne_zero v.e hx
  have h₂ := zpow_ne_zero (v.ord x) (show ((p : ℕ) : K) ≠ 0 from Nat.cast_ne_zero.mpr p.2.ne_zero)
  have u := unit p a (div_ne_zero h₁ h₂) (by
    change divisor _ v = 0
    rw [divisor_div h₁ h₂, divisor_pow, divisor_zpow]
    simp [he, V.ord, mul_comm])
  rw [map_div₀, map_pow, map_zpow₀, map_natCast, norm_div, norm_pow, norm_zpow] at u
  exact (div_eq_one_iff_eq (zpow_ne_zero _ (norm_p_pos p).ne')).mp u


end Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North.Neck

/-! ## Source: OAI.NumberTheory.RankCircuits.XL.Seed.DNorm -/

namespace Conjectures.Bsd.ShaAvBridgeV1.RC.XL.Seed
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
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
    D.norm,← h,FractionalIdeal.coeIdeal_absNorm, Ideal.absNorm_apply]
  exact congrArg (Nat.cast (R := ℚ)) (Submodule.cardQuot_apply P).symm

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


end Conjectures.Bsd.ShaAvBridgeV1.RC.XL.Seed

/-! ## Source: OAI.NumberTheory.RankCircuits.XL.North.Spot -/

/-!
# Finite place bridge

`Neck` labels embeddings in QB by a finite place at p: take
the kernel of reduction after embedding to QL(p). There we show
the norm rule using the divisor at that place.

Here we complete the interface needed by Seed, with
`bridge : Seed.NFBridge`.

Counting: to count the embeddings with given label w, find a
principal divisor equal at all places above p to w. Field norm has
p-adic valuation f(w) on it. But each embedding with label w
contributes 1/e(w) and the others zero; hence the count is e(w) f(w).

For the orbit description, the inertia orbit has size at least
e by our inertia bound applied to a uniformizer. Residue action
shows that its first f Frobenius shifts are disjoint. But all these
still have the same place label. The count forces equality.

Approximation in the fixed field of the embedding stabilizer
is immediate via topological closure (contains ℚp) and Galois theory.
-/

section
noncomputable section
namespace Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North.Neck
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Function Filter Topology

variable (p : Nat.Primes)
open Seed NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

private lemma tail_unit {I : D K} (h : ∀ v ∈ above K p, I v = 0) :
    ‖(I.norm : QL p)‖ = 1 := by
  refine D.span_ind (motive := fun J => ‖(J.norm : QL p)‖ = 1) I (by simp [D.norm_zero]) ?_ ?_ ?_
  · intro J L hj hl
    rw [D.norm_add, Rat.cast_mul, norm_mul, hj, hl, mul_one]
  · intro J hj
    rw [D.norm_neg, Rat.cast_inv, norm_inv, hj, inv_one]
  · intro v hv
    have ne : ¬ (p : ℕ) ∣ (v.p : ℕ) := by
      intro d
      have : p = v.p := Subtype.ext (((Nat.dvd_prime v.p.2).mp d).resolve_left p.2.ne_one)
      exact (Finsupp.mem_support_iff.mp hv) (h v (mem_above.mpr this.symm))
    rw [D.norm_atom, Rat.cast_natCast, v.q_eq, Nat.cast_pow, norm_pow, norm_nat_unit p ne, one_pow]

private lemma norm_product (x : Kˣ) :
    ‖((divisor (x : K)).norm : QL p)‖ = ∏ a : Emb K, ‖here p a x‖ := by
  rw [D.norm_divisor]
  have abs' (q : ℚ) : ‖((|q| : ℚ) : QL p)‖ = ‖(q : QL p)‖ := by
    rcases abs_choice q with h|h <;> simp [h]

  rw [abs', ← map_ratCast (via p)]
  change ‖via p (algebraMap ℚ QB (Algebra.norm ℚ (x : K)))‖ = _
  rw [Algebra.norm_eq_prod_embeddings, map_prod, norm_prod]
  exact (Fintype.prod_equiv Emb.alg _ _ (fun _ => rfl)).symm

theorem count (v : V K) (hv : v.p = p) :
    Set.ncard {a : Emb K | label p a = v} = v.e * v.f := by
  obtain ⟨x,_,hx⟩ := hit v.atom (above K p)
  have t := tail_unit p (I := divisor (x : K) - v.atom)
    (fun w hw => sub_eq_zero.mpr (hx w hw))
  rw [D.norm_sub, D.norm_atom, Rat.cast_div, Rat.cast_natCast,
    v.q_eq, hv, Nat.cast_pow, norm_div, norm_pow,
    div_eq_one_iff_eq (pow_ne_zero _ (norm_p_pos p).ne'), norm_product] at t
  have h (a : Emb K) : ‖here p a (x : K)‖ ^ v.e =
      if label p a = v then ‖((p : ℕ) : QL p)‖ else 1 := by
    have val : (label p a).ord x = _ := hx _ (mem_above.mpr (prime_label p a))
    split
    · rename_i eq
      subst v
      rw [norm_pow_p p a x.ne_zero, val, V.atom_apply, ite_eq_left rfl, zpow_one]
    · rename_i ne
      rw [unit p a x.ne_zero (by rw [val, V.atom_apply, ite_eq_right (Ne.symm ne)]), one_pow]
  have u := congrArg (· ^ v.e) t
  rw [← Finset.prod_pow] at u
  simp only [h, ← Finset.prod_filter, Finset.prod_const, ← pow_mul] at u
  have : {a : Emb K | label p a = v} = (↑(Finset.univ.filter fun a => label p a = v) : Set (Emb K)) := by
    ext; simp
  rw [this, Set.ncard_coe_finset, mul_comm]
  exact (pow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)).injective u

lemma count_spot (a : Emb K) :
    (Set.range (spot p a)).ncard = (p : ℕ) ^ (label p a).f := by
  rw [← Nat.card_coe_set_eq]
  calc
    _ = Nat.card (𝓞 K ⧸ RingHom.ker (spot p a)) :=
      (Nat.card_congr (RingHom.quotientKerEquivRange _).toEquiv).symm
    _ = (label p a).q := by rw [V.q, label_ideal, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    _ = _ := by rw [V.q_eq, prime_label]

open Polynomial

lemma spot_exponent (a : Emb K) {i j : ℕ} (hi : i < (label p a).f) (hj : j < (label p a).f)
    (h : ∀ z, spot p a z ^ (p : ℕ)^i = spot p a z ^ (p : ℕ)^j) :
    i = j := by
  by_contra ne
  have lt := pow_right_strictMono₀ p.2.one_lt
  let P : Polynomial (kL p) := X ^ (p : ℕ)^i - X ^ (p : ℕ)^j
  have pn : P ≠ 0 := fun he => ne (lt.injective (by
      have := congrArg natDegree (sub_eq_zero.mp he)
      simpa using this))
  have le : (Set.range (spot p a)).ncard ≤ P.natDegree := by
    have : Set.range (spot p a) ⊆ (P.roots.toFinset : Set (kL p)) := by
      rintro _ ⟨z,rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots pn]
      simp [IsRoot.def, P, h]
    refine (Set.ncard_le_ncard this).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (card_roots' P)

  rw [count_spot] at le
  apply le.not_gt
  refine (natDegree_sub_le ..).trans_lt ?_
  rw [natDegree_X_pow, natDegree_X_pow]
  exact max_lt (lt hi) (lt hj)

private abbrev ringlet (a : Emb K) := {b | ∃ g ∈ inertia p, loc p g • a = b}

private lemma ringlet_card (a : Emb K) : (label p a).e ≤ (ringlet p a).ncard := by
  obtain ⟨x,hx,hv⟩ := V.exists_at (label p a) 1
  refine (orbit_lower (p := p) (x := here p a x) ?_).trans ?_
  · have : (label p a).ord x = 1 := hv
    rw [norm_pow_p p _ hx, this, zpow_one]
  · have sub : Set.range (fun g : inertia p => (g : GLoc p) (here p a x)) ⊆
        (fun b => here p b x) '' ringlet p a := by
      rintro _ ⟨g,rfl⟩
      exact ⟨_, ⟨g,g.2,rfl⟩, here_smul p a g x⟩
    exact (Set.ncard_le_ncard sub ((ringlet p a).toFinite.image _)).trans Set.ncard_image_le

private lemma wraps (a : Emb K) :
    (ringlet p a).ncard = (label p a).e ∧
    ∀ b, label p a = label p b → ∃ g, loc p g • a = b := by
  obtain ⟨φ,hφ⟩ := exists_froben p
  let d := (label p a).f
  let f (t : ringlet p a × Fin d) := loc p (φ ^ t.2.val) • t.1.val
  have act (t) (x : 𝓞 K) : spot p (f t) x = spot p a x ^ (p : ℕ)^t.2.val := by
    rcases t with ⟨⟨_,g,hg,rfl⟩,i⟩
    change spot p (loc p (φ ^ i.val) • (loc p g • a)) x = _
    rw [spot_smul, spot_smul, (air_eq_one p).mpr hg, map_pow, (air_eq_drift p).mpr hφ, drift_pow]
    rfl
  have inj : Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have : i.val = j.val := spot_exponent p a i.isLt j.isLt fun x =>
      (act (b,i) x).symm.trans (h.symm ▸ act (c,j) x)
    obtain rfl := Fin.ext this
    exact Prod.ext (Subtype.ext (smul_left_cancel _ h)) rfl
  have reached (t) : ∃ g, loc p g • a = f t := by
    obtain ⟨g,_,h⟩ := t.1.2
    exact ⟨φ ^ t.2.val * g, by rw [map_mul, mul_smul, h]⟩

  have c : (Set.range f).ncard = (ringlet p a).ncard * d := by
    rw [Set.ncard_range_of_injective inj, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_fin]
  have all : Set.range f = {b | label p b = label p a} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨t,rfl⟩
      obtain ⟨g,h⟩ := reached t
      exact Set.mem_ofPred.mpr (by rw [← h, label_smul])
    · rw [count p _ (prime_label p a), c]
      exact Nat.mul_le_mul_right _ (ringlet_card p a)
  constructor
  · rw [all, count p _ (prime_label p a)] at c
    exact Nat.eq_of_mul_eq_mul_right (label p a).f_pos c.symm
  intro b h
  obtain ⟨t,rfl⟩ := show b ∈ Set.range f by rw [all]; exact h.symm
  exact reached t

theorem places : IsPlaceMap p (label (K := K) p) where
  prime := prime_label p
  norm_pow a x hx := by
    change ‖here p a x‖ ^ _ = _
    rw [norm_pow_p p a hx, norm_p, inv_zpow, zpow_neg]
  fiber a b := ⟨(wraps p a).2 b, by rintro ⟨g,rfl⟩; rw [label_smul]⟩
  count := count p
  inertia_count a := (wraps p a).1

theorem bridge : NFBridge where
  places _ _ _ p := ⟨_, places p⟩
  approx {K} _ _ p a y h ε he := by
    let S := Set.range (here p a)
    have base (x : ℚ_[p]) : algebraMap ℚ_[p] (QL p) x ∈ closure S := by
      refine (Padic.denseRange_ratCast p).induction_on x
        (isClosed_closure.preimage (continuous_algebraMap ℚ_[p] (QL p))) ?_
      exact fun q => subset_closure ⟨q, by simp⟩
    let F : IntermediateField ℚ_[p] (QL p) :=
      (here p a).fieldRange.topologicalClosure.toIntermediateField base
    have hy : y ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
      intro g hg
      refine h g (Emb.ext fun x => (via p).injective ?_)
      change here p (loc p g • a) x = here p a x
      rw [here_smul]
      exact (IntermediateField.mem_fixingSubgroup_iff ..).mp hg _
        (subset_closure (s := S) ⟨x,rfl⟩)
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp (show y ∈ closure S from hy) ε he
    rw [dist_comm, dist_eq_norm] at hx
    exact ⟨x,hx⟩


end Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North.Neck
