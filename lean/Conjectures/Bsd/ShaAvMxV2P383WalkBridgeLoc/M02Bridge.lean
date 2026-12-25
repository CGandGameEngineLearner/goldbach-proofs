import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ClosureShaAvMxBaseV1
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U20BgKitsBridge
import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M10bMetricFacts
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
Port of SAV.MX.BridgeKit (Conjectures.Bsd.ShaAvMxBaseV1.BridgeKit) for
L-bsd-sha-av-mx-p281-m6-walk-bridge-loc:
  - Jet truncation, local polynomial slices, and integral interpolation
  - Recording rings (terms, cuts, full, packRing) and implicit Newton lifting
  - Plates, coordinate recording (On), frame column recording, and path interpolation
  - Ramification and horizontal meeting spans
  - BridgeKit proof wired onto ClosureShaAvBgKitsV1, U20BgKitsBridge, and MetricBuild

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
OAI/NumberTheory/ShaAV/MX/Bridge/{Record,Newton,Plate,OnPlate,Interpolate,Frame,Spans,Proof}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.BridgeMod

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvMxBaseV1
open Conjectures.Bsd.ShaAvMxU
open Conjectures.Bsd.ShaAvMxU.BgKitsBridge
open Conjectures.Bsd.ShaAvBridgeV1
open Conjectures.Bsd.ShaAvBridgeV1.Metric
open Filter

/-! ## Section 1: Jet Helpers, Local Polynomial Slices, and Interpolation -/

section JetHelpers

open Polynomial

variable {n k : ℕ} {R S : Type*} [CommRing R] [CommRing S]

private def jCon (n : ℕ) : R →+* Jets.Jet n R := algebraMap R (Jets.Jet n R)

private lemma jTrunc_C (r : R) : Jets.Jet.trunc n (C r) = jCon n r :=
  aeval_C _ _

private lemma jTrunc_X : Jets.Jet.trunc n (X : R[X]) = Jets.Jet.ind :=
  aeval_X _

private lemma jTrunc_def (p : R[X]) : Jets.Jet.trunc n p = AdjoinRoot.mk _ p :=
  AdjoinRoot.aeval_eq _

private lemma jTrunc_eq_zero {p : R[X]} : Jets.Jet.trunc n p = 0 ↔ X ^ n ∣ p := by
  rw [jTrunc_def]
  exact AdjoinRoot.mk_eq_zero

private lemma jTrunc_eq_iff {p q : R[X]} :
    Jets.Jet.trunc n p = Jets.Jet.trunc n q ↔ ∀ i : Fin n, p.coeff i = q.coeff i := by
  rw [← sub_eq_zero, ← map_sub, jTrunc_eq_zero, X_pow_dvd_iff]
  simp [sub_eq_zero, Fin.forall_iff]

private lemma jInd_pow : (Jets.Jet.ind : Jets.Jet n R) ^ n = 0 := by
  rw [← jTrunc_X, ← map_pow, jTrunc_eq_zero]

private lemma jTrunc_rem (p : Jets.Jet n R) : Jets.Jet.trunc n (Jets.Jet.rem p) = p := by
  rw [jTrunc_def]
  exact AdjoinRoot.mk_leftInverse (monic_X_pow n) p

private lemma jTrunc_surj : Function.Surjective (Jets.Jet.trunc n (R := R)) :=
  fun p => ⟨_, jTrunc_rem p⟩

private lemma jCf_trunc (p : R[X]) (i : Fin n) :
    Jets.Jet.cf i (Jets.Jet.trunc n p) = p.coeff i :=
  jTrunc_eq_iff.mp (jTrunc_rem _) i

private lemma jExt {p q : Jets.Jet n R} (h : ∀ i, Jets.Jet.cf i p = Jets.Jet.cf i q) : p = q := by
  rw [← jTrunc_rem p, ← jTrunc_rem q]
  exact jTrunc_eq_iff.mpr h

private lemma jCf_con (r : R) (i : Fin n) :
    Jets.Jet.cf i (jCon n r) = if i.val = 0 then r else 0 := by
  rw [← jTrunc_C, jCf_trunc, coeff_C]

private lemma jCf_ind_pow (i : Fin n) (j : ℕ) :
    Jets.Jet.cf i ((Jets.Jet.ind : Jets.Jet n R) ^ j) = if i.val = j then 1 else 0 := by
  rw [← jTrunc_X, ← map_pow, jCf_trunc, coeff_X_pow]

private lemma jCf_con_mul (r : R) (p : Jets.Jet n R) (i : Fin n) :
    Jets.Jet.cf i (jCon n r * p) = r * Jets.Jet.cf i p := by
  change Jets.Jet.cf i (algebraMap R (Jets.Jet n R) r * p) = _
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private lemma jExpand (p : Jets.Jet n R) :
    p = ∑ i : Fin n, jCon n (Jets.Jet.cf i p) * Jets.Jet.ind ^ i.val := by
  apply jExt
  intro j
  simp only [map_sum, jCf_con_mul, jCf_ind_pow, mul_ite, mul_one, mul_zero,
    Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma jPow_nil {p : Jets.Jet n R} (h : Jets.Jet.ind ∣ p) : p ^ n = 0 :=
  zero_dvd_iff.mp (by simpa only [jInd_pow] using pow_dvd_pow_of_dvd h n)

private def jLift (f : R →+* S) {y : S} (hy : y ^ n = 0) : Jets.Jet n R →+* S :=
  AdjoinRoot.lift f y (by simpa)

private lemma jLift_con (f : R →+* S) {y : S} (hy : y ^ n = 0) (r : R) :
    jLift f hy (jCon n r) = f r :=
  AdjoinRoot.lift_of _

private lemma jLift_ind (f : R →+* S) {y : S} (hy : y ^ n = 0) :
    jLift f hy Jets.Jet.ind = y :=
  AdjoinRoot.lift_root _

private lemma jLift_apply (f : R →+* S) {y : S} (hy : y ^ n = 0) (p : Jets.Jet n R) :
    jLift f hy p = ∑ i : Fin n, f (Jets.Jet.cf i p) * y ^ i.val := by
  conv_lhs => rw [jExpand p]
  simp only [map_sum, map_mul, map_pow, jLift_con, jLift_ind]

private def jAug (n : ℕ) [NeZero n] : Jets.Jet n R →+* R :=
  jLift (RingHom.id _) (zero_pow (NeZero.ne n))

private lemma jAug_con [NeZero n] (r : R) : jAug n (jCon n r) = r :=
  jLift_con _ _ _

private lemma jAug_eq [NeZero n] (p : Jets.Jet n R) : jAug n p = Jets.Jet.cf 0 p := by
  rw [jAug, jLift_apply]
  simp [zero_pow_eq]

private lemma jInd_dvd [NeZero n] {p : Jets.Jet n R} :
    Jets.Jet.ind ∣ p ↔ Jets.Jet.cf 0 p = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [← jAug_eq, map_mul, jAug, jLift_ind, zero_mul]
  · obtain ⟨p, rfl⟩ := jTrunc_surj p
    rw [jCf_trunc, Fin.val_zero, ← X_dvd_iff, ← jTrunc_X]
    exact map_dvd _

private lemma jUnit [NeZero n] {p : Jets.Jet n R} :
    IsUnit p ↔ IsUnit (Jets.Jet.cf 0 p) := by
  refine ⟨fun h => jAug_eq p ▸ h.map (jAug n), fun h => ?_⟩
  have nil : IsNilpotent (p - jCon n (Jets.Jet.cf 0 p)) :=
    ⟨n, jPow_nil (jInd_dvd.mpr (by rw [map_sub, jCf_con]; simp))⟩
  simpa using nil.isUnit_add_left_of_commute (h.map (jCon n)) (Commute.all _ _)

private lemma jCf_psCut (i : Fin k) (f : PowerSeries R) :
    Jets.Jet.cf i (Jets.Jet.psCut k f) = PowerSeries.coeff i.val f := by
  change Jets.Jet.cf i (Jets.Jet.trunc k (PowerSeries.trunc k f)) = _
  rw [jCf_trunc, PowerSeries.coeff_trunc, ite_eq_left i.isLt]

private lemma jAug_psCut [NeZero k] (f : PowerSeries R) :
    jAug k (Jets.Jet.psCut k f) = PowerSeries.constantCoeff f := by
  rw [jAug_eq, jCf_psCut, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff]

private lemma jPsCut_C (r : R) : Jets.Jet.psCut k (PowerSeries.C r) = jCon k r :=
  (Jets.Jet.psCut k).commutes r

private lemma jPsCut_coe (p : Polynomial R) :
    Jets.Jet.psCut k (p : PowerSeries R) = Jets.Jet.trunc k p := by
  apply jExt
  intro i
  rw [jCf_psCut, jCf_trunc, Polynomial.coeff_coe]

private lemma jPsCut_eq_zero (f : PowerSeries R) :
    Jets.Jet.psCut k f = 0 ↔ PowerSeries.X ^ k ∣ f := by
  constructor
  · intro h
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    have hc := congrArg (Jets.Jet.cf ⟨d, hd⟩) h
    simpa [jCf_psCut] using hc
  · intro h
    apply jExt
    intro i
    rw [jCf_psCut, map_zero]
    exact PowerSeries.X_pow_dvd_iff.mp h i.val i.isLt

private lemma map_inverse_hom {A B : Type*} [MonoidWithZero A] [MonoidWithZero B]
    (f : A →*₀ B) {x : A} (hx : IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (u.map f.toMonoidHom)).symm

end JetHelpers

section LocalPolys

open Polynomial

private def bPolys {B : Type*} [CommRing B] (R : Subring B) : Subring B[X] :=
  liftsRing R.subtype

private lemma bPolys_mem {B : Type*} [CommRing B] {R : Subring B} {f : B[X]} :
    f ∈ bPolys R ↔ ∀ n, f.coeff n ∈ R := by
  simp [bPolys, ← lifts_iff_liftsRing, lifts_iff_coeff_lifts]

private lemma bPolys_cf {B : Type*} [CommRing B] {R : Subring B} {f : B[X]}
    (h : f ∈ bPolys R) : ∀ n, f.coeff n ∈ R :=
  bPolys_mem.mp h

private lemma bPolys_c {B : Type*} [CommRing B] {R : Subring B} {a : B} (ha : a ∈ R) :
    C a ∈ bPolys R := by
  rw [bPolys_mem]
  intro n
  rw [coeff_C]
  split <;> simp_all

private lemma bPolys_x {B : Type*} [CommRing B] {R : Subring B} :
    (X : B[X]) ∈ bPolys R :=
  X_mem_lifts _

private lemma bPolys_lift {B : Type*} [CommRing B] {R : Subring B} {f : B[X]} :
    f ∈ bPolys R ↔ ∃ f' : R[X], f'.map R.subtype = f :=
  mem_lifts _

private lemma bPolys_comp {B : Type*} [CommRing B] {R : Subring B} {f g : B[X]}
    (hf : f ∈ bPolys R) (hg : g ∈ bPolys R) : f.comp g ∈ bPolys R := by
  obtain ⟨a, rfl⟩ := bPolys_lift.mp hf
  obtain ⟨b, rfl⟩ := bPolys_lift.mp hg
  exact bPolys_lift.mpr ⟨a.comp b, by rw [map_comp]⟩

private lemma bPolys_eval {B : Type*} [CommRing B] {R : Subring B} {f : B[X]}
    (hf : f ∈ bPolys R) {a : B} (ha : a ∈ R) : f.eval a ∈ R := by
  simpa using bPolys_cf (bPolys_comp hf (bPolys_c ha)) 0

private lemma bPolys_tail {B : Type*} [CommRing B] {R : Subring B} {f : B[X]}
    (hf : f ∈ bPolys R) {a : B} (ha : a ∈ R) :
    ∃ g ∈ bPolys R, ∀ b, f.eval b - f.eval a = (b - a) * g.eval b := by
  refine ⟨f.divByMonic (X - C a), ?_, ?_⟩
  · obtain ⟨f', rfl⟩ := bPolys_lift.mp hf
    refine bPolys_lift.mpr ⟨f'.divByMonic (X - C ⟨a, ha⟩), ?_⟩
    rw [map_divByMonic _ (monic_X_sub_C _)]
    simp
  · intro b
    have h := congrArg (Polynomial.eval b) (modByMonic_add_div f (X - C a))
    simp [modByMonic_X_sub_C_eq_C_eval] at h
    rw [← h]
    abel

private def bBall {q : Nat.Primes} (e : ℂ ≃+* Cp q) : Subring ℂ :=
  { carrier := {x | (World.fin e).v x ≤ 1}
    zero_mem' := by simp
    one_mem' := by simp, add_mem' := fun {x y} hx hy => ((ultra_fin e).na x y).trans (max_le hx hy)
    mul_mem' := fun {x y} hx hy => by
      change (World.fin e).v (x * y) ≤ 1
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hx ((World.fin e).v.nonneg y)).trans (by rwa [one_mul])
    neg_mem' := fun {x} hx => by
      change (World.fin e).v (-x) ≤ 1
      simpa using hx }

private def bSlice (K : Amb) {q : Nat.Primes} (e : ℂ ≃+* Cp q) : Subring ℂ :=
  K.toSubring ⊓ bBall e

private lemma record_iff {K : Amb} {q : Nat.Primes} {e : ℂ ≃+* Cp q}
    {I : Type*} {k : ℕ} {Y : I → ℂ[X]} {x : I → Jets.Jet k ℂ} :
    Jets.Record K e Y x ↔ ∃ g ∈ bPolys (bSlice K e), ∀ i, x i = Jets.Jet.trunc k (g.comp (Y i)) := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  constructor
  · rintro ⟨g, hg, hx⟩
    exact ⟨g, bPolys_mem.mpr hg, hx⟩
  · rintro ⟨g, hg, hx⟩
    exact ⟨g, bPolys_cf hg, hx⟩

private lemma eval_close {q : Nat.Primes} {e : ℂ ≃+* Cp q} {f : ℂ[X]}
    (hf : f ∈ bPolys (bBall e)) {a b : ℂ}
    (ha : (World.fin e).v a ≤ 1) (hb : (World.fin e).v b ≤ 1) :
    (World.fin e).v (f.eval b - f.eval a) ≤ (World.fin e).v (b - a) := by
  obtain ⟨g, hg, h⟩ := bPolys_tail hf ha
  rw [h, map_mul]
  exact mul_le_of_le_one_right ((World.fin e).v.nonneg _) (bPolys_eval hg hb)

open Classical in
private lemma poly_interpolate {q : Nat.Primes} {e : ℂ ≃+* Cp q} {K : Amb}
    {s : Finset ℂ} {f : ℂ[X]}
    (hs : ∀ a ∈ s, a ∈ bSlice K e) (hf : f ∈ bPolys (bBall e))
    (he : ∀ a ∈ s, f.eval a ∈ K) :
    ∃ g ∈ bPolys (bSlice K e), ∀ a ∈ s, g.eval a = f.eval a := by
  induction s using Finset.induction generalizing f with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hs he
    obtain ⟨t, ht, h⟩ := bPolys_tail hf hs.1.2
    obtain ⟨g, hg, hg'⟩ := ih hs.2 ht (by
      intro b hb
      have hn : b ≠ a := by rintro rfl; exact ha hb
      rw [← mul_div_cancel_left₀ (t.eval b) (sub_ne_zero.mpr hn), ← h]
      exact K.div_mem (K.sub_mem (he.2 b hb) he.1) (K.sub_mem (hs.2 b hb).1 hs.1.1))
    refine ⟨C (f.eval a) + (X - C a) * g,
      Subring.add_mem _ (bPolys_c ⟨he.1, bPolys_eval hf hs.1.2⟩)
        (mul_mem (sub_mem bPolys_x (bPolys_c hs.1)) hg), ?_⟩
    rw [Finset.forall_mem_insert]
    refine ⟨by simp, ?_⟩
    intro b hb
    simp [hg' b hb, ← h]

end LocalPolys

/-! ## Section 2: Recording Rings at Order Zero and Finite Cuts (Bridge/Record.lean) -/

section RecordSec

open Polynomial

variable {q : Nat.Primes} {I : Type*} {K : Amb} {e : ℂ ≃+* Cp q}
  {Y : I → ℂ[X]} {z : I → ℂ} {k : ℕ}

private def terms (K : Amb) (e : ℂ ≃+* Cp q) (z : I → ℂ) : Subring (I → ℂ) :=
  { carrier := {x | ∃ f ∈ bPolys (bSlice K e), ∀ i, x i = f.eval (z i)}
    zero_mem' := ⟨0, zero_mem _, by simp⟩
    one_mem' := ⟨1, one_mem _, by simp⟩, add_mem' := by
      rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
      exact ⟨_, Subring.add_mem _ hf hg, by simp [ha, hb]⟩
    mul_mem' := by
      rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
      exact ⟨_, mul_mem hf hg, by simp [ha, hb]⟩
    neg_mem' := by
      rintro a ⟨f, hf, ha⟩
      exact ⟨_, neg_mem hf, by simp [ha]⟩ }

private lemma terms_const {a : ℂ} (ha : a ∈ bSlice K e) :
    (fun _ : I => a) ∈ terms K e z :=
  ⟨_, bPolys_c ha, by simp⟩

private lemma terms_eval (hz : ∀ i, z i ∈ bSlice K e) {x : I → ℂ} (hx : x ∈ terms K e z)
    (i : I) : x i ∈ bSlice K e := by
  obtain ⟨_, hf, h⟩ := hx
  rw [h]
  exact bPolys_eval hf (hz i)

private lemma terms_unit [Finite I] (hz : ∀ i, z i ∈ bSlice K e)
    (x : terms K e z) (hx : ∀ i, (World.fin e).v (x.val i) = 1) : IsUnit x := by
  classical
  have h (s : Finset I) : ∃ y ∈ terms K e z, ∀ i ∈ s, x.val i * y i = 1 := by
    induction s using Finset.induction with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      let c := (x.val j)⁻¹
      have hc : c ∈ bSlice K e := by
        refine ⟨K.inv_mem (terms_eval hz x.property j).1, ?_⟩
        change (World.fin e).v ((x.val j)⁻¹) ≤ 1
        rw [map_inv₀, hx, inv_one]
      refine ⟨_, Subring.add_mem _ hy
        (mul_mem (sub_mem (one_mem _) (mul_mem x.property hy)) (terms_const hc)), ?_⟩
      rw [Finset.forall_mem_insert]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply]
      constructor
      · have h' : x.val j * c = 1 :=
          mul_inv_cancel₀ ((World.fin e).v.pos_iff.mp (by rw [hx]; exact one_pos))
        linear_combination (1 - x.val j * y j) * h'
      · intro i hi
        simp [hy' i hi]
  letI := Fintype.ofFinite I
  obtain ⟨y, hy, hy'⟩ := h Finset.univ
  exact IsUnit.of_mul_eq_one ⟨y, hy⟩ (Subtype.ext (funext fun i => hy' i (Finset.mem_univ i)))

private def cuts (K : Amb) (e : ℂ ≃+* Cp q) (Y : I → ℂ[X]) (k : ℕ) :
    Subring (I → Jets.Jet k ℂ) :=
  { carrier := {x | Jets.Record K e Y x}
    zero_mem' := record_iff.mpr ⟨0, zero_mem _, by simp⟩
    one_mem' := record_iff.mpr ⟨1, one_mem _, by simp⟩, add_mem' := by
      rintro a b ha hb
      obtain ⟨f, hf, ha⟩ := record_iff.mp ha
      obtain ⟨g, hg, hb⟩ := record_iff.mp hb
      exact record_iff.mpr ⟨_, Subring.add_mem _ hf hg, by simp [ha, hb]⟩
    mul_mem' := by
      rintro a b ha hb
      obtain ⟨f, hf, ha⟩ := record_iff.mp ha
      obtain ⟨g, hg, hb⟩ := record_iff.mp hb
      exact record_iff.mpr ⟨_, mul_mem hf hg, by simp [ha, hb]⟩
    neg_mem' := by
      rintro a ha
      obtain ⟨f, hf, ha⟩ := record_iff.mp ha
      exact record_iff.mpr ⟨_, neg_mem hf, by simp [ha]⟩ }

private lemma cuts_const {a : ℂ} (ha : a ∈ bSlice K e) :
    (fun _ : I => jCon k a) ∈ cuts K e Y k :=
  record_iff.mpr ⟨_, bPolys_c ha, by simp [jTrunc_C]⟩

private def tip (Y : I → ℂ[X]) (i : I) : ℂ := (Y i).eval 0

private lemma tip_mem (hy : ∀ i, Y i ∈ bPolys (bSlice K e)) (i : I) :
    tip Y i ∈ bSlice K e :=
  bPolys_eval (hy i) (zero_mem _)

private lemma augment_trunc [NeZero k] (f : ℂ[X]) (i : I) :
    jAug k (Jets.Jet.trunc k (f.comp (Y i))) = f.eval (tip Y i) := by
  rw [jAug_eq, jCf_trunc, Fin.val_zero, coeff_zero_eq_eval_zero, eval_comp]
  rfl

private lemma cuts_aug [NeZero k] {x : I → Jets.Jet k ℂ} (hx : x ∈ cuts K e Y k) :
    (fun i => jAug k (x i)) ∈ terms K e (tip Y) := by
  obtain ⟨f, hf, h⟩ := record_iff.mp hx
  exact ⟨f, hf, fun i => by dsimp only; rw [h, augment_trunc]⟩

private lemma terms_lift [NeZero k] {x : I → ℂ} (hx : x ∈ terms K e (tip Y)) :
    ∃ y ∈ cuts K e Y k, ∀ i, jAug k (y i) = x i := by
  obtain ⟨f, hf, h⟩ := hx
  exact ⟨_, record_iff.mpr ⟨f, hf, fun _ => rfl⟩, fun i => by rw [h, augment_trunc]⟩

private lemma cuts_nil [NeZero k] (x : cuts K e Y k) (hx : ∀ i, jAug k (x.val i) = 0) :
    IsNilpotent x := by
  refine ⟨k, Subtype.ext (funext fun i => ?_)⟩
  simp only [Subring.coe_pow, Pi.pow_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  exact jPow_nil (jInd_dvd.mpr (by rw [← jAug_eq, hx]))

private lemma cuts_unit [Finite I] [NeZero k] (hy : ∀ i, Y i ∈ bPolys (bSlice K e))
    (x : cuts K e Y k) (hx : ∀ i, (World.fin e).v (jAug k (x.val i)) = 1) :
    IsUnit x := by
  obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp
    (terms_unit (tip_mem hy) ⟨_, cuts_aug x.property⟩ hx)
  obtain ⟨y, hy', hy''⟩ := terms_lift (k := k) r.property
  let q' : cuts K e Y k := ⟨y, hy'⟩
  have hn : IsNilpotent (x * q' - 1) := cuts_nil _ fun i => by
    change jAug k (x.val i * y i - 1) = 0
    rw [map_sub, map_mul, map_one, hy'', sub_eq_zero]
    exact congrArg (fun z => z.val i) hr
  have h : IsUnit (x * q') := by
    simpa using hn.isUnit_add_left_of_commute isUnit_one (Commute.all ..)
  exact (IsUnit.mul_iff.mp h).1

private lemma record_inverse [Finite I] [NeZero k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : I → Matrix ι ι (Jets.Jet k ℂ)) (hy : ∀ i, Y i ∈ bPolys (bSlice K e))
    (h : ∀ a b, Jets.Record K e Y (fun i => M i a b))
    (hd : ∀ i, (World.fin e).v ((jAug k).mapMatrix (M i)).det = 1)
    (a b : ι) :
    Jets.Record K e Y (fun i => Ring.inverse (M i) a b) := by
  let m : Matrix ι ι (cuts K e Y k) := Matrix.of fun a b => ⟨_, h a b⟩
  let f (i : I) := (Pi.evalRingHom _ i).comp (cuts K e Y k).subtype
  have hm : IsUnit m := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply cuts_unit hy
    intro i
    change (World.fin e).v (jAug k (f i m.det)) = 1
    rw [RingHom.map_det, RingHom.map_det]
    exact hd i
  have heq (i) : Ring.inverse (M i) a b = (Ring.inverse m a b).val i := by
    have h1 : (f i).mapMatrix (Ring.inverse m) = Ring.inverse ((f i).mapMatrix m) :=
      map_inverse_hom (f i).mapMatrix.toMonoidWithZeroHom hm
    exact (congrFun (congrFun h1 a) b).symm
  simp only [heq]
  exact (Ring.inverse m a b).property

end RecordSec

/-! ## Section 3: Implicit Newton Lifting (Bridge/Newton.lean) -/

section NewtonSec

open MvPolynomial

variable {q : Nat.Primes} {I σ : Type*} {K : Amb} {e : ℂ ≃+* Cp q}
  {Y : I → Polynomial ℂ} {k : ℕ}

private def full (K : Amb) (e : ℂ ≃+* Cp q) (Y : I → Polynomial ℂ) :
    Subring (I → PowerSeries ℂ) :=
  { carrier := {x | ∀ k, (fun i => Jets.Jet.psCut k (x i)) ∈ cuts K e Y k}
    zero_mem' := fun k => by simp only [Pi.zero_apply, map_zero]; exact zero_mem _
    one_mem' := fun k => by simp only [Pi.one_apply, map_one]; exact one_mem _, add_mem' := fun {x y} hx hy k => by
      simp only [Pi.add_apply, map_add]
      exact Subring.add_mem _ (hx k) (hy k)
    mul_mem' := fun {x y} hx hy k => by
      simp only [Pi.mul_apply, map_mul]
      exact mul_mem (hx k) (hy k)
    neg_mem' := fun {x} hx k => by
      simp only [Pi.neg_apply, map_neg]
      exact neg_mem (hx k) }

private lemma full_const {a : ℂ} (ha : a ∈ bSlice K e) :
    (fun _ : I => PowerSeries.C a) ∈ full K e Y := by
  intro k
  simp only [jPsCut_C]
  exact cuts_const ha

private lemma full_poly {f : Polynomial ℂ} (h : f ∈ bPolys (bSlice K e)) :
    (fun i => (f.comp (Y i) : PowerSeries ℂ)) ∈ full K e Y :=
  fun _ => record_iff.mpr ⟨f, h, fun _ => jPsCut_coe _⟩

private lemma full_cc {x : I → PowerSeries ℂ} (hx : x ∈ full K e Y) :
    (fun i => PowerSeries.constantCoeff (x i)) ∈ terms K e (tip Y) := by
  simpa only [jAug_psCut] using cuts_aug (hx 1)

private lemma cuts_zero (x : I → Jets.Jet 0 ℂ) : x ∈ cuts K e Y 0 := by
  rw [show x = 0 by funext i; exact jExt fun n => Fin.elim0 n]
  exact zero_mem _

private lemma full_unit [Finite I] (hy : ∀ i, Y i ∈ bPolys (bSlice K e))
    (x : full K e Y) (hx : ∀ i, (World.fin e).v (PowerSeries.constantCoeff (x.val i)) = 1) :
    IsUnit x := by
  have hu : IsUnit x.val := Pi.isUnit_iff.mpr fun i => by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, ← (World.fin e).v.pos_iff, hx]
    exact one_pos
  obtain ⟨y, h⟩ := isUnit_iff_exists_inv.mp hu
  suffices y ∈ full K e Y from IsUnit.of_mul_eq_one ⟨y, this⟩ (Subtype.ext h)
  intro k
  rcases eq_or_ne k 0 with rfl | hk
  · exact cuts_zero _
  haveI : NeZero k := ⟨hk⟩
  let z : cuts K e Y k := ⟨_, x.property k⟩
  have hz : IsUnit z := cuts_unit hy z (by simpa [z, jAug_psCut] using hx)
  obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp hz
  have hEq : (fun i => Jets.Jet.psCut k (y i)) = r.val := by
    apply (hz.map (cuts K e Y k).subtype).mul_left_cancel
    change _ = (z * r).val
    rw [hr]
    funext i
    change Jets.Jet.psCut k (x.val i) * _ = 1
    rw [← map_mul, show x.val i * y i = 1 from congrFun h i, map_one]
  exact hEq.symm ▸ r.property

section PiMem
variable {R : Type*} [CommRing R]

private lemma pi_sum_mem {ι : Type*} {S : Subring (I → R)} {s : Finset ι} {f : I → ι → R}
    (h : ∀ j ∈ s, (fun i => f i j) ∈ S) :
    (fun i => ∑ j ∈ s, f i j) ∈ S := by
  rw [show (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, fun i => f i j by ext; simp]
  exact sum_mem h

private lemma pi_prod_mem {ι : Type*} {S : Subring (I → R)} {s : Finset ι} {f : I → ι → R}
    (h : ∀ j ∈ s, (fun i => f i j) ∈ S) :
    (fun i => ∏ j ∈ s, f i j) ∈ S := by
  rw [show (fun i => ∏ j ∈ s, f i j) = ∏ j ∈ s, fun i => f i j by ext; simp]
  exact prod_mem h

private lemma pi_aeval_mem [Algebra ℂ R] {S : Subring (I → R)}
    {f : MvPolynomial σ ℂ}
    (hf : ∀ d, (fun _ : I => algebraMap ℂ R (f.coeff d)) ∈ S)
    {x : I → σ → R} (hx : ∀ j, (fun i => x i j) ∈ S) :
    (fun i => aeval (x i) f) ∈ S := by
  rw [f.as_sum]
  simp only [map_sum, aeval_monomial, Finsupp.prod]
  exact pi_sum_mem fun d _ => mul_mem (hf d)
    (pi_prod_mem fun j _ => pow_mem (hx j) _)

private lemma square_step [Algebra ℂ R] [Fintype σ]
    (y d : σ → R) (h : ∀ i j, d i * d j = 0) (f : MvPolynomial σ ℂ) :
    aeval (y + d) f = aeval y f + ∑ i, aeval y (pderiv i f) * d i := by
  classical
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add f g ihf ihg =>
    simp only [map_add, ihf, ihg, add_mul, Finset.sum_add_distrib]
    abel
  | mul_X f j ih =>
    rw [map_mul, ih, aeval_X, Pi.add_apply]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, apply_ite (aeval y), map_zero, mul_ite, mul_zero, mul_one,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hn : (∑ i, aeval y (pderiv i f) * d i) * d j = 0 := by
      simp [Finset.sum_mul, mul_assoc, h]
    have he : (∑ i, aeval y (pderiv i f) * d i) * y j =
        ∑ i, aeval y (pderiv i f) * y j * d i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linear_combination hn + he

end PiMem

private lemma newton_solve [Finite I] [Fintype σ] [DecidableEq σ] [NeZero k]
    (hy : ∀ i, Y i ∈ bPolys (bSlice K e))
    (m : I → Matrix σ σ (Jets.Jet k ℂ))
    (hm : ∀ a b, (fun i => m i a b) ∈ cuts K e Y k)
    (hd : ∀ i, (World.fin e).v ((jAug k).mapMatrix (m i)).det = 1)
    (x : I → σ → Jets.Jet k ℂ)
    (hx : ∀ a, (fun i => (m i).mulVec (x i) a) ∈ cuts K e Y k)
    (a : σ) :
    (fun i => x i a) ∈ cuts K e Y k := by
  have hi (i) : IsUnit (m i) := by
    rw [Matrix.isUnit_iff_isUnit_det, jUnit, ← jAug_eq,
      RingHom.map_det, isUnit_iff_ne_zero, ← (World.fin e).v.pos_iff, hd]
    exact one_pos
  have h : (fun i => (Ring.inverse (m i)).mulVec ((m i).mulVec (x i)) a) ∈ cuts K e Y k := by
    simp only [Matrix.mulVec, dotProduct]
    apply pi_sum_mem
    intro b _
    exact mul_mem (show _ ∈ cuts K e Y k from record_inverse m hy hm hd a b) (hx b)
  simpa only [Matrix.mulVec_mulVec, fun i => Ring.inverse_mul_cancel _ (hi i), Matrix.one_mulVec] using h

private theorem through_implicit [Finite I] [Fintype σ] [DecidableEq σ]
    (hy : ∀ i, Y i ∈ bPolys (bSlice K e))
    (F : σ → MvPolynomial σ ℂ) (hF : ∀ a d, (F a).coeff d ∈ bSlice K e)
    (x : I → σ → PowerSeries ℂ)
    (hzero : ∀ a, (fun i => PowerSeries.constantCoeff (x i a)) ∈ terms K e (tip Y))
    (hdet : ∀ i, (World.fin e).v (Matrix.of fun a b =>
      MvPolynomial.eval (fun j => PowerSeries.constantCoeff (x i j)) (pderiv b (F a))).det = 1)
    (hout : ∀ a, (fun i => aeval (x i) (F a)) ∈ full K e Y)
    (a : σ) :
    (fun i => x i a) ∈ full K e Y := by
  intro n
  dsimp only
  induction n generalizing a with
  | zero => exact cuts_zero _
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · obtain ⟨y, hy', h⟩ := terms_lift (k := 1) (hzero a)
      suffices (fun i => Jets.Jet.psCut 1 (x i a)) = y by rwa [this]
      funext i
      apply jExt
      intro j
      rw [Subsingleton.elim j 0, ← jAug_eq, ← jAug_eq, h, jAug_psCut]
    haveI : NeZero n := ⟨hn⟩
    choose f hf he using fun b => record_iff.mp (ih b)
    let y (i) (j) : PowerSeries ℂ := (f j).comp (Y i)
    have same (i) (j) : Jets.Jet.psCut n (x i j) = Jets.Jet.psCut n (y i j) := by
      simpa [y, jPsCut_coe] using he j i
    let cut := Jets.Jet.psCut (R := ℂ) (n + 1)
    let Y' (i) (j) := cut (y i j)
    let D (i) (j) := cut (x i j) - Y' i j
    have hY (j) : (fun i => Y' i j) ∈ cuts K e Y (n + 1) :=
      (full_poly (hf j)) _
    have hD (i) (a b) : D i a * D i b = 0 := by
      dsimp only [D, Y', cut]
      rw [← map_sub, ← map_sub, ← map_mul, jPsCut_eq_zero]
      apply dvd_trans (pow_dvd_pow PowerSeries.X (show n + 1 ≤ n + n by omega))
      rw [pow_add]
      apply mul_dvd_mul <;> rw [← jPsCut_eq_zero, map_sub, same, sub_self]
    have haug (i) (j) :
        jAug (n + 1) (Y' i j) = PowerSeries.constantCoeff (x i j) := by
      dsimp only [Y', cut]
      rw [jAug_psCut]
      simpa only [jAug_psCut] using congrArg (jAug n) (same i j).symm
    suffices (fun i => D i a) ∈ cuts K e Y (n + 1) by
      simpa only [Pi.add_def, D, sub_add_cancel] using Subring.add_mem _ this (hY a)
    let M (i) := Matrix.of fun a b => aeval (Y' i) (pderiv b (F a))
    apply newton_solve hy M _ _ D _ a
    · intro a b
      exact pi_aeval_mem (fun d => cuts_const (by
        rw [coeff_pderiv]
        exact mul_mem (hF _ _) (Subring.add_mem _ (natCast_mem _ _) (one_mem _)))) hY
    · intro i
      rw [← hdet i]
      congr 2
      ext a b
      let u : Jets.Jet (n + 1) ℂ →ₐ[ℂ] ℂ :=
        { jAug (n + 1) with commutes' := jAug_con }
      change u (aeval (Y' i) _) = _
      rw [← AlgHom.comp_apply, comp_aeval]
      simp [show ∀ j, u (Y' i j) = _ from haug i]
    · intro a
      have eq (i) : (M i).mulVec (D i) a =
          cut (aeval (x i) (F a)) - aeval (Y' i) (F a) := by
        rw [← AlgHom.comp_apply, comp_aeval,
          show (fun j => cut (x i j)) = Y' i + D i by funext j; simp [D],
          square_step _ _ (hD i), add_sub_cancel_left]
        rfl
      simp only [eq]
      exact sub_mem ((hout a) _) (pi_aeval_mem (fun d => cuts_const (hF a d)) hY)

end NewtonSec

/-! ## Section 4: Plates and Packet Recording Rings (Bridge/Plate.lean) -/

section PlateSec

variable {I R σ : Type*} [CommRing R] [Algebra ℂ R] [SAV.Aug R]
variable {q : Nat.Primes}

private structure Plate (K : Amb) (e : ℂ ≃+* Cp q) (P : Subring (I → R)) : Prop where
  const : ∀ {x}, x ∈ bSlice K e → (fun _ : I => algebraMap ℂ R x) ∈ P
  unit : ∀ (x : P) (i), 1 ≤ (World.fin e).v (SAV.Aug.res (x.val i)) → IsUnit x

private structure Centers (K : Amb) (e : ℂ ≃+* Cp q) (z : I → ℂ) : Prop where
  mem : ∀ i, z i ∈ bSlice K e
  close : ∀ i j, (World.fin e).v (z i - z j) < 1

private structure Nodes (K : Amb) (e : ℂ ≃+* Cp q) (Y : I → Polynomial ℂ) : Prop where
  mem : ∀ i, Y i ∈ bPolys (bSlice K e)
  close : ∀ i j, (World.fin e).v (tip Y i - tip Y j) < 1

variable {K : Amb} {e : ℂ ≃+* Cp q} {P : Subring (I → R)}
variable {z : I → ℂ} {Y : I → Polynomial ℂ}

private lemma Plate.div (h : Plate K e P)
    {x y : I → R} (hx : x ∈ P) (hxy : (fun i => x i * y i) ∈ P)
    (i) (hu : 1 ≤ (World.fin e).v (SAV.Aug.res (x i))) :
    y ∈ P := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp (h.unit ⟨_, hx⟩ i hu)
  have : a.val * x = 1 := by
    rw [mul_comm]
    exact congrArg Subtype.val ha
  rw [← one_mul y, ← this, mul_assoc]
  exact mul_mem a.property hxy

private lemma Plate.unit_each (h : Plate K e P) {x : I → R} (hx : x ∈ P)
    (i) (hu : 1 ≤ (World.fin e).v (SAV.Aug.res (x i))) (j) :
    IsUnit (x j) :=
  (h.unit ⟨_, hx⟩ i hu).map ((Pi.evalRingHom _ j).comp P.subtype)

private lemma Nodes.centers (h : Nodes K e Y) : Centers K e (tip Y) :=
  ⟨tip_mem h.mem, h.close⟩

private lemma Centers.top (h : Centers K e z) : Centers ⊤ e z :=
  ⟨fun i => ⟨trivial, (h.mem i).2⟩, h.close⟩

private lemma Centers.close_terms (h : Centers K e z) {x : I → ℂ} (hx : x ∈ terms K e z)
    (i j) : (World.fin e).v (x i - x j) < 1 := by
  obtain ⟨f, hf, he⟩ := hx
  rw [he, he]
  exact (eval_close (bPolys_mem.mpr fun n => (bPolys_cf hf n).2)
    (h.mem j).2 (h.mem i).2).trans_lt (h.close i j)

private lemma Centers.transfer (h : Centers K e z) {x : I → ℂ} (hx : x ∈ terms K e z)
    (i) (hu : 1 ≤ (World.fin e).v (x i)) (j) : (World.fin e).v (x j) = 1 := by
  refine le_antisymm (terms_eval h.mem hx j).2 ?_
  have hc := h.close_terms hx i j
  have hle : (World.fin e).v (x i) ≤ max ((World.fin e).v (x i - x j)) ((World.fin e).v (x j)) :=
    (congrArg (World.fin e).v (sub_add_cancel (x i) (x j))).symm.le.trans ((ultra_fin e).na ..)
  exact (le_max_iff.mp (hu.trans hle)).resolve_left hc.not_ge

private lemma Centers.plate [Finite I] (h : Centers K e z) : Plate K e (terms K e z) where
  const := terms_const
  unit x i hi := terms_unit h.mem x (h.transfer x.property i hi)

private abbrev psRing (K : Amb) (e : ℂ ≃+* Cp q) (Y : I → Polynomial ℂ) :
    Subring (I → MvPowerSeries Unit ℂ) :=
  full K e Y

private lemma Nodes.plate [Finite I] (h : Nodes K e Y) : Plate K e (psRing K e Y) where
  const := full_const
  unit x i hi := full_unit h.mem x (h.centers.transfer (full_cc x.property) i hi)

private lemma Centers.descend [Finite I] (h : Centers K e z) {x : I → ℂ}
    (hx : x ∈ terms ⊤ e z) (hk : ∀ i, x i ∈ K) : x ∈ terms K e z := by
  classical
  letI := Fintype.ofFinite I
  obtain ⟨f, hf, he⟩ := hx
  let s := Finset.univ.image z
  have hs (a) (ha : a ∈ s) : a ∈ bSlice K e := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact h.mem i
  obtain ⟨g, hg, hg'⟩ := poly_interpolate hs (bPolys_mem.mpr fun n => (bPolys_cf hf n).2)
    (fun a ha => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      rw [← he]
      exact hk i)
  exact ⟨g, hg, fun i => (he i).trans (hg' _ (by simp [s])).symm⟩

section PacketRing

open MvPowerSeries

private def packHom (σ : Type*) (Q : Subring (I → MvPowerSeries Unit ℂ)) :
    MvPowerSeries σ Q →+* (I → MvPowerSeries (Unit ⊕ σ) ℂ) :=
  RingHom.pi (fun i => (curry Unit σ ℂ).symm.toRingEquiv.toRingHom.comp
    (map ((Pi.evalRingHom _ i).comp Q.subtype)))

private def packRing (σ : Type*) (K : Amb) (e : ℂ ≃+* Cp q) (Y : I → Polynomial ℂ) :
    Subring (I → MvPowerSeries (Unit ⊕ σ) ℂ) :=
  (packHom σ (psRing K e Y)).range

private lemma coeff_packHom (Q : Subring (I → MvPowerSeries Unit ℂ))
    (f : MvPowerSeries σ Q) (d i) :
    coeff d (curry Unit σ ℂ (packHom σ Q f i)) = (coeff d f).val i := by
  unfold packHom
  simp only [RingHom.pi_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, AlgEquiv.apply_symm_apply, coeff_map]
  rfl

private lemma mem_packRing {x : I → MvPowerSeries (Unit ⊕ σ) ℂ} :
    x ∈ packRing σ K e Y ↔
      ∀ d, (fun i => coeff d (curry Unit σ ℂ (x i))) ∈ psRing K e Y := by
  constructor
  · rintro ⟨f, rfl⟩ d
    simp only [coeff_packHom]
    exact (coeff d f).property
  · intro h
    let f : MvPowerSeries σ (psRing K e Y) := fun d => ⟨_, h d⟩
    refine ⟨f, ?_⟩
    funext i
    apply (curry Unit σ ℂ).injective
    ext d : 1
    rw [coeff_packHom]
    rfl

private lemma pack_inl {x : I → MvPowerSeries Unit ℂ} (hx : x ∈ psRing K e Y) :
    (fun i => rename Sum.inl (x i)) ∈ packRing σ K e Y := by
  classical
  apply mem_packRing.mpr
  intro d
  simp only [curry_rename_inl, coeff_C]
  split
  · exact hx
  · exact zero_mem _

private lemma pack_inr [Finite σ] {x : MvPowerSeries σ ℂ}
    (hx : ∀ d, coeff d x ∈ bSlice K e) :
    (fun _ : I => rename Sum.inr x) ∈ packRing σ K e Y := by
  apply mem_packRing.mpr
  intro d
  rw [curry_rename_inr, coeff_map]
  exact full_const (hx d)

private lemma Nodes.pack_plate [Finite I] (h : Nodes K e Y) :
    Plate K e (packRing σ K e Y) where
  const {x} hx := by
    simpa only [AlgHom.commutes] using pack_inl (σ := σ) (h.plate.const hx)
  unit := by
    rintro ⟨_, f, rfl⟩ i hi
    suffices hu : IsUnit f from hu.map (packHom σ (psRing K e Y)).rangeRestrict
    rw [isUnit_iff_constantCoeff]
    apply h.plate.unit _ i
    have h0 := coeff_coeff_curry 0 0 (packHom σ _ f i)
    rw [coeff_packHom, Finsupp.sumElim_zero_zero] at h0
    simp only [coeff_zero_eq_constantCoeff_apply] at h0
    rw [SAV.Aug.res_series, h0]
    exact hi

end PacketRing

end PlateSec

/-! ## Section 5: Recording Projective Coordinates on a Plate (Bridge/OnPlate.lean) -/

section OnPlateSec

open SAV.MX.Cone

variable {I R : Type*} [CommRing R] [Algebra ℂ R] [SAV.Aug R]
variable {q : Nat.Primes} {X : AV}

private lemma av_dup_coeff_mem [X.Standard] {K : Amb} (hX : X.Defined K) (i : X.ι) (d) :
    (X.dup i).coeff d ∈ K := by
  refine Gal.mem_iff_fixed.mpr fun g hg => ?_
  have h := congrArg (fun P => P.coeff d) (AVX.mulPoly_map X (hX hg) 2 i)
  simpa [MvPolynomial.coeff_map, AV.dup] using h

private lemma av_addPoly_coeff_mem [X.Standard] {K : Amb} (hX : X.Defined K) (i j : X.ι) (d) :
    (X.addPoly i j).coeff d ∈ K := by
  refine Gal.mem_iff_fixed.mpr fun g hg => ?_
  have h := congrArg (fun P => P.coeff d) (AVX.addPoly_map X (hX hg) i j)
  simpa [MvPolynomial.coeff_map] using h

private def On (e : ℂ ≃+* Cp q) (P : Subring (I → R)) (o : I) (a : I → X.Inf R) : Prop :=
  ∃ r : I → R, (World.fin e).v (SAV.Aug.res (r o)) = X.weight (.fin e) (a o).base ∧
    ∀ j, (fun i => r i * (a i).coord j) ∈ P

private lemma lift_aff (x : X) (j k : X.ι) :
    (X.lift x : X.Inf R).aff j k = algebraMap ℂ R (PVX.aff X.toPV x j k) := by
  rw [PV.lift, PV.Inf.map_aff]
  exact congrArg (algebraMap ℂ R) ((X.liftComplex x).res_aff j k)

variable {e : ℂ ≃+* Cp q} {P : Subring (I → R)} {o : I} {a b : I → X.Inf R}

private lemma On.map {S : Type*} [CommRing S] [Algebra ℂ S] [SAV.Aug S] {Q : Subring (I → S)}
    (ha : On e P o a) (f : R →ₐ[ℂ] S) (hf : ∀ x ∈ P, (fun i => f (x i)) ∈ Q) :
    On e Q o (fun i => (a i).map f) := by
  obtain ⟨r, hr, h⟩ := ha
  exact ⟨fun i => f (r i), by simpa, fun j => by simpa using hf _ (h j)⟩

section OnPlateMetric

variable [MetricKit] [X.Standard] [X.Algebraic]

private lemma On.of_aff (hs : X.slack.toFun (.fin e) = 1)
    {j : X.ι} (hj : X.Peak (.fin e) (a o).base j)
    (h : ∀ k, (fun i => (a i).aff j k) ∈ P) :
    On e P o a := by
  refine ⟨fun i => Ring.inverse ((a i).coord j), ?_, fun k => ?_⟩
  · rw [SAV.Aug.res_inverse, PV.Inf.reduce, map_inv₀, hj, av_weight_eq X hs]
  · simpa only [PV.Inf.aff, mul_comm] using h k

private lemma On.aff {K : Amb} (hs : X.slack.toFun (.fin e) = 1) (hp : Plate K e P)
    (ha : On e P o a) {j : X.ι} (hj : X.Peak (.fin e) (a o).base j) :
    (∀ i, X.coord (a i).base j ≠ 0) ∧ ∀ k, (fun i => (a i).aff j k) ∈ P := by
  obtain ⟨r, hr, h⟩ := ha
  have hu : 1 ≤ (World.fin e).v (SAV.Aug.res (r o * (a o).coord j)) := by
    rw [map_mul, map_mul, PV.Inf.reduce, hr, hj, av_weight_eq X hs,
      inv_mul_cancel₀ (PVU.size_pos X.toPV (.fin e) _).ne']
  have hd (i) : X.coord (a i).base j ≠ 0 := by
    simpa [SAV.Aug.isUnit_iff, PV.Inf.reduce] using (IsUnit.mul_iff.mp (hp.unit_each (h j) o hu i)).2
  refine ⟨hd, fun k => hp.div (h j) ?_ o hu⟩
  simp only [mul_assoc, mul_comm ((a _).coord _) ((a _).aff _ _),
    fun i => (a i).aff_mul_coord (hd i)]
  exact h k

private lemma On.const {K : Amb} (hs : X.slack.toFun (.fin e) = 1) (hp : Plate K e P)
    {x : X} (hx : X.Rat K x) : On e P o (fun _ => X.lift x) := by
  obtain ⟨j, hj⟩ := PVU.exists_peak X.toPV (.fin e) x
  refine On.of_aff hs hj (fun k => ?_)
  rw [lift_aff]
  exact hp.const ⟨K.div_mem (hx k) (hx j), pv_peak_aff_le X.toPV (.fin e) x hj k⟩

private lemma On.add {K : Amb} (hs : X.slack.toFun (.fin e) = 1) (hp : Plate K e P)
    (hX : X.Defined K) (ha : On e P o a) (hb : On e P o b) :
    On e P o (fun i => a i + b i) := by
  obtain ⟨r, hr, h⟩ := ha
  obtain ⟨s, hs', h'⟩ := hb
  obtain ⟨j, hj⟩ := PVU.exists_peak X.toPV (.fin e) ((a o).base - (b o).base)
  refine ⟨fun i => (a i).para (b i) * (r i * s i) ^ 2 * (a i - b i).coord j, ?_, ?_⟩
  · have hj' : (World.fin e).v (X.coord ((a o).base - (b o).base) j) =
        X.size (.fin e) ((a o).base - (b o).base) := hj
    simp only [map_mul, map_pow, PV.Inf.res_para, PV.Inf.reduce,
      PV.Inf.base_sub, PV.Inf.base_add, hr, hs', hj']
    rw [mul_pow, ← mul_assoc ((World.fin e).v _), Metric.av_weight_para X, mul_assoc,
      av_weight_eq X hs (_ - _), inv_mul_cancel₀ (PVU.size_pos X.toPV (.fin e) _).ne', mul_one]
  · intro k
    have : (fun i => pair X (r i • (a i).coord) (s i • (b i).coord) k j) ∈ P :=
      pi_aeval_mem (fun d => hp.const ⟨av_addPoly_coeff_mem hX _ _ _,
        (av_addPoly_coeff_le X (.fin e) _ _ _).trans_eq hs⟩)
        (fun _ => mul_mem (h _) (h' _))
    simpa only [pair_smul, pair_coord, mul_comm, mul_left_comm, mul_assoc] using this

private lemma Plate.iter_mem {K : Amb} (hs : X.slack.toFun (.fin e) = 1) (hp : Plate K e P)
    (hX : X.Defined K) {u : I → X.ι → R} (hu : ∀ j, (fun i => u i j) ∈ P)
    (l : ℕ) : ∀ j, (fun i => iter X l (u i) j) ∈ P := by
  induction l with
  | zero => exact hu
  | succ l ih =>
    intro j
    simp only [iter_succ]
    exact pi_aeval_mem (fun d => hp.const ⟨av_dup_coeff_mem hX _ _,
      (av_dup_coeff_le X (.fin e) _ _).trans_eq hs⟩) ih

end OnPlateMetric

end OnPlateSec

/-! ## Section 6: Interpolate Admissible Paths from Center Records (Bridge/Interpolate.lean) -/

section InterpolateSec

variable {X : AV} {q : Nat.Primes} {K : Amb} {p : SAV.AV.Params X} {I : Type*}

private structure Nice (p : SAV.AV.Params X) (e : ℂ ≃+* Cp q) : Prop where
  slack : X.slack.toFun (.fin e) = 1
  disc : Conjectures.Bsd.ShaAvDiscV1.ParamsD.Disc (paramFromSAV p) (.fin e) 1
  coeff (i d) : ((p.system p.reg_zero).q i).coeff d ∈ bBall e
  mat (i a) : (p.system p.reg_zero).A i a ∈ bBall e

private lemma cofinite_nice [X.Algebraic] (hp : p.Defined alg) :
    ∀ᶠ q : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp q, Nice p e := by
  letI : MetricKit := MetricBuild.metricKit_uncond
  have hX : X.Defined alg := av_defined_alg X
  let S := p.system p.reg_zero
  have hs : S.Defined alg := p.system_defined p.reg_zero hX hp (av_defined_rat_zero X hX)
  have hc : ∀ᶠ q in cofinite, ∀ i, ∀ d ∈ (S.q i).support, ∀ e : ℂ ≃+* Cp q,
      (S.q i).coeff d ∈ bBall e :=
    eventually_all.mpr fun _ => (eventually_all_finset _).mpr fun _ _ =>
      Slx.cofinite_v_le_one (hs.coeff ..)
  have hm : ∀ᶠ q in cofinite, ∀ i a, ∀ e : ℂ ≃+* Cp q, S.A i a ∈ bBall e :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      Slx.cofinite_v_le_one (hs.mat ..)
  have hp' : (paramFromSAV p).Defined alg := hp
  have hd_cof := (Conjectures.Bsd.ShaAvDiscV1.ParamsD.discSlack (paramFromSAV p)).cofinite'
  filter_upwards [X.slack.cofinite', hd_cof, hc, hm] with q hsl hd hc hm e
  refine ⟨hsl e, ?_, fun i d => ?_, fun i a => hm i a e⟩
  · have hgd := Conjectures.Bsd.ShaAvDiscV1.discKit_uncond.global_disc hp' (.fin e)
    simpa only [hd e, inv_one] using hgd
  · rcases eq_or_ne ((S.q i).coeff d) 0 with he | he
    · exact he.symm ▸ zero_mem _
    · exact hc i d (MvPolynomial.mem_support_iff.mpr he) e

section JacSec

open MvPolynomial hiding X

private lemma det_mem {α : Type*} [Fintype α] [DecidableEq α]
    {P : Subring (I → ℂ)} (m : I → Matrix α α ℂ)
    (hm : ∀ j k, (fun i => m i j k) ∈ P) : (fun i => (m i).det) ∈ P := by
  let M : Matrix α α P := Matrix.of fun j k => ⟨_, hm j k⟩
  suffices (fun i => (m i).det) = M.det.val by rw [this]; exact M.det.property
  funext i
  exact (((Pi.evalRingHom _ i).comp P.subtype).map_det M).symm

private lemma jac_unit {e : ℂ ≃+* Cp q} (S : p.SmoothSys 0) {z : I → ℂ}
    (hc : ∀ j d, (S.q j).coeff d ∈ bSlice K e)
    (hz : Centers K e z) (x : I → X.ι → ℂ)
    (hx : ∀ j, (fun i => x i j) ∈ terms K e z)
    (o : I) (ho : x o = 0) (i : I) :
    (World.fin e).v (Matrix.of fun j k => eval (x i) (pderiv k (S.q j))).det = 1 := by
  let m (i) := Matrix.of fun j k => eval (x i) (pderiv k (S.q j))
  have : m o = 1 := by
    ext j k
    simpa [m, ho, Matrix.one_apply, dPol_apply, Pi.single_apply] using S.jac j (Pi.single k 1)
  refine hz.transfer (det_mem m (fun j k => ?_)) o (by simp [this]) i
  have hp (d) : (pderiv k (S.q j)).coeff d ∈ bSlice K e := by
    rw [coeff_pderiv]
    exact mul_mem (hc ..) (Subring.add_mem _ (natCast_mem ..) (one_mem _))
  simpa [m] using pi_aeval_mem (f := pderiv k (S.q j)) (fun d => terms_const (hp d)) hx

end JacSec

section AdmPrescribe

variable {e : ℂ ≃+* Cp q} {Y : I → Polynomial ℂ}
variable [NumberField K] [SAV.PathKit]

private lemma adm_poly {f : Polynomial ℂ} (hf : f ∈ bPolys (bSlice K e)) :
    SAV.Adm K (σ := Unit) (f : PowerSeries ℂ) := by
  change SAV.Adm K (σ := Unit) (Polynomial.coeToPowerSeries.ringHom f)
  rw [f.as_sum_support_C_mul_X_pow, map_sum]
  apply SAV.Adm.sum
  intro i _
  rw [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  exact (SAV.Adm.C (bPolys_cf hf i).1).mul ((SAV.Adm.X ()).pow i)

open MvPowerSeries hiding X

private lemma prescribe [SAV.SmoothKit]
    (hX : X.Defined K) (hp : p.Defined K)
    (hy : Nodes K e Y) (x : I → X)
    (hr : ∀ i, X.Rat K (x i)) (hg : ∀ i, p.Reg (x i))
    (hx : ∀ a, (fun i => p.eval (x i) a) ∈ terms K e (tip Y)) :
    ∃ t : I → X.Arc Unit, (∀ i, (t i).base = x i) ∧ (∀ i, (t i).Adm K) ∧
      ∀ a, (fun i => p.evalInf (t i) a) ∈ psRing K e Y := by
  choose f hf heq using fun a => hx a
  let u (i) (a) : MvPowerSeries Unit ℂ := (((f a).comp (Y i)) : PowerSeries ℂ)
  let inc (i) (a) := u i a - C (p.eval (x i) a)
  have hcc (i a) : constantCoeff (u i a) = p.eval (x i) a := by
    change PowerSeries.constantCoeff _ = _
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_comp]
    exact (heq a i).symm
  have hs (i) : HasSubst (inc i) :=
    hasSubst_of_constantCoeff_zero (by simp [inc, hcc])
  refine ⟨fun i => (p.arc (x i)).subst (inc i), by simp, fun i => ?_, fun a => ?_⟩
  · exact (p.adm_arc hX hp (hr i) (hg i)).subst (hs i) (fun a =>
      (adm_poly (bPolys_comp (hf a) (hy.mem i))).sub
        (SAV.Adm.C (terms_eval hy.centers.mem (hx a) i).1))
  · have ht (i) : p.evalInf ((p.arc (x i)).subst (inc i)) a = u i a := by
      rw [PV.Inf.subst_eq_map _ (hs i), p.evalInf_map, p.evalInf_arc (hg i),
        map_add, substAlgHom_apply, subst_X (hs i), substAlgHom_apply, subst_C]
      simp [inc]
    simp only [ht]
    exact full_poly (hf a)

end AdmPrescribe

section InterpMain

variable [MetricKit] [X.Standard] [X.Algebraic] {e : ℂ ≃+* Cp q} {Y : I → Polynomial ℂ}

private lemma den_peak (hs : X.slack.toFun (.fin e) = 1) : X.Peak (.fin e) 0 X.den := by
  have h := Metric.av_weight_upper X (.fin e) 0
  rw [hs, Metric.av_weight_zero X, one_mul] at h
  rw [PV.Peak, SAV.AV.coord_zero_den, map_one]
  exact (PVU.one_le_size X.toPV (.fin e) 0).antisymm h

private lemma recover [Finite I] (hX : X.Defined K) (hp : p.Defined K)
    (hn : Nice p e) (hy : Nodes K e Y)
    (o : I) (x : I → X) (ho : x o = 0)
    (hg : ∀ i, p.Reg (x i))
    (ha : ∀ j, (fun i => PVX.aff X.toPV (x i) X.den j) ∈ terms K e (tip Y))
    (t : I → X.Arc Unit) (ht : ∀ i, (t i).base = x i)
    (he : ∀ a, (fun i => p.evalInf (t i) a) ∈ psRing K e Y) :
    On e (psRing K e Y) o t := by
  let S := p.system p.reg_zero
  have hS := p.system_defined p.reg_zero hX hp (av_defined_rat_zero X hX)
  have hc (i d) : (S.q i).coeff d ∈ bSlice K e := ⟨hS.coeff .., hn.coeff ..⟩
  let c := PVX.aff X.toPV 0 X.den
  have hz (j) : c j ∈ bSlice K e := by
    simpa [ho, c] using terms_eval hy.centers.mem (ha j) o
  let u (i) (j) := (t i).aff X.den j - algebraMap ℂ _ (c j)
  let z (i) (j) := PowerSeries.constantCoeff (u i j)
  have ez (i j) : z i j = PVX.aff X.toPV (x i) X.den j - c j := by
    change SAV.Aug.res ((t i).aff _ j - _) = _
    rw [map_sub, PV.Inf.res_aff, ht, AlgHom.commutes, Algebra.algebraMap_self_apply]
  have low (j) : (fun i => z i j) ∈ terms K e (tip Y) := by
    simp only [ez]
    exact sub_mem (ha j) (terms_const (hz j))
  have hz0 : z o = 0 := by funext j; simp [ez, ho, c]
  refine On.of_aff hn.slack (j := X.den) (by rw [ht, ho]; exact den_peak hn.slack)
    (fun j => ?_)
  suffices (fun i => u i j) ∈ psRing K e Y by
    simpa only [Pi.add_def, u, sub_add_cancel] using Subring.add_mem _ this (hy.plate.const (hz j))
  refine through_implicit hy.mem S.q hc u low (jac_unit S hc hy.centers z low o hz0) ?_ j
  intro k
  have eout (i) : MvPolynomial.aeval (u i) (S.q k) =
      ∑ a, algebraMap ℂ _ (S.A k a) * p.evalInf (t i) a := by
    have hd : X.coord (t i).base X.den ≠ 0 := by rw [ht]; exact (hg i).1
    simpa only [p.eval_zero, Pi.zero_apply, map_zero, sub_zero] using S.eqn_inf k (t i) hd
  change (fun i => MvPolynomial.aeval (u i) _) ∈ psRing K e Y
  simp only [eout]
  exact pi_sum_mem fun a _ =>
    mul_mem (hy.plate.const ⟨hS.mat k a, hn.mat k a⟩) (he a)

private theorem Nice.interpolate [Finite I] [SAV.PathKit] [SAV.SmoothKit] [NumberField K]
    (hn : Nice p e) (hX : X.Defined K) (hp : p.Defined K)
    (hy : Nodes K e Y) (o : I) (x : I → X) (ho : x o = 0)
    (hr : ∀ i, X.Rat K (x i))
    (hx : On e (terms ⊤ e (tip Y)) o (fun i => X.lift (x i))) :
    ∃ t : I → X.Arc Unit, (∀ i, (t i).base = x i) ∧
      (∀ i, (t i).Adm K) ∧
      On e (psRing K e Y) o t ∧
      ((∀ i, x i = 0) → ∀ i, t i = 0) := by
  by_cases hstill : ∀ i, x i = 0
  · refine ⟨fun _ => 0, by simp [hstill], fun _ => PV.Inf.adm_zero hX, ?_, by simp⟩
    simpa using On.const (o := o) hn.slack hy.plate (av_defined_rat_zero X hX)
  have hz := hy.centers
  have hd := den_peak hn.slack
  have ha (j) : (fun i => PVX.aff X.toPV (x i) X.den j) ∈ terms K e (tip Y) := by
    refine hz.descend ?_ (fun i => K.div_mem (hr i _) (hr i _))
    simpa [lift_aff] using (hx.aff hn.slack hz.top.plate (j := X.den)
      (by rw [PV.lift_base, ho]; exact hd)).2 j
  have hg (i) : p.Reg (x i) := by
    have hchord : X.chord (.fin e) (x i) 0 < 1 ^ 2 := by
      rw [pv_chord_comm, one_pow]
      refine (pv_chord_le_aff X.toPV (.fin e) 0 (x i) (PVU.peak_ne hd)).trans_lt ?_
      haveI : Ultra (World.fin e).v := ultra_fin e
      rw [loss_ultra, one_mul]
      exact sup_lt (.fin e) one_pos fun j => by
        simpa [ho, pvAff, PVX.aff] using hz.close_terms (ha j) o i
    obtain ⟨t', ht', heq⟩ := hn.disc.surj hchord
    rw [← heq]
    exact hn.disc.reg ht'
  have hm (a j) : p.mat a j ∈ bSlice K e :=
    ⟨hp a j, show (World.fin e).v (p.mat a j) ≤ 1 by
      simpa [paramFromSAV] using hn.disc.mat a j⟩
  obtain ⟨t, ht, hadm, he⟩ := prescribe hX hp hy x hr hg (fun a =>
    pi_sum_mem fun j _ => mul_mem (terms_const (hm a j)) (ha j))
  exact ⟨t, ht, hadm, recover hX hp hn hy o x ho hg ha t ht he, fun h => (hstill h).elim⟩

end InterpMain

end InterpolateSec

/-! ## Section 7: Recording Frame Evaluations (Bridge/Frame.lean) -/

section FrameSec

open SAV.MX SAV.MX.Cone

variable {X : AV} [X.Standard] {σ I : Type*} {l m n : ℕ}

private lemma frame_clear (b : X.ι → ℂ) (t : X.Arc σ) (r : MvPowerSeries σ ℂ)
    (hu : IsUnit (dot X b (iter X l (r • t.coord)))) (a : SAV.MX.Atom X l m n) :
    dot X b (iter X l (r • t.coord)) ^ (m + n) *
      SAV.MX.frameEval X b l (m + n) t (SAV.MX.atom X l m n a) =
      (∏ i, r * t.coord (a.1 i)) * ∏ i, iter X l (r • t.coord) (a.2 i) := by
  have hf : dot X b (iter X l t.coord) = t.form (4 ^ l) (SAV.MX.frame X b l) := by
    rw [iter_coord, dot_smul, form_frame]
    rfl
  rw [iter_smul, dot_smul, hf] at hu ⊢
  rw [mul_pow, SAV.MX.frameEval, mul_assoc, mul_left_comm _ (t.form (_ * _) _),
    ← mul_pow, series_cancel (IsUnit.mul_iff.mp hu).2, one_pow, mul_one,
    form_atom, iter_coord]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private lemma frame_anchor [MetricKit] [X.Algebraic] {q : Nat.Primes} {e : ℂ ≃+* Cp q}
    {b : X.ι → ℂ} (hs : X.slack.toFun (.fin e) = 1)
    (t : X.Arc σ) {r : MvPowerSeries σ ℂ}
    (hr : (World.fin e).v (SAV.Aug.res r) = X.weight (.fin e) t.base)
    (hz : X.size (.fin e) ((2 ^ l : ℕ) • t.base) ≤
      (World.fin e).v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • t.base))) :
    1 ≤ (World.fin e).v (SAV.Aug.res (dot X b (iter X l (r • t.coord)))) := by
  rw [iter_smul, dot_smul, iter_coord, dot_smul,
    map_mul, map_pow, map_mul SAV.Aug.res, map_dot X b _ (PV.Inf.reduce _),
    PV.Inf.res_normer, PV.Inf.base_nsmul, dot_cplx,
    map_mul, map_pow, map_mul, hr, ← mul_assoc, mul_comm (_ ^ _),
    ← natAbs_sq, av_weight_normer, zpow_smul, av_weight_eq X hs,
    inv_mul_eq_div, one_le_div (PVU.size_pos X.toPV (.fin e) _)]
  exact hz

private lemma On.column [MetricKit] [X.Algebraic] {q : Nat.Primes} {e : ℂ ≃+* Cp q}
    {b : X.ι → ℂ} {K : Amb} {P : Subring (I → MvPowerSeries σ ℂ)}
    (hs : X.slack.toFun (.fin e) = 1) (hp : Plate K e P) (hX : X.Defined K)
    (hb : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b)
    {o : I} {t : I → X.Arc σ} (ht : On e P o t)
    (hz : X.size (.fin e) ((2 ^ l : ℕ) • (t o).base) ≤
      (World.fin e).v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • (t o).base)))
    {κ : Type} (M : Matrix (SAV.MX.Atom X l m n) κ ℂ) (c : κ)
    (hc : ∀ a, M a c ∈ bSlice K e) :
    (fun i => SAV.MX.frameEval X b l (m + n) (t i) (SAV.MX.columns X M c)) ∈ P := by
  obtain ⟨r, hr, h⟩ := ht
  let u (i) := r i • (t i).coord
  have hi := hp.iter_mem hs hX (u := u) h l
  let f (i) := dot X b (iter X l (u i))
  have hbm (j) : b j ∈ bSlice K e := by
    refine ⟨hb.mem j, (hb.bound (.fin e) j).trans ?_⟩
    rw [W.loss_fin, one_mul]
    have h0 := Metric.av_weight_upper X (.fin e) 0
    rwa [hs, Metric.av_weight_zero X, one_mul] at h0
  have hf : f ∈ P := pi_sum_mem fun j _ => mul_mem (hp.const (hbm j)) (hi j)
  have hf0 : 1 ≤ (World.fin e).v (SAV.Aug.res (f o)) := frame_anchor hs _ hr hz
  simp only [frameEval_columns, Algebra.smul_def]
  refine pi_sum_mem fun a _ => mul_mem (hp.const (hc a)) ?_
  refine hp.div (pow_mem hf (m + n)) ?_ o (by
    rw [Pi.pow_apply, map_pow, map_pow]
    exact one_le_pow₀ hf0)
  simp only [Pi.pow_apply, f, u, fun i =>
    frame_clear b (t i) (r i) (hp.unit_each hf o hf0 i) a]
  exact mul_mem (pi_prod_mem fun _ _ => h _) (pi_prod_mem fun _ _ => hi _)

end FrameSec

/-! ## Section 8: Spans of Centers (Bridge/Spans.lean) -/

section SpansSec

variable {X : AV} {I : Type*} {q : Nat.Primes}

private structure Span (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (e : ℂ ≃+* Cp q)
    (Y : I → Polynomial ℂ) (o : I) (z : I → X) : Prop where
  nodes : Nodes A.K e Y
  site : ∀ i, z i ∈ A.Z
  related : On e (terms ⊤ e (tip Y)) o (fun i => X.lift (z i - z o))

private lemma extendFinite {K : Amb} [NumberField K] {q : Nat.Primes} (v : FinEmb K q) :
    ∃ e : ℂ ≃+* Cp q, ∀ x : K, e x = v x := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  haveI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  exact Conjectures.Bsd.ShaAvBridgeV1.extend_pair_Cp K.val.toRingHom v

private lemma inertia_eval {K : Type*} [Field K] [NumberField K] {q : Nat.Primes}
    {σ τ : Gal(K/ℚ)} {v : FinEmb K q}
    (h : IsInertia v (σ * τ⁻¹)) (x : K)
    (hx : letI : Fact q.val.Prime := ⟨q.property⟩; ‖v (τ x)‖ ≤ 1) :
    letI : Fact q.val.Prime := ⟨q.property⟩
    ‖v (σ x) - v (τ x)‖ < 1 ∧ ‖v (σ x)‖ ≤ 1 := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  have he : ‖v (σ x) - v (τ x)‖ < 1 := by simpa using h (τ x) hx
  exact ⟨he, by simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le he.le hx)⟩

private def circleBase {K : Amb} [NumberField K] [IsGalois ℚ K] {q : Nat.Primes}
    (w : FinEmb K q) (τ : Gal(K/ℚ)) : Jets.Circle w τ :=
  ⟨τ, fun x _ => by
    letI : Fact q.val.Prime := ⟨q.property⟩
    simp⟩

private lemma circle_finite {K : Amb} [NumberField K] [IsGalois ℚ K] {q : Nat.Primes}
    (w : FinEmb K q) (τ : Gal(K/ℚ)) : Finite (Jets.Circle w τ) := by
  unfold Jets.Circle
  infer_instance

section RamSpan

variable (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X)

private lemma row_nodes {w : FinEmb A.K q} {τ : Gal(A.K/ℚ)} {e : ℂ ≃+* Cp q}
    (he : ∀ x : A.K, e x = w (τ x)) :
    letI := A.num; letI := A.gal
    Nodes A.K e (fun σ : Jets.Circle w τ => Jets.rowVar (A.h σ.val)) := by
  letI := A.num; letI := A.gal
  letI : Fact q.val.Prime := ⟨q.property⟩
  have hn (σ : Gal(A.K/ℚ)) : ‖e (A.h σ)‖ = 1 :=
    A.theta_unit q ((e.toRingHom.comp A.K.val.toRingHom).comp (σ⁻¹ : Gal(A.K/ℚ)))
  have hc (σ : Jets.Circle w τ) : ‖e (A.h σ.val) - e (A.h τ)‖ < 1 := by
    have h := inertia_eval σ.property (A.h σ.val) (by rw [← he, hn])
    rw [he, he, norm_sub_rev]
    have h1 : w (σ.val (A.h σ.val)) = w A.theta := by
      simp [Conjectures.Bsd.ShaAvArenaV2.MX.DynData.h]
    have h2 : w (τ (A.h τ)) = w A.theta := by
      simp [Conjectures.Bsd.ShaAvArenaV2.MX.DynData.h]
    simpa [h1, h2] using h.1
  refine ⟨fun σ => mul_mem (bPolys_c ⟨(A.h _).property, (hn σ.val).le⟩)
    (Subring.add_mem _ (one_mem _) bPolys_x), fun σ ρ => ?_⟩
  change ‖e _‖ < 1
  have hc' := hc ρ
  rw [norm_sub_rev] at hc'
  simpa [tip, Jets.rowVar] using
    (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (hc σ) hc')

private lemma ram_span [X.Standard] [X.Algebraic] [MetricKit]
    {w : FinEmb A.K q} {τ : Gal(A.K/ℚ)}
    (hs : ∀ e : ℂ ≃+* Cp q, X.slack.toFun (.fin e) = 1)
    {z : Gal(A.K/ℚ) → X}
    (hz : ∀ σ, z σ ∈ A.Z)
    (hf : letI := A.num; letI := A.gal;
      (∀ σ, IsInertia w (σ * τ⁻¹) → z σ = z τ) ∨ A.Follows w τ z) :
    letI := A.num; letI := A.gal
    ∃ e : ℂ ≃+* Cp q, (∀ x : A.K, e x = w (τ x)) ∧
      Span A e (fun σ : Jets.Circle w τ => Jets.rowVar (A.h σ.val)) (circleBase w τ)
        (fun σ => z σ.val) := by
  letI := A.num; letI := A.gal
  letI : Fact q.val.Prime := ⟨q.property⟩
  have : Finite (Jets.Circle w τ) := circle_finite w τ
  rcases hf with h | ⟨e, he, L, _, a, ha, g, hg, hz', gen⟩
  · obtain ⟨e, he⟩ : ∃ e : ℂ ≃+* Cp q, ∀ x : A.K, e x = w (τ x) :=
      extendFinite (K := A.K) (w.comp τ.toRingHom)
    have hy := row_nodes A he
    refine ⟨e, he, hy, fun _ => hz _, ?_⟩
    have hc (σ : Jets.Circle w τ) : z σ.val = z τ := h σ.val σ.property
    simp only [hc, circleBase, sub_self]
    exact On.const (hs e) hy.centers.top.plate (fun _ => trivial)
  · let y (σ : Jets.Circle w τ) := X.act (g σ.val) a
    have hb : y (circleBase w τ) = a := by
      have hgτ := (hz' τ (circleBase w τ).property).1
      exact X.toPV.coord_injective (funext fun i => by
        dsimp only [y, circleBase]
        rw [hgτ.toStable.coord_act, hg _ (ha i)])
    have hy := row_nodes A he
    refine ⟨e, he, hy, fun _ => hz _, ?_⟩
    have hd (σ : Jets.Circle w τ) : z σ.val - z (circleBase w τ).val = y σ + -a :=
      (hz' _ σ.property).2.trans (sub_eq_add_neg ..)
    simp only [hd, PV.Inf.lift_add]
    have hp := hy.centers.top.plate
    have hXtop : X.Defined ⊤ := fun _ hg' => A.defined (Fixes.mono hg' le_top)
    refine On.add (hs e) hp hXtop ?_ (On.const (hs e) hp (fun _ => trivial))
    obtain ⟨j, hj⟩ := PVU.exists_peak X.toPV (.fin e) a
    refine On.of_aff (hs e) (j := j) (by rwa [PV.lift_base, hb]) (fun k => ?_)
    obtain ⟨f, hf', heq⟩ := gen (PVX.aff X.toPV a j k) (L.div_mem (ha k) (ha j))
      (pv_peak_aff_le X.toPV (.fin e) a hj k)
    refine ⟨f, bPolys_mem.mpr (fun i => ⟨trivial, hf' i⟩), fun σ => ?_⟩
    have hgσ := (hz' _ σ.property).1
    simpa [lift_aff, y, PVX.aff, hgσ.toStable.coord_act, tip, Jets.rowVar] using
      (heq _ σ.property).symm

end RamSpan

section MeetSpan

private lemma pair_nodes (K : Amb) (e : ℂ ≃+* Cp q) :
    Nodes K e (Jets.pairNode q) := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  refine ⟨?_, ?_⟩
  · rintro (_ | _)
    · exact bPolys_x
    · exact Subring.add_mem _ bPolys_x (bPolys_c (natCast_mem ..))
  · have h : (World.fin e).v (q.val : ℂ) < 1 := by
      change ‖e (q.val : ℂ)‖ < 1
      rw [map_natCast]
      exact cp_norm_nat_lt.mpr dvd_rfl
    rintro (_ | _) (_ | _) <;> simp [tip, Jets.pairNode, Jets.pair, h]

open Polynomial hiding X in
private lemma pair_term (K : Amb) [NumberField K] [IsGalois ℚ K] {e : ℂ ≃+* Cp q}
    (hu : Unram K q) (x : Bool → ℂ)
    (hx : ∀ i, x i ∈ K)
    (hb : (World.fin e).v (x true) ≤ 1)
    (hc : (World.fin e).v (x false - x true) < 1) :
    x ∈ terms ⊤ e (tip (Jets.pairNode q)) := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  let r := x false - x true
  have hn : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  have hr : (World.fin e).v (r / q.val) ≤ 1 := by
    rw [map_div₀, div_le_one ((World.fin e).v.pos hn)]
    change ‖e _‖ ≤ ‖e _‖
    rw [map_natCast, cp_norm_p]
    exact Conjectures.Bsd.ShaAvBridgeV1.RC.Unram.le_inv_p hu
      (e.toRingHom.comp K.val.toRingHom) (x := ⟨r, K.sub_mem (hx _) (hx _)⟩) hc
  refine ⟨C (x true) + C (r / q.val) * (C (q.val : ℂ) - Polynomial.X),
    Subring.add_mem _ (bPolys_c ⟨trivial, hb⟩) (mul_mem (bPolys_c ⟨trivial, hr⟩)
      (sub_mem (bPolys_c (natCast_mem ..)) bPolys_x)), ?_⟩
  rintro (_ | _) <;> simp [tip, Jets.pairNode, Jets.pair, hn, r]

private lemma meet_span [X.Standard] [X.Algebraic] [MetricKit]
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) {e : ℂ ≃+* Cp A.p}
    (hs : X.slack.toFun (.fin e) = 1)
    {z t : X} (hz : z ∈ A.Z) (ht : t ∈ A.Z)
    (hc : X.chord (.fin e) (z - t) 0 < 1) :
    Span A e (Jets.pairNode A.p) true (Jets.pair z t) := by
  letI := A.num; letI := A.gal
  have hm : ∀ i, Jets.pair z t i ∈ A.Z
    | false => hz
    | true => ht
  have hj := den_peak hs
  refine ⟨pair_nodes .., hm, On.of_aff hs (j := X.den)
    (by rw [PV.lift_base, sub_self]; exact hj) (fun k => ?_)⟩
  simp only [lift_aff, Algebra.algebraMap_self_apply]
  apply pair_term A.K A.unram
  · intro i
    have hr := av_defined_rat_sub X A.defined (A.rat _ (hm i)) (A.rat _ (hm true))
    exact A.K.div_mem (hr _) (hr _)
  · rw [sub_self]
    exact pv_peak_aff_le X.toPV (.fin e) 0 hj k
  · rw [sub_self, ← (World.fin e).v.map_neg, neg_sub]
    rw [pv_chord_comm] at hc
    obtain ⟨hy, hy'⟩ :=
      Conjectures.Bsd.ShaAvDiscV1.AffExt.peak_aff_bound_of_chord hj
        (by simpa [W.loss_fin] using hc)
    rw [W.loss_fin] at hy'
    have hsup0 : (World.fin e).sup (PVX.aff X.toPV 0 X.den) ≤ 1 :=
      W.sup_le (.fin e) zero_le_one (pv_peak_aff_le X.toPV (.fin e) 0 hj)
    have hsub := PVX.aff_sub_le X.toPV (.fin e) (PVU.peak_ne hj) hy
    have hle : (World.fin e).sup (PVX.aff X.toPV 0 X.den - PVX.aff X.toPV (z - t) X.den) ≤
        X.chord (.fin e) 0 (z - t) := by
      have hnn := PVX.chord_nonneg X.toPV (.fin e) 0 (z - t)
      have hs0 := W.sup_nonneg (.fin e) (PVX.aff X.toPV 0 X.den)
      have hs1 := W.sup_nonneg (.fin e) (PVX.aff X.toPV (z - t) X.den)
      calc (World.fin e).sup (PVX.aff X.toPV 0 X.den - PVX.aff X.toPV (z - t) X.den)
          ≤ X.chord (.fin e) 0 (z - t) * (World.fin e).sup (PVX.aff X.toPV 0 X.den) *
              (World.fin e).sup (PVX.aff X.toPV (z - t) X.den) := hsub
        _ ≤ X.chord (.fin e) 0 (z - t) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsup0 hnn) hy' hs1 (mul_nonneg hnn zero_le_one)
        _ = X.chord (.fin e) 0 (z - t) := by ring
    exact (W.le_sup (.fin e) _ k).trans_lt (hle.trans_lt hc)

end MeetSpan

end SpansSec

/-! ## Section 9: Transport Between ShaAvApproxBaseV1/ShaAvMxBaseV1 and SAV, and BridgeKit Proof -/

section TransportAndProof

open MvPowerSeries

private lemma augRes_mvps_eq (σ : Type*) :
    (inferInstance : SAV.Aug (MvPowerSeries σ ℂ)).res =
      (inferInstance : Conjectures.Bsd.ShaAvApproxBaseV1.Aug (MvPowerSeries σ ℂ)).res := by
  ext f
  rfl

private def infToP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : Conjectures.Bsd.ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (ξ : SAV.PV.Inf X R) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R where
  base := ξ.base
  coord := ξ.coord
  reduce i := by rw [← hres]; exact ξ.reduce i
  norm := ξ.norm
  vanish h h' := ξ.vanish h h'

private def infFromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : Conjectures.Bsd.ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R) :
    SAV.PV.Inf X R where
  base := ξ.base
  coord := ξ.coord
  reduce i := by rw [← hres]; exact ξ.reduce i
  norm := ξ.norm
  vanish h h' := ξ.vanish h h'

private lemma inf_eq_of_coord_eq {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [Conjectures.Bsd.ShaAvApproxBaseV1.Aug R]
    {p q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R}
    (h : ∀ i, p.coord i = q.coord i) : p = q := by
  have hb : p.base = q.base :=
    X.coord_injective (funext fun i => by rw [← p.reduce, ← q.reduce, h])
  have hc := funext h
  cases p; cases q; cases hb; cases hc; rfl

private lemma fromP257_toP257 {X : PV} {σ : Type*} (ξ : SAV.PV.Arc X σ) :
    infFromP257 (augRes_mvps_eq σ).symm (infToP257 (augRes_mvps_eq σ) ξ) = ξ :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma lift_fromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : Conjectures.Bsd.ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (x : X.pts) :
    infFromP257 hres (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X x) = SAV.PV.lift X x :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma infAdd_fromP257 {X : AV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : Conjectures.Bsd.ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res)
    (p q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) :
    infFromP257 hres (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.add X p q) =
      infFromP257 hres p + infFromP257 hres q :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma rename_fromP257 {X : PV} {σ τ : Type*}
    (p : Conjectures.Bsd.ShaAvApproxBaseV1.Arc X σ)
    (f : σ → τ) [TendstoCofinite f] :
    infFromP257 (augRes_mvps_eq τ).symm (arcRename p f) =
      (infFromP257 (augRes_mvps_eq σ).symm p).rename f :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma nsmul_toP257 {X : AV} {σ : Type*} (n : ℕ) (p : SAV.PV.Arc X.toPV σ) :
    infToP257 (augRes_mvps_eq σ) (n • p) =
      arcNsmul X n (infToP257 (augRes_mvps_eq σ) p) := by
  induction n with
  | zero => exact inf_eq_of_coord_eq fun _ => rfl
  | succ n ih =>
    rw [succ_nsmul, arcNsmul, ← ih]
    exact inf_eq_of_coord_eq fun _ => rfl

private lemma nsmul_fromP257 {X : AV} {σ : Type*} (n : ℕ)
    (p : Conjectures.Bsd.ShaAvApproxBaseV1.Arc X.toPV σ) :
    infFromP257 (augRes_mvps_eq σ).symm (arcNsmul X n p) =
      n • infFromP257 (augRes_mvps_eq σ).symm p := by
  induction n with
  | zero => exact SAV.PV.Inf.ext fun _ => rfl
  | succ n ih =>
    rw [arcNsmul, succ_nsmul, infAdd_fromP257 (augRes_mvps_eq σ).symm, ih]

private def paramFromP257 {X : AV} (p : Conjectures.Bsd.ShaAvApproxBaseV1.Params X) :
    SAV.AV.Params X where
  mat := p.mat
  center := p.center
  sep := p.sep

private lemma arc_fromP257_eq {X : AV} (p : Conjectures.Bsd.ShaAvApproxBaseV1.Params X)
    {x : X.pts} (hx : p.Reg x) :
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (p.arc x) =
      (paramFromP257 p).arc x := by
  letI : SAV.SmoothKit := smoothKit_uncond
  have hex : ∃ ξ, p.IsArc x ξ := by
    obtain ⟨ξ, hbase, hev⟩ := smoothKit_uncond.exists_arc (paramFromP257 p) x hx
    exact ⟨infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) ξ, hbase, hev⟩
  have harc : p.IsArc x (p.arc x) := by
    rw [Conjectures.Bsd.ShaAvApproxBaseV1.Params.arc, dite_eq_left hex]
    exact hex.choose_spec
  have his : (paramFromP257 p).IsArc x
      (infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (p.arc x)) :=
    ⟨harc.1, harc.2⟩
  exact his.eq_arc hx

private lemma paramInc_fromP257_eq {X : AV}
    (p : Conjectures.Bsd.ShaAvApproxBaseV1.Params X) (l : ℕ) :
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (paramInc p l) =
      (paramFromP257 p).inc l := by
  letI : SAV.PathKit := pathKit_uncond
  have hex1 : ∃ z : Conjectures.Bsd.ShaAvApproxBaseV1.Arc X.toPV (Fin (SAV.AV.g X)),
      z.base = (letI := X.add; 0) ∧ arcNsmul X (2 ^ l) z = p.arc (letI := X.add; 0) := by
    refine ⟨infToP257 (augRes_mvps_eq _) ((paramFromP257 p).inc l), ?_, ?_⟩
    · exact SAV.AV.Params.inc_base (paramFromP257 p) l
    · rw [← nsmul_toP257, SAV.PathKit.nsmul_inc (paramFromP257 p) l,
        ← arc_fromP257_eq p (by exact (paramFromP257 p).reg_zero)]
      exact inf_eq_of_coord_eq fun _ => rfl
  have hz : (infFromP257 (augRes_mvps_eq _).symm (paramInc p l)).base = (letI := X.add; 0) := by
    change (paramInc p l).base = _
    rw [paramInc, dite_eq_left hex1]
    exact hex1.choose_spec.1
  have hmul : (2 ^ l : ℕ) • infFromP257 (augRes_mvps_eq _).symm (paramInc p l) =
      (paramFromP257 p).arc (letI := X.add; 0) := by
    rw [← nsmul_fromP257, paramInc, dite_eq_left hex1, hex1.choose_spec.2,
      arc_fromP257_eq p (by exact (paramFromP257 p).reg_zero)]
  exact SAV.PathKit.nsmul_inj (paramFromP257 p) l hz
    (SAV.AV.Params.inc_base (paramFromP257 p) l)
    (hmul.trans (SAV.PathKit.nsmul_inc (paramFromP257 p) l).symm)

private def savNNData (D : Conjectures.Bsd.ShaAvApproxBaseV1.NNData) : SAV.NNData where
  data X :=
    { e := (D.data X).e
      e_pos := (D.data X).e_pos
      param := paramFromP257 (D.data X).param
      slack := (D.data X).slack }

private lemma admToP281 {σ : Type*} {K : Amb} {f : MvPowerSeries σ ℂ}
    (hf : SAV.Adm K f) : ShaAvMxBaseV1.Adm K f :=
  ⟨hf.mem, by obtain ⟨C, hC⟩ := hf.gauss; exact ⟨C, fun w => ⟨(hC w).converges, (hC w).bound⟩⟩⟩

private lemma arcAdm_toP281 {σ : Type*} {X : PV} {K : Amb} {p : SAV.PV.Arc X σ}
    (hp : p.Adm K) :
    ShaAvMxBaseV1.ArcAdm K (infToP257 (augRes_mvps_eq σ) p) :=
  ⟨fun i => admToP281 (hp.coord i)⟩

private lemma currySeries_eq {σ τ R : Type*} [CommRing R] (f : MvPowerSeries (σ ⊕ τ) R) :
    ShaAvMxBaseV1.currySeries σ τ R f = MvPowerSeries.curry σ τ R f := by
  ext b a
  rfl

private lemma pathPoint_fromP257 [D : Conjectures.Bsd.ShaAvApproxBaseV1.NNData]
    {σ : Type*} [Finite σ] (X : AV) (l : ℕ)
    (t : Conjectures.Bsd.ShaAvApproxBaseV1.Arc X.toPV σ) :
    infFromP257 (augRes_mvps_eq (σ ⊕ Fin (SAV.AV.g X))).symm
        (ShaAvMxBaseV1.pathPoint X l t) =
      @SAV.MX.pathPoint (savNNData D) X σ _ l (infFromP257 (augRes_mvps_eq σ).symm t) := by
  letI : SAV.NNData := savNNData D
  change infFromP257 _ (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.add X _ _) = _
  rw [infAdd_fromP257, rename_fromP257, rename_fromP257, paramInc_fromP257_eq]
  rfl

private lemma pathEval_eq_curry [D : Conjectures.Bsd.ShaAvApproxBaseV1.NNData]
    {ι κ : Type} (X : AV) (b : X.ι → ℂ) (l J N : ℕ) (g : ι → X.pts) (x : X.pts)
    (p : SAV.PV.Arc X.toPV Unit) (f : κ → X.pts → ℂ)
    (rc : ι × ShaAvMxBaseV1.Taylor.idx (Conjectures.Bsd.ShaAvApproxBaseV1.avWt X) N) (c : κ) :
    ShaAvMxBaseV1.pathEval X b l J N g x (infToP257 (augRes_mvps_eq Unit) p) f rc c =
      coeff rc.2.val (MvPowerSeries.curry Unit (Fin X.g) ℂ
        (SAV.MX.frameEval X b l J
          (@SAV.MX.pathPoint (savNNData D) X Unit _ l (X.lift (g rc.1 + x) + p)) (f c))) := by
  letI : SAV.NNData := savNNData D
  change coeff rc.2.val (ShaAvMxBaseV1.currySeries Unit (Fin X.g) ℂ
      (ShaAvMxBaseV1.frameEval X b l J
        (ShaAvMxBaseV1.pathPoint X l
          (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.add X
            (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV (g rc.1 + x))
            (infToP257 (augRes_mvps_eq Unit) p))) (f c))) = _
  rw [currySeries_eq]
  change coeff rc.2.val (MvPowerSeries.curry Unit (Fin X.g) ℂ
      (SAV.MX.frameEval X b l J
        (infFromP257 (augRes_mvps_eq (Unit ⊕ Fin X.g)).symm
          (ShaAvMxBaseV1.pathPoint X l
            (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.add X
              (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV (g rc.1 + x))
              (infToP257 (augRes_mvps_eq Unit) p)))) (f c))) = _
  rw [pathPoint_fromP257, infAdd_fromP257, lift_fromP257, fromP257_toP257]

private lemma dynPoint_killed [ArchTorusKit] {X : AV} [X.Algebraic]
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) {l : ℕ} (a : pGrid A.u (2 ^ l)) :
    (2 ^ l : ℕ) • dynPoint A l a = 0 :=
  ((A.torsionGrid (2 ^ l)).symm a).property

private lemma dynPoint_mem [ArchTorusKit] {X : AV} [X.Algebraic]
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) {l : ℕ} (hl : 2 ^ l ∣ A.u.D)
    (a : pGrid A.u (2 ^ l)) :
    dynPoint A l a ∈ A.Z := by
  apply A.full
  obtain ⟨d, hd⟩ := hl
  rw [hd, Nat.mul_comm, mul_smul, dynPoint_killed A a, smul_zero]

private lemma eventually_need (X : AV) {p : Nat.Primes → Prop}
    (hp : ∀ᶠ q in cofinite, p q) :
    ∀ᶠ A in large X, ∀ q ∈ A.need, p q := by
  have h : Set.Finite {q | ¬ p q} := hp
  refine ⟨h.toFinset, Eventually.of_forall ?_⟩
  intro _ A _ hg q hq
  by_contra h'
  exact hg q hq (h.mem_toFinset.mpr h')

section GoodAndProof

variable [D : Conjectures.Bsd.ShaAvApproxBaseV1.NNData]
  [hT : Conjectures.Bsd.ShaAvApproxBaseV1.NNTheory]
  [ArchTorusKit]
  [ShaAvMxBaseV1.PathKit]

private structure Good (X : AV) {q : Nat.Primes} (e : ℂ ≃+* Cp q) : Prop
    extends Nice (@SAV.AV.param (savNNData D) X) e where
  inc (l : ℕ) (j : X.ι) (d : Fin X.g →₀ ℕ) :
    MvPowerSeries.coeff d (((@SAV.AV.param (savNNData D) X).inc l).coord j) ∈ bBall e

private lemma cofinite_good (X : AV) [X.Algebraic]
    (F : Amb) [NumberField F] (hF : X.Defined F) :
    ∀ᶠ q : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp q, Good X e := by
  letI : SAV.PathKit := pathKit_uncond
  have hp : (@SAV.AV.param (savNNData D) X).Defined F := hT.param_defined X hF
  obtain ⟨C, hc⟩ := SAV.PathKit.gauss_inc (@SAV.AV.param (savNNData D) X) hF hp
  filter_upwards [cofinite_nice (hp.mono (le_alg F)), C.cofinite'] with q hn h e
  refine ⟨hn e, fun l j d => ?_⟩
  have hb := hc l (.fin e) j
  simp only [h e, inv_one, one_pow] at hb
  change (World.fin e).v _ ≤ 1
  simpa using hb.coeff_uniform one_pos d

private lemma track {X : AV} [X.Algebraic] [X.Standard]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X}
    {I : Type} [Finite I] {q : Nat.Primes} {e : ℂ ≃+* Cp q} {Y : I → Polynomial ℂ}
    {o : I} {z : I → X}
    (hg : Good X e) (hz : Span A e Y o z) :
    ∃ path : I → DynPath A,
      ((∀ i, z i = z o) → ∀ i, path i = dynStill A) ∧
      On e (psRing A.K e Y) o
        (fun i => X.lift (z i) + infFromP257 (augRes_mvps_eq Unit).symm (path i).1) := by
  letI := A.num
  letI : MetricKit := MetricBuild.metricKit_uncond
  letI : SAV.SmoothKit := smoothKit_uncond
  letI : SAV.PathKit := pathKit_uncond
  let x (i) := z i - z o
  have hr (i) := A.rat _ (hz.site i)
  have hx (i) : X.Rat A.K (x i) := av_defined_rat_sub X A.defined (hr i) (hr o)
  have hpA : (@SAV.AV.param (savNNData D) X).Defined A.K := hT.param_defined X A.defined
  obtain ⟨t, ht, hadm, h, h0⟩ := hg.toNice.interpolate A.defined hpA
    hz.nodes o x (sub_self _) hx hz.related
  let qarc (i : I) : SAV.PV.Arc X.toPV Unit := t i - X.lift (x i)
  have hqb (i) : (qarc i).base = 0 := by simp [qarc, ht]
  have hqa (i) : (qarc i).Adm A.K := (hadm i).sub (PV.Inf.adm_lift (hx i)) A.defined
  refine ⟨fun i => ⟨infToP257 (augRes_mvps_eq Unit) (qarc i), hqb i, arcAdm_toP281 (hqa i)⟩,
    ?_, ?_⟩
  · intro hc i
    apply Subtype.ext
    dsimp only
    have e0 (j) : x j = 0 := sub_eq_zero.mpr (hc j)
    have hq0 : qarc i = 0 := by
      dsimp only [qarc]
      rw [e0, PV.Inf.lift_zero, h0 e0, sub_self]
    rw [hq0]
    exact inf_eq_of_coord_eq fun _ => rfl
  · have hid (i) :
        X.lift (z i) + infFromP257 (augRes_mvps_eq Unit).symm
            (infToP257 (augRes_mvps_eq Unit) (qarc i)) =
          t i + X.lift (z o) := by
      rw [fromP257_toP257]
      dsimp only [qarc, x]
      rw [PV.Inf.lift_sub]
      abel
    simp only [hid]
    exact h.add hg.slack hz.nodes.plate A.defined
      (On.const hg.slack hz.nodes.plate (hr o))

private lemma packet {X : AV} [X.Algebraic] [X.Standard]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ}
    {I : Type} [Finite I] {q : Nat.Primes} {e : ℂ ≃+* Cp q} {Y : I → Polynomial ℂ}
    {o : I} {z : I → X}
    (hg : Good X e) (hz : Span A e Y o z)
    (path : I → DynPath A)
    (hp : On e (psRing A.K e Y) o
      (fun i => X.lift (z i) + infFromP257 (augRes_mvps_eq Unit).symm (path i).1))
    (g : X) (hr : X.Rat A.K g) :
    On e (packRing (Fin X.g) A.K e Y) o
      (fun i => @SAV.MX.pathPoint (savNNData D) X Unit _ l
        (X.lift (g + z i) + infFromP257 (augRes_mvps_eq Unit).symm (path i).1)) := by
  letI := A.num
  letI : MetricKit := MetricBuild.metricKit_uncond
  letI : SAV.PathKit := pathKit_uncond
  simp only [PV.Inf.lift_add, add_assoc]
  unfold SAV.MX.pathPoint
  refine On.add hg.slack hz.nodes.pack_plate A.defined ?_ ?_
  · exact (On.add hg.slack hz.nodes.plate A.defined
      (On.const hg.slack hz.nodes.plate hr) hp).map (MvPowerSeries.rename Sum.inl)
        (fun _ => pack_inl)
  · refine ⟨fun _ => 1, by simp [Metric.av_weight_zero X], fun j => ?_⟩
    simp only [one_mul, PV.Inf.rename_coord]
    have h := SAV.PathKit.adm_inc (@SAV.AV.param (savNNData D) X)
      A.defined (hT.param_defined X A.defined) l
    exact pack_inr (fun d => ⟨(h.coord j).mem d, hg.inc l j d⟩)

private lemma bridge {X : AV} [X.Algebraic] [X.Standard]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ}
    {I : Type} [Finite I] {q : Nat.Primes} {e : ℂ ≃+* Cp q} {Y : I → Polynomial ℂ}
    {o : I} {z : I → X}
    (W : Draw A l) (hg : Good X e) (hq : q ∈ A.need)
    (hz : Span A e Y o z) :
    letI := A.num; letI := A.gal
    ∃ path : I → DynPath A,
      ((∀ i, z i = z o) → ∀ i, path i = dynStill A) ∧
      ∀ᶠ j in atTop, Jets.Raw.Records A.K e Y (fun i => (W.pack j).eval (z i) (path i)) := by
  letI := A.num; letI := A.gal
  letI : MetricKit := MetricBuild.metricKit_uncond
  obtain ⟨path, h0, h⟩ := track hg hz
  refine ⟨path, h0, ?_⟩
  filter_upwards [W.good] with j hj
  intro k rc c
  let g := dynPoint A l rc.1
  let p (i : I) : SAV.PV.Arc X.toPV Unit := infFromP257 (augRes_mvps_eq Unit).symm (path i).1
  let t (i : I) := @SAV.MX.pathPoint (savNNData D) X Unit _ l (X.lift (g + z i) + p i)
  have ht : On e (packRing (Fin X.g) A.K e Y) o t :=
    packet hg hz path h g (A.rat _ (dynPoint_mem A W.dvd _))
  have he : (2 ^ l : ℕ) • (t o).base = (2 ^ l : ℕ) • z o := by
    have hp0 : (p o).base = 0 := (path o).2.1
    rw [show (t o).base = g + z o + (p o).base by
      simp [t, SAV.MX.pathPoint_base]]
    rw [hp0, add_zero, smul_add, dynPoint_killed A rc.1, zero_add]
  have hcol := ht.column hg.slack hz.nodes.pack_plate A.defined A.pole
    (by rw [he]; exact A.avoid q hq e (2 ^ l) W.dvd (z o) (hz.site o))
    (W.R j) c (fun a => ⟨hj.rat a c, hj.integral q hq e a c⟩)
  have hrec := (mem_packRing.mp hcol rc.2.val) k
  have hfun : (fun i => Jets.Jet.psCut k ((W.pack j).eval (z i) (path i) rc c)) =
      (fun i => Jets.Jet.psCut k (MvPowerSeries.coeff rc.2.val
        (MvPowerSeries.curry Unit (Fin X.g) ℂ
          (SAV.MX.frameEval X A.b l (W.m + W.n j) (t i) (SAV.MX.columns X (W.R j) c))))) := by
    funext i
    congr 1
    have hpi : (path i).1 = infToP257 (augRes_mvps_eq Unit) (p i) :=
      inf_eq_of_coord_eq fun _ => rfl
    change ShaAvMxBaseV1.pathEval X A.b l (W.m + W.n j) (dynN A l j) (dynPoint A l)
      (z i) (path i).1 (W.col j) rc c = _
    rw [hpi]
    exact pathEval_eq_curry X A.b l (W.m + W.n j) (dynN A l j) (dynPoint A l) (z i) (p i)
      (W.col j) rc c
  rw [hfun]
  exact hrec

private lemma all_bridges {X : AV} [X.Algebraic] [X.Standard]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ}
    (W : Draw A l)
    (hg : ∀ q ∈ A.need, ∀ e : ℂ ≃+* Cp q, Good X e) :
    letI := A.num; letI := A.gal
    Jets.Raw.SolBridge W.pack := by
  letI := A.num; letI := A.gal
  letI : MetricKit := MetricBuild.metricKit_uncond
  refine {
    ram := ?_
    meet := ?_
  }
  · intro M S i _ q hq w τ
    have : Finite (Jets.Circle w τ) := circle_finite w τ
    have g := hg q (.inr hq)
    have h := S.valid
    obtain ⟨e, he, hz⟩ := ram_span A (fun e => (g e).slack)
      (h.mem i) (h.follows q hq w τ i)
    exact ⟨e, he, bridge W (g e) (.inr hq) hz⟩
  · intro M S i _ w σ t hh
    obtain ⟨e, he, hc⟩ := hh
    have g := hg A.p (.inl rfl) e
    obtain ⟨path, _, h⟩ := bridge W g (.inl rfl) <|
      meet_span A g.slack (S.valid.mem i σ) (A.full _ (A.tor (t i)).property) (hc i)
    refine ⟨e, he, path false, path true, ?_⟩
    filter_upwards [h] with j hj
    refine (congrArg (Jets.Raw.Records _ _ _) ?_).mp hj
    funext b
    cases b <;> rfl

end GoodAndProof

theorem bridgeKit_proof
    [Conjectures.Bsd.ShaAvApproxBaseV1.NNData]
    [Conjectures.Bsd.ShaAvApproxBaseV1.NNTheory]
    [Conjectures.Bsd.ShaAvCoarseV1.SAV.ArchTorusKit]
    [Conjectures.Bsd.ShaAvMxBaseV1.PathKit] :
    Conjectures.Bsd.ShaAvMxBaseV1.BridgeKit where
  bridge X _ _ _ F _ hF := by
    filter_upwards [eventually_need X (cofinite_good X F hF)] with A hg _ l W _
    exact all_bridges W hg

end TransportAndProof

end Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.BridgeMod
