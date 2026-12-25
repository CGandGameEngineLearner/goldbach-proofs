import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U06SmoothCoreB
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.Finsupp.Weight

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Inf/Standard.lean -/
/-!
# Infinitesimal multiplication and addition factors

The factors are defined by evaluating the presenting forms in a chart around
the output of a regular map. The projective presentation calculus lifts
all identities between these factors to infinitesimal points.

-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

variable {X : AV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S] (p q : X.Inf R)

/-- Scalar factor for multiplication-by-n. -/
def normer (n : ℤ) : R :=
  p.factor X.toPV (fun x => n • x) (n.natAbs ^ 2) (X.normer n)

/-- Scalar factor for simultaneous addition and subtraction. -/
def para : R :=
  (p.pair q).factor (X.toPV.prod X.toPV) (fun z => (z.1+z.2, z.1-z.2)) 2 (fun z => X.para z.1 z.2)

@[simp] lemma res_normer (n : ℤ) : Aug.res (p.normer n) = X.normer n p.base := by
  rw [normer, res_factor]

@[simp] lemma res_para : Aug.res (p.para q) = X.para p.base q.base := by
  exact (res_factor (Y := X.toPV.prod X.toPV) (p.pair q) (fun z : X.pts × X.pts => (z.1+z.2, z.1-z.2)) 2 (fun z : X.pts × X.pts => X.para z.1 z.2)).trans rfl

@[simp] lemma map_normer (f : R →ₐ[ℂ] S) (n : ℤ) :
    (p.map f).normer n = f (p.normer n) := by simp [normer, factor]

@[simp] lemma map_para (f : R →ₐ[ℂ] S) :
    (p.map f).para (q.map f) = f (p.para q) := by
  unfold para factor
  rw [← pair_map, map_base, map_form]

@[simp] lemma lift_factor {A B : PV} (x : A) (φ : A → B) (d : ℕ) (f : A → ℂ) :
    (A.lift x : A.Inf R).factor B φ d f = algebraMap ℂ R (f x) := by
  simp [factor, var]

@[simp] lemma lift_normer (x : X) (n : ℤ) :
    (X.lift x : X.Inf R).normer n = algebraMap ℂ R (X.normer n x) := by
  simp [normer]

@[simp] lemma lift_para (x y : X) :
    (X.lift x : X.Inf R).para (X.lift y) = algebraMap ℂ R (X.para x y) := by
  simp only [para, pair_lift]; exact lift_factor (A := X.toPV.prod X.toPV) (B := X.toPV.prod X.toPV) (x, y) (fun z : X.pts × X.pts => (z.1+z.2, z.1-z.2)) 2 (fun z : X.pts × X.pts => X.para z.1 z.2)

lemma sub_eq : p - q = (p.pair q).push (PVX.av_reg_sub X) := by
  have h := (p.pair q).push_add (PVX.reg_fst X.toPV X.toPV) (X.reg_neg.comp (PVX.reg_snd X.toPV X.toPV))
  rw [(p.pair q).push_neg (PVX.reg_snd X.toPV X.toPV), ← fst, pair_fst, ← snd, pair_snd] at h
  rw [sub_eq_add_neg, ← h]
  exact (p.pair q).push_congr (funext fun z => (sub_eq_add_neg _ _).symm)

variable [X.Standard]

@[simp] lemma unit_normer (n : ℤ) : IsUnit (p.normer n) := by simp [Aug.isUnit_iff, AVX.normer_ne_zero X]
@[simp] lemma unit_para : IsUnit (p.para q) := by simp [Aug.isUnit_iff, AVX.para_ne_zero X]

lemma tracks_normer (n : ℤ) :
    Tracks p (n • p) (p.normer n) (fun x => n • x) (n.natAbs ^ 2) (X.normer n) := by
  refine ⟨PVX.av_reg_zsmul X n, fun i => ⟨X.mulPoly n i, AVX.mulPoly_homogeneous X n i, funext fun x => by change MvPolynomial.aeval (X.toPV.coord x) (X.mulPoly n i) = _; rw [MvPolynomial.aeval_eq_eval]; exact AVX.mulPoly_eval X n x i⟩, ?_, rfl⟩
  exact (p.push_zsmul (.id _) n (PVX.av_reg_zsmul X n)).trans (by rw [push_id])

lemma tracks_para :
    Tracks (p.pair q) ((p+q).pair (p-q)) (p.para q)
      (fun z => (z.1+z.2, z.1-z.2)) 2 (fun z => X.para z.1 z.2) := by
  refine ⟨X.reg_add.pair (PVX.av_reg_sub X), ?_, ?_, rfl⟩
  · intro ij
    change (fun z : X.toPV.prod X.toPV => X.para z.1 z.2 *
      (X.coord (z.1+z.2) (ofLex ij).1 * X.coord (z.1-z.2) (ofLex ij).2)) ∈ _
    simpa only [mul_assoc] using (show _ ∈ (X.toPV.prod X.toPV).forms 2 from ⟨X.addPoly (ofLex ij).1 (ofLex ij).2, AVX.addPoly_homogeneous X _ _, funext fun z => by change MvPolynomial.aeval ((X.toPV.prod X.toPV).coord z) (X.addPoly _ _) = _; rw [MvPolynomial.aeval_eq_eval]; exact (AVX.addPoly_eval X z.1 z.2 _ _).trans (mul_assoc _ _ _)⟩)
  · rw [add_eq p q, sub_eq p q]
    exact push_pair _ X.reg_add (PVX.av_reg_sub X)

lemma form_normer (n : ℤ) (i : X.ι) :
    p.form (n.natAbs ^ 2) (fun x => X.normer n x * X.coord (n • x) i) =
      p.normer n * (n • p).coord i :=
  (p.tracks_normer n).form i

lemma form_normer_pow (n : ℤ) {m : ℕ} {f : X → ℂ} (hf : f ∈ X.forms m) :
    p.form (n.natAbs ^ 2 * m) (fun x => X.normer n x ^ m * f (n • x)) =
      p.normer n ^ m * (n • p).form m f :=
  (p.tracks_normer n).pull hf

lemma form_para (i j : X.ι) :
    (p.pair q).form 2
        (fun z => X.para z.1 z.2 * X.coord (z.1+z.2) i * X.coord (z.1-z.2) j) =
      p.para q * (p+q).coord i * (p-q).coord j := by
  simp only [mul_assoc]
  exact (p.tracks_para q).form (toLex (α := X.ι × X.ι) (i,j))

set_option maxHeartbeats 800000 in
lemma form_para_pow {m : ℕ} {f g : X → ℂ} (hf : f ∈ X.forms m) (hg : g ∈ X.forms m) :
    (p.pair q).form (2*m)
        (fun z => X.para z.1 z.2 ^ m * f (z.1+z.2) * g (z.1-z.2)) =
      p.para q ^ m * (p+q).form m f * (p-q).form m g := by
  have h1 := (p.tracks_para q).pull (e := m) (g := fun z => f z.1 * g z.2) (Tracks.pv_prod_mem X.toPV X.toPV hf hg)
  rw [form_prod _ _ hf hg] at h1
  rw [← mul_assoc] at h1
  convert h1 using 1
  congr 1; funext z
  change X.para z.1 z.2 ^ m * f (z.1 + z.2) * g (z.1 - z.2) = X.para z.1 z.2 ^ m * (f (z.1 + z.2) * g (z.1 - z.2))
  ring

lemma mulPoly_eval (n : ℤ) (i : X.ι) :
    MvPolynomial.aeval p.coord (X.mulPoly n i) = p.normer n * (n • p).coord i := by
  rw [← p.form_ev (AVX.mulPoly_homogeneous X n i), ← form_normer]
  congr 1
  funext x
  exact (congrFun (MvPolynomial.aeval_eq_eval _) _).trans (AVX.mulPoly_eval X n x i)

lemma dup_eval (i : X.ι) :
    MvPolynomial.aeval p.coord (X.mulPoly 2 i) = p.normer 2 * ((2 : ℕ) • p).coord i := by
  simpa only [AV.mulPoly, two_smul] using p.mulPoly_eval 2 i

lemma addPoly_eval (i j : X.ι) :
    MvPolynomial.aeval (p.pair q).coord (X.addPoly i j) =
      p.para q * (p+q).coord i * (p-q).coord j := by
  rw [← (p.pair q).form_ev (AVX.addPoly_homogeneous X i j), ← form_para]
  congr 1
  funext z
  exact (congrFun (MvPolynomial.aeval_eq_eval _) _).trans (AVX.addPoly_eval X z.1 z.2 _ _)

@[simp] lemma normer_zero (n : ℤ) : (0 : X.Inf R).normer n = 1 := by
  rw [← lift_zero, lift_normer, AVX.normer_zero X, map_one]

lemma normer_mul (m n : ℤ) :
    p.normer (m * n) = (n • p).normer m * p.normer n ^ (m.natAbs ^ 2) := by
  rw [mul_comm ((n • p).normer m)]
  exact (p.tracks_normer _).eq (((n • p).tracks_normer m).comp (p.tracks_normer n))
    (fun x => mul_smul _ _ _)
    (by rw [Int.natAbs_mul, mul_pow, mul_comm])
    (fun x => (AVX.normer_mul X m n x).trans (mul_comm _ _))

@[simp] lemma para_zero_right : p.para 0 = 1 := by
  have i := Tracks.id p
  have c := Tracks.const p (0 : X)
  have e := ((p.tracks_para 0).comp (i.pair c)).eq (i.pair i)
    (fun x => by change (x + 0, x - 0) = (x, x); simp) rfl (fun x => by change (1 * 1) ^ 2 * X.para x 0 = 1 * 1; simp [AVX.para_zero_right X])
  simpa using e

lemma para_zero_left : (0 : X.Inf R).para p = p.normer (-1) := by
  have i := Tracks.id p
  have c := Tracks.const p (0 : X)
  have e := ((tracks_para 0 p).comp (c.pair i)).eq (i.pair (p.tracks_normer (-1)))
    (fun x => by change (0 + x, 0 - x) = (x, (-1 : ℤ) • x); simp) rfl (fun x => by change (1 * 1) ^ 2 * X.para 0 x = 1 * X.normer (-1) x; simp [AVX.para_zero_left X])
  simpa using e

lemma para_self : p.para p = p.normer 2 := by
  have i := Tracks.id p
  have c := Tracks.const p (0 : X)
  have e := ((p.tracks_para p).comp (i.pair i)).eq ((p.tracks_normer 2).pair c)
    (fun x => by change (x + x, x - x) = ((2 : ℤ) • x, 0); simp [two_smul]) rfl
    (fun x => by change (1 * 1) ^ 2 * X.para x x = X.normer 2 x * 1; simp [AVX.para_self X])
  simpa using e

lemma para_zsmul (n : ℤ) :
    (n • p).para (n • q) * p.normer n ^ 2 * q.normer n ^ 2 =
      p.para q ^ (n.natAbs ^ 2) * (p+q).normer n * (p-q).normer n := by
  have h (p q : X.Inf R) := (p.tracks_normer n).prod (q.tracks_normer n)
  rw [mul_assoc, ← mul_pow, mul_comm, mul_assoc _ ((p+q).normer n)]
  refine (((n • p).tracks_para (n • q)).comp (h p q)).eq
    ((h _ _).comp (p.tracks_para q))
    (fun z => by change (n • z.1 + n • z.2, n • z.1 - n • z.2) = (n • (z.1 + z.2), n • (z.1 - z.2)); simp only [smul_add, smul_sub]) (mul_comm _ _) (fun z => ?_)
  simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
  have hp := AVX.para_zsmul X n z.1 z.2
  change (X.normer n z.1 * X.normer n z.2) ^ 2 * X.para (n • z.1) (n • z.2) = X.para z.1 z.2 ^ n.natAbs ^ 2 * (X.normer n (z.1 + z.2) * X.normer n (z.1 - z.2))
  calc (X.normer n z.1 * X.normer n z.2) ^ 2 * X.para (n • z.1) (n • z.2)
      = X.para (n • z.1) (n • z.2) * X.normer n z.1 ^ 2 * X.normer n z.2 ^ 2 := by ring
    _ = X.para z.1 z.2 ^ n.natAbs ^ 2 * X.normer n (z.1 + z.2) * X.normer n (z.1 - z.2) := hp
    _ = X.para z.1 z.2 ^ n.natAbs ^ 2 * (X.normer n (z.1 + z.2) * X.normer n (z.1 - z.2)) := by ring

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/NN/Basic.lean -/
/-!
# Coordinates for asymptotically dense packets of jets

This file defines the fixed choice of degree, linear parameters and degree
slack. See `ShaAV.NN.Theory` for their specifications.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV

structure NN.Config (X : AV) where
  e : ℕ
  e_pos : 0 < e
  param : X.Params
  slack : ℕ

class NNData where
  data (X : AV) : NN.Config X

namespace AV

variable [NNData] (X : AV)

/-- Degree (the leading Hilbert coefficient times `g!`). -/
def e : ℕ := (NNData.data X).e

theorem e_pos : 0 < X.e := (NNData.data X).e_pos

instance : NeZero X.e := ⟨X.e_pos.ne'⟩

/-- Choice of linear parameters at the origin. -/
def param : X.Params := (NNData.data X).param

/-- Weight for jet multi-indices: parameters have degree `e`, except the last has degree `1`. -/
def wt (i : Fin X.g) : ℕ := if i.val + 1 = X.g then 1 else X.e

theorem wt_pos (i : Fin X.g) : 0 < X.wt i := by unfold wt; split; exact Nat.one_pos; exact X.e_pos

theorem wt_le (i : Fin X.g) : X.wt i ≤ X.e := by unfold wt; split; exact X.e_pos; exact le_rfl

instance : Fact (∀ i, 0 < X.wt i) := ⟨X.wt_pos⟩

/-- Additive degree slack for jet surjectivity and Hilbert bounds. -/
def jetSlack : ℕ := (NNData.data X).slack

end AV

end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/NN/Theory.lean -/
section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV

open OAI.NumberTheory.ShaFiniteness Filter MvPowerSeries

namespace AV

variable [NNData] (X : AV)

/-- Prescribe delta jets in weighted degree through `n*e`, using forms
of degree `n + jetSlack` with coefficients satisfying `S`. -/
def JetSurj (S : ℂ → Prop) : Prop :=
  ∀ (n : ℕ) (α : Fin X.g →₀ ℕ),
    ∃ f : MvPolynomial X.ι ℂ, f.IsHomogeneous (n + X.jetSlack) ∧
      (∀ i, S (f.coeff i)) ∧
      ∀ β, Finsupp.weight X.wt β ≤ n * X.e →
        coeff β (MvPolynomial.aeval (X.param.arc 0).coord f) = if β = α then 1 else 0

/-- Integral interpolation at a prime, uniformly in degree, jet and
field of definition (over each place where arc coefficients are integral). -/
def GoodJet (p : Nat.Primes) : Prop :=
  ∀ v : Pad p, (∀ j β, ‖v (coeff β ((X.param.arc 0).coord j))‖ ≤ 1) →
    ∀ F : Amb, X.Defined F → X.JetSurj (fun z => z ∈ F ∧ ‖v z‖ ≤ 1)

end AV

class NNTheory [NNData] : Prop where
  /-- Lower Hilbert bound. -/
  hilbert_lower (X : AV) (n : ℕ) :
    X.e * (n + X.g).choose X.g ≤ Module.finrank ℂ (X.forms (n + X.jetSlack))
  /-- Upper Hilbert bound. -/
  hilbert_upper (X : AV) (n : ℕ) :
    Module.finrank ℂ (X.forms n) ≤ X.e * (n + X.jetSlack + X.g).choose X.g
  /-- Chosen parameters are defined over any field of definition of the variety. -/
  param_defined (X : AV) {F : Amb} : X.Defined F → X.param.Defined F
  /-- Interpolation over a field of definition. -/
  jetSurj (X : AV) {F : Amb} : X.Defined F → X.JetSurj (· ∈ F)
  /-- Interpolation integral at a good place. -/
  eventually_goodJet (X : AV) [X.Algebraic] : ∀ᶠ p in cofinite, X.GoodJet p
  /-- Expansion at a regular center detects forms. -/
  detect {X : AV} (p : X.Params) {x : X} (hx : p.Reg x)
    {d : ℕ} {f : MvPolynomial X.ι ℂ} (hf : f.IsHomogeneous d)
    (h : MvPolynomial.aeval (p.arc x).coord f = 0) : X.ev f = 0

namespace AV
export NNTheory (hilbert_lower hilbert_upper param_defined jetSurj eventually_goodJet)
namespace Params
export NNTheory (detect)
end Params
end AV

end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end
