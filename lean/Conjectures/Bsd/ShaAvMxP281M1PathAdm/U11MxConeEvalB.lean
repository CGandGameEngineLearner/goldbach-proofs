import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U11MxConeEvalA

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX
open Conjectures.Bsd.ShaAvArenaV2

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Eval/Packet.lean -/
/-!
# Packets and transfers

We expand near a center by adding an independent increment with `g`
parameters, the formal parameters downstairs, lifted upstairs via
the multiplication isogeny (see `inc`). In `packet` the center is
an ordinary point; in `pathPacket` the center may itself vary with
auxiliary probe variables. The coefficients through a given packet
weight give transfer matrices. All evaluations are normalized in the
same frame, determined by the hyperplane `b` downstairs.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

variable [NNData] (X : AV) (b : X.ι → ℂ)
variable {σ : Type*} [Finite σ]

def packetPoint (l : ℕ) (x : X) : X.Arc (Fin X.g) :=
  X.lift x + X.param.inc l

def pathPoint (l : ℕ) (t : X.Arc σ) : X.Arc (σ ⊕ Fin X.g) :=
  t.rename Sum.inl + (X.param.inc l).rename Sum.inr

def packet (l J : ℕ) (x : X) (f : X → ℂ) : MvPowerSeries (Fin X.g) ℂ :=
  frameEval X b l J (packetPoint X l x) f

def pathPacket (l J : ℕ) (t : X.Arc σ) (f : X → ℂ) :
    MvPowerSeries (Fin X.g) (MvPowerSeries σ ℂ) :=
  MvPowerSeries.curry σ (Fin X.g) ℂ
    (frameEval X b l J (pathPoint X l t) f)

variable {ι κ : Type}

def staticEval (l J N : ℕ) (g : ι → X) (x : X) (f : κ → X → ℂ) :
    Matrix (ι × Taylor.idx X.wt N) κ ℂ :=
  Matrix.of fun i c =>
    MvPowerSeries.coeff i.2.val (packet X b l J (g i.1 + x) (f c))

def pathEval (l J N : ℕ) (g : ι → X) (x : X) (t : X.Arc σ) (f : κ → X → ℂ) :
    Matrix (ι × Taylor.idx X.wt N) κ (MvPowerSeries σ ℂ) :=
  Matrix.of fun i c =>
    MvPowerSeries.coeff i.2.val
      (pathPacket X b l J (X.lift (g i.1 + x) + t) (f c))

def atomEval (l m n N : ℕ) (g : ι → X) (x : X) :
    Matrix (ι × Taylor.idx X.wt N) (Atom X l m n) ℂ :=
  staticEval X b l (m + n) N g x (atom X l m n)

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Eval/PacketBasic.lean -/
/-!
# Packet API
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

open MvPowerSeries hiding X

variable (X : AV) (b : X.ι → ℂ) (l J : ℕ) {σ τ : Type*}

lemma frameEval_subst (t : X.Arc σ) (f : X → ℂ)
    {a : σ → MvPowerSeries τ ℂ} (ha : HasSubst a) :
    frameEval X b l J (t.subst a) f = subst a (frameEval X b l J t f) := by
  rw [t.subst_eq_map ha, frameEval_map, substAlgHom_apply]

lemma frameEval_rename (t : X.Arc σ) (f : X → ℂ)
    (a : σ → τ) [Filter.TendstoCofinite a] :
    frameEval X b l J (t.rename a) f = rename a (frameEval X b l J t f) :=
  frameEval_map X b l J t (rename a) f

private lemma subst_add (t u : X.Arc σ) (a : σ → MvPowerSeries τ ℂ) :
    (t + u).subst a = t.subst a + u.subst a :=
  t.add_map u _

variable [NNData] [Finite σ] [Finite τ]

@[simp] lemma packetPoint_base (x : X) : (packetPoint X l x).base = x := by
  simp [packetPoint]

@[simp] lemma pathPoint_base (t : X.Arc σ) : (pathPoint X l t).base = t.base := by
  simp [pathPoint]

lemma pathPoint_lift (x : X) :
    pathPoint X l (X.lift x : X.Arc σ) =
      (packetPoint X l x).rename Sum.inr := by
  simp [pathPoint, packetPoint, PV.Inf.rename]

lemma pathPacket_lift (x : X) (f : X → ℂ) :
    pathPacket X b l J (X.lift x : X.Arc σ) f =
      map C (packet X b l J x f) := by
  rw [pathPacket, packet, pathPoint_lift, frameEval_rename, curry_rename_inr]

lemma pathPacket_constantCoeff (t : X.Arc σ) (f : X → ℂ) :
    map constantCoeff (pathPacket X b l J t f) =
      packet X b l J t.base f := by
  rw [pathPacket, packet, ← subst_zero_inl]
  have hs : HasSubst (Sum.elim (fun _ : σ => 0)
      (MvPowerSeries.X : Fin X.g → MvPowerSeries (Fin X.g) ℂ)) :=
    hasSubst_of_constantCoeff_zero (by rintro (_|_) <;> simp)
  rw [← frameEval_subst _ _ _ _ _ _ hs, pathPoint, packetPoint, subst_add,
    PV.Inf.subst_rename _ _ hs, PV.Inf.subst_rename _ _ hs]
  change frameEval X b l J (t.subst 0 + (X.param.inc l).subst MvPowerSeries.X) f = _
  rw [t.subst_zero, PV.Inf.subst_X]

lemma pathPoint_subst (t : X.Arc σ)
    {a : σ → MvPowerSeries τ ℂ} (ha : ∀ i, constantCoeff (a i) = 0) :
    pathPoint X l (t.subst a) =
      (pathPoint X l t).subst (extendInl (Fin X.g) a) := by
  have hs := hasSubst_of_constantCoeff_zero (cc_extendInl (τ := Fin X.g) ha)
  rw [pathPoint, pathPoint, subst_add, PV.Inf.subst_rename _ _ hs,
    PV.Inf.subst_rename _ _ hs,
    t.rename_subst _ (hasSubst_of_constantCoeff_zero ha), PV.Inf.rename_eq_subst]
  rfl

lemma pathPacket_subst (t : X.Arc σ) (f : X → ℂ)
    {a : σ → MvPowerSeries τ ℂ} (ha : ∀ i, constantCoeff (a i) = 0) :
    pathPacket X b l J (t.subst a) f =
      map (substAlgHom (hasSubst_of_constantCoeff_zero ha)).toRingHom
        (pathPacket X b l J t f) := by
  have hs := hasSubst_of_constantCoeff_zero (cc_extendInl (τ := Fin X.g) ha)
  rw [pathPacket, pathPacket, pathPoint_subst _ _ _ ha,
    frameEval_subst _ _ _ _ _ _ hs, curry_subst_extendInl ha]

variable {ι κ : Type}

section

variable (N : ℕ) (g : ι → X) (x : X)
variable (t : X.Arc σ) (f : κ → X → ℂ) (i : ι × Taylor.idx X.wt N) (c : κ)

lemma staticEval_apply :
    staticEval X b l J N g x f i c =
      coeff i.2.val (packet X b l J (g i.1 + x) (f c)) := rfl

lemma pathEval_apply :
    pathEval X b l J N g x t f i c =
      coeff i.2.val (pathPacket X b l J (X.lift (g i.1 + x) + t) (f c)) := rfl

lemma pathEval_zero :
    pathEval X b l J N g x (0 : X.Arc σ) f i c =
      C (staticEval X b l J N g x f i c) := by
  rw [pathEval_apply, staticEval_apply, add_zero, pathPacket_lift, coeff_map]

lemma constantCoeff_pathEval (ht : t.base = 0) :
    constantCoeff (pathEval X b l J N g x t f i c) =
      staticEval X b l J N g x f i c := by
  rw [pathEval_apply, staticEval_apply, ← coeff_map, pathPacket_constantCoeff,
    PV.Inf.base_add, PV.lift_base, ht, add_zero]

lemma pathEval_subst
    {a : σ → MvPowerSeries τ ℂ} (ha : ∀ i, constantCoeff (a i) = 0) :
    pathEval X b l J N g x (t.subst a) f i c =
      subst a (pathEval X b l J N g x t f i c) := by
  have h : X.lift (g i.1 + x) + t.subst a = (X.lift (g i.1 + x) + t).subst a := by
    rw [subst_add, PV.Inf.subst_lift]
  rw [pathEval_apply, pathEval_apply, h, pathPacket_subst _ _ _ _ _ _ ha, coeff_map]
  exact substAlgHom_apply _ _

end

variable (m n : ℕ)

lemma atomEval_apply (N : ℕ) (g : ι → X) (x : X) (i a) :
    atomEval X b l m n N g x i a =
      coeff i.2.val (packet X b l (m+n) (g i.1 + x) (atom X l m n a)) := rfl

section

variable [X.Standard]
variable (A : Matrix (Atom X l m n) κ ℂ)

lemma packet_columns (x : X) (c : κ) :
    packet X b l (m+n) x (columns X A c) =
      ∑ a, A a c • packet X b l (m+n) x (atom X l m n a) :=
  frameEval_columns ..

lemma pathPacket_columns (t : X.Arc σ) (c : κ) :
    pathPacket X b l (m+n) t (columns X A c) =
      ∑ a, A a c • pathPacket X b l (m+n) t (atom X l m n a) := by
  simp only [pathPacket, frameEval_columns, map_sum, map_smul]

lemma staticEval_columns (N : ℕ) (g : ι → X) (x : X) :
    staticEval X b l (m+n) N g x (columns X A) =
      atomEval X b l m n N g x * A := by
  ext i c
  rw [staticEval_apply, packet_columns, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, atomEval_apply, smul_eq_mul, mul_comm]

lemma coeff_pathPacket_columns (t : X.Arc σ) (c : κ)
    (d : Fin X.g →₀ ℕ) (k : σ →₀ ℕ) :
    coeff k (coeff d (pathPacket X b l (m+n) t (columns X A c))) =
      ∑ a, A a c * coeff k (coeff d (pathPacket X b l (m+n) t (atom X l m n a))) := by
  simp only [pathPacket_columns, map_sum]
  rfl

end

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/RI/WordKit.lean -/
section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

open MvPowerSeries

variable (X : AV)

/-- Value of a normalized coordinate monomial on an arc. -/
def wordSeries (b : X.ι → ℂ) (t : X.Arc (Fin X.g)) {n : ℕ} (W : Fin n → X.ι) :
    MvPowerSeries (Fin X.g) ℂ :=
  (∏ i, t.coord (W i)) * (∑ i, C (b i) * t.coord i)⁻¹ ^ n

/-- Packet evaluation on words of length `n` through weight `N`. -/
def wordEval [NNData] (b : X.ι → ℂ) (t : X.Arc (Fin X.g)) (n N : ℕ) :
    Matrix (Taylor.idx X.wt N) (Fin n → X.ι) ℂ :=
  Matrix.of fun i W ↦ coeff i.val (wordSeries X b t W)

/-- Short right inverse for origin packet evaluation.

Here `T` controls the target fractional deficit; the fixed `m`
allows for an upstairs part of the degree when fast-growing
downstairs words are used in a split. The field `F` of definition
is fixed. The enlarged field `K` is for the pole coefficients.
Neither that field nor `T,m` can affect the exceptional primes or
the implicit constant. -/
class WordKit [NNData] : Prop where
  origin (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g]
      (F : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField F] (hF : X.Defined F) :
    ∃ S : Set Nat.Primes, S.Finite ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ (K : OAI.NumberTheory.ShaFiniteness.Amb) (b : X.ι → ℂ), F ≤ K → Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b →
      ∀ (m T : ℕ), 0 < T → ∀ᶠ n : ℕ in Filter.atTop,
        ∀ N, T * N ≤ (T-1) * X.e * (m+n) →
          HasRI (Short K S (c * T^4 * n)) (wordEval X b (X.param.arc 0) n N)

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/RI/WordLocalKit.lean -/
/-!
# Translated packet right inverses at good places

Variant of origin interpolation for use locally at good primes.
Works for all translated centers with denominator a unit in the projective
norm, giving a right inverse over the valuation ring. Here the key uniformity
is of the good primes in degree, center and denominator; there is also an
absolute degree loss (`X.jetSlack + 2`).
-/

section
namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

open OAI.NumberTheory.RankCircuits  Filter

class WordLocalKit [NNData] : Prop where
  translated (X : AV) [X.Standard] [X.Algebraic] :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (e : ℂ ≃+* Cp p) (b : X.ι → ℂ) (z : X),
      (∀ i, (World.fin e).v (b i) ≤ 1) →
      X.size (.fin e) z ≤ (World.fin e).v (b ⬝ᵥ X.coord z) →
      ∀ n N : ℕ,
        let W := wordEval X b (X.lift z + X.param.arc 0) n N
        (∀ i j, (World.fin e).v (W i j) ≤ 1) ∧
          (N + (X.jetSlack + 2) * X.e ≤ n * X.e →
            HasRI (fun x ↦ (World.fin e).v x ≤ 1) W)

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/RI/Kit.lean -/
section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

open OAI.NumberTheory.RankCircuits  Filter

/-- Build the columns of a right inverse to packet evaluation at the
origin. Keep the coefficients integral outside a fixed finite set `S`
and, everywhere, of log modulus at most

  c * (T^4 + l + 1) * n.

Ensure that evaluating at the target centers gives invertible matrices
modulo every required prime.

Here the base field `F` is fixed, and so are `S` and `c`. The grid,
pole, centers `Z` and primes `P` are dynamic. We ask that residue
cardinalities at these primes exceed the number of centers (expressed
using representatives), and that pole avoidance holds there. -/
class RIKit [NNData] : Prop where
  exists_ri (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g]
      (F : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField F] (hF : X.Defined F) :
    ∃ S : Set Nat.Primes, S.Finite ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ (K : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField K] (b : X.ι → ℂ), F ≤ K → Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b →
      ∀ (l : ℕ) (I : Type) [DecidableEq I] [Fintype I] (g : I → X), Function.Injective g →
        (∀ i, (2 ^ l : ℕ) • g i = 0) → (∀ i, X.Rat K (g i)) →
      ∀ (Z : Set X) (P : Set Nat.Primes),
        Z.Finite → (∀ z ∈ Z, X.Rat K z) → P.Finite → (∀ p ∈ P, p ∉ S) →
        (∀ p ∈ P, ∀ e : ℂ ≃+* Cp p,
          ∃ s : Finset ℂ, Z.ncard < s.card ∧
            (∀ x ∈ s, x ∈ K ∧ ‖e x‖ ≤ 1) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖e (x - y)‖ = 1) →
        (∀ p ∈ P, ∀ e : ℂ ≃+* Cp p, ∀ z ∈ Z,
          X.size (.fin e) ((2 ^ l : ℕ) • z) ≤
            (World.fin e).v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • z))) →
      ∃ m : ℕ, ∀ T : ℕ, 0 < T → ∀ᶠ n : ℕ in atTop,
        ∀ N, T * N ≤ (T-1) * X.e * (m+n) →
          ∃ R : Matrix (Atom X l m n) (I × Taylor.idx X.wt N) ℂ,
            (∀ x y, Short K S (c * (T^4 + l + 1 : ℝ) * n) (R x y)) ∧
            atomEval X b l m n N g 0 * R = 1 ∧
            ∀ z ∈ Z, ∀ p ∈ P, ∀ e : ℂ ≃+* Cp p,
              ‖e (atomEval X b l m n N g z * R).det‖ = 1

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/GridRI/Separator.lean -/
/-!
# A polynomial grid separator

Fix level `l` and consider pairs in the same `2^l` fiber. We want
a ratio that is exactly one on the diagonal and zero on unequal
pairs. Crucially, its denominators should only involve the two
copies of the frame; this way we don't introduce new poles or need
to invert any other series.

Here we construct the numerator using cone laws, and expand it
in word pairs. Each factor tests for one 2-torsion difference at
some intermediate level `k < l`:

* Do `k` duplications on `x` and `y`.
* Apply the biquadratic law. Pair the minus side (corresponding
  to `2^k` times the difference) with a linear form `L` evaluating
  to 1 at zero and killing the given nonzero 2-torsion point.
  This gives a single vector supported on the plus side.
* Do the remaining `l - (k+1)` duplications and pair with the
  pole form. Square the result. This achieves bidegree `(4^l,4^l)`.

The identities (proved separately) pertain to actual points and
arcs: on the diagonal the middle step acts by one duplication,
whereas it gives zero if it detects the targeted difference.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.GridRI

open Cone

variable (X : AV)
variable {R : Type*} [CommRing R] [Algebra ℂ R]

section

def contract (L : X.ι → ℂ) (x y : X.ι → R) (i : X.ι) : R :=
  dot X L (pair X x y i)

def factor {l : ℕ} (b L : X.ι → ℂ) (k : Fin l) (x y : X.ι → R) : R :=
  dot X b (iter X (l - (k.val+1))
    (contract X L (iter X k.val x) (iter X k.val y))) ^ 2

/-- Separator numerator; `T` indexes the tests used at each level. -/
def separator {T : Type*} [Fintype T] (l : ℕ)
    (b : X.ι → ℂ) (L : T → X.ι → ℂ) (x y : X.ι → R) : R :=
  ∏ p : Fin l × T, factor X b (L p.2) p.1 x y

abbrev Upstairs (l m : ℕ) := Fin (4 ^ l * m) → X.ι

/-- Coefficients `c` give the expansion over `R`. -/
def Expansion (R : Type*) [CommRing R] [Algebra ℂ R]
    {T : Type*} [Fintype T] (l m : ℕ)
    (b : X.ι → ℂ) (L : T → X.ι → ℂ)
    (c : Upstairs X l m → Upstairs X l m → ℂ) : Prop :=
  ∀ x y : X.ι → R, separator X l b L x y =
    ∑ a, (∏ i, x (a i)) * ∑ t, algebraMap ℂ R (c a t) * ∏ i, y (t i)

end

variable {T : Type*} [Fintype T] {l : ℕ}

private lemma map_separator (b : X.ι → ℂ) (L : T → X.ι → ℂ)
    {S : Type*} [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S)
    {x y : X.ι → R} {u v : X.ι → S}
    (hx : ∀ i, f (x i) = u i) (hy : ∀ i, f (y i) = v i) :
    f (separator X l b L x y) = separator X l b L u v := by
  unfold separator
  rw [map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold factor
  rw [map_pow]
  refine congrArg (· ^ 2) (map_dot X b f (map_iter X f (fun i => ?_) _))
  exact map_dot X _ f (map_pair X f (map_iter X f hx _) (map_iter X f hy _) i)

section mem

open MvPolynomial hiding X

variable {O : Subring ℂ} {M N : Submodule O R}

private lemma prod_mem_pow {α : Type*} [Fintype α] {f : α → R}
    (h : ∀ i, f i ∈ M) : ∏ i, f i ∈ M ^ Fintype.card α := by
  rw [Submodule.pow_eq_span_pow_set]
  exact Submodule.subset_span (Set.mem_pow_iff_prod.mpr
    ⟨_, fun _ => h _, (Fintype.equivFin α).symm.prod_comp f⟩)

private lemma aeval_pow {α : Type*} [Fintype α] {p : MvPolynomial α ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (hc : ∀ e, p.coeff e ∈ O)
    {v : α → R} (hv : ∀ i, v i ∈ M) :
    aeval v p ∈ M ^ d := by
  obtain ⟨c, hc', rfl⟩ := exists_words (· ∈ O) O.zero_mem hp hc
  rw [map_sum]
  refine Submodule.sum_mem _ fun w _ => ?_
  simp only [map_smul, map_prod, aeval_X]
  exact Submodule.smul_mem _ (⟨_, hc' w⟩ : O) (by
    simpa only [Fintype.card_fin] using prod_mem_pow (fun i => hv (w i)))

private lemma dot_mem {b : X.ι → ℂ} {v : X.ι → R}
    (hb : ∀ i, b i ∈ O) (hv : ∀ i, v i ∈ M) :
    dot X b v ∈ M := by
  refine M.sum_mem fun i _ => ?_
  rw [← Algebra.smul_def]
  exact M.smul_mem (⟨_, hb i⟩ : O) (hv i)

variable [X.Standard]
variable (hd : ∀ i d, (X.dup i).coeff d ∈ O)
include hd

private lemma iter_mem {x : X.ι → R} (hx : ∀ i, x i ∈ M) (k : ℕ) :
    ∀ i, iter X k x i ∈ M ^ (4 ^ k : ℕ) := by
  induction k with
  | zero => simpa only [iter_zero, pow_zero, pow_one] using hx
  | succ k ih =>
    intro i
    rw [iter_succ, pow_succ, pow_mul]
    exact aeval_pow (AVX.mulPoly_homogeneous X 2 i) (hd i) ih

variable (ha : ∀ i j d, (X.addPoly i j).coeff d ∈ O)
variable {b : X.ι → ℂ} (hb : ∀ i, b i ∈ O)
include ha hb

private lemma factor_mem {L : X.ι → ℂ} (hL : ∀ i, L i ∈ O)
    (k : Fin l) {x y : X.ι → R} (hx : ∀ i, x i ∈ M) (hy : ∀ i, y i ∈ N) :
    factor X b L k x y ∈ (M * N) ^ (4 ^ l : ℕ) := by
  let r := l - (k.val + 1)
  have e : (4 ^ l : ℕ) = 4 ^ k.val * 2 * 4 ^ r * 2 := by
    calc
      _ = 4 ^ (k.val + 1 + r) := congrArg (4 ^ ·) (by dsimp [r]; omega)
      _ = _ := by rw [pow_add, pow_succ]; ring
  rw [e, pow_mul, pow_mul, pow_mul, mul_pow]
  refine Submodule.pow_mem_pow _ (dot_mem X hb (iter_mem X hd (fun i => ?_) _)) _
  refine dot_mem X hL (fun j => ?_)
  exact aeval_pow (AVX.addPoly_homogeneous X i j) (ha i j) (fun _ =>
    Submodule.mul_mem_mul (iter_mem X hd hx _ _) (iter_mem X hd hy _ _))

private lemma separator_mem {L : T → X.ι → ℂ} (hL : ∀ t i, L t i ∈ O)
    {x y : X.ι → R} (hx : ∀ i, x i ∈ M) (hy : ∀ i, y i ∈ N) :
    separator X l b L x y ∈ (M * N) ^ (4 ^ l * Fintype.card (Fin l × T)) := by
  rw [pow_mul]
  exact prod_mem_pow (fun p => factor_mem X hd ha hb (hL p.2) p.1 hx hy)

end mem

private lemma extract {O : Subring ℂ} {ι : Type*} [Fintype ι]
    (x y : ι → R) (d : ℕ) (z : R)
    (h : z ∈ (Submodule.span O (Set.range x) * Submodule.span O (Set.range y)) ^ d) :
    ∃ c : (Fin d → ι) → (Fin d → ι) → ℂ,
      (∀ a t, c a t ∈ O) ∧ z =
        ∑ a, (∏ i, x (a i)) * ∑ t, algebraMap ℂ R (c a t) * ∏ i, y (t i) := by
  rw [Submodule.span_mul_span, Submodule.span_pow] at h
  let f (p : (Fin d → ι) × (Fin d → ι)) :=
    (∏ i, x (p.1 i)) * ∏ i, y (p.2 i)
  have hh : z ∈ Submodule.span O (Set.range f) := by
    refine Submodule.span_mono ?_ h
    intro w hw
    obtain ⟨g, hg, rfl⟩ := Set.mem_pow_iff_prod.mp hw
    have e (i) : ∃ a t, x a * y t = g i := by
      obtain ⟨_, ⟨a, rfl⟩, _, ⟨t, rfl⟩, he⟩ := hg i
      exact ⟨a, t, he⟩
    choose a t he using e
    exact ⟨(a, t), by simp only [f, ← Finset.prod_mul_distrib, he]⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hh
  refine ⟨fun a t => (c (a,t) : ℂ), fun _ _ => (c _).property, ?_⟩
  rw [← hc, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (c (a,t) : ℂ) • ((∏ i, x (a i)) * ∏ i, y (t i)) = _
  rw [Algebra.smul_def, mul_left_comm]

/-- Expand the separator numerator over the subring containing
the coefficients used in its construction. -/
theorem expansion [X.Standard]
    (R : Type*) [CommRing R] [Algebra ℂ R]
    (O : Subring ℂ) (l m : ℕ) (hm : m = Fintype.card (Fin l × T))
    (b : X.ι → ℂ) (L : T → X.ι → ℂ)
    (hd : ∀ i d, (X.dup i).coeff d ∈ O)
    (ha : ∀ i j d, (X.addPoly i j).coeff d ∈ O)
    (hb : ∀ i, b i ∈ O) (hL : ∀ t i, L t i ∈ O) :
    ∃ c, Expansion X R l m b L c ∧ ∀ a t, c a t ∈ O := by
  subst m
  let A := ((X.ι → R) × (X.ι → R)) → R
  let x : X.ι → A := fun i p => p.1 i
  let y : X.ι → A := fun i p => p.2 i
  obtain ⟨c, hc, e⟩ := extract x y _ (separator X l b L x y)
    (separator_mem X hd ha hb hL
      (fun i => Submodule.subset_span (Set.mem_range_self i))
      (fun i => Submodule.subset_span (Set.mem_range_self i)))
  refine ⟨c, fun u v => ?_, hc⟩
  let f : A →ₐ[ℂ] R := Pi.evalAlgHom ℂ _ (u,v)
  have hx (i) : f (x i) = u i := rfl
  have hy (i) : f (y i) = v i := rfl
  rw [← map_separator X b L f hx hy, e]
  simp only [map_sum, map_mul, map_prod, hx, hy, AlgHom.commutes]

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.GridRI
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/GridRI/Kit.lean -/
section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

open OAI.NumberTheory.RankCircuits Filter

/-- A short RI at source center zero, plus local integral RI's at any
centers avoiding the pole, for packet evaluations of atoms on any
injective rational grid killed by `2^l`. Here positive `T` is the
inverse fractional deficit, and `m` a separator cutoff fixed as
the downstairs degree `n` tends to infinity. -/
class GridRIKit [NNData] : Prop where
  exists_ri (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g]
      (F : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField F] (hF : X.Defined F) :
    ∃ S : Set Nat.Primes, S.Finite ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ (K : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField K] (b : X.ι → ℂ), F ≤ K → Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b →
      ∀ (l : ℕ) (I : Type) [DecidableEq I] (g : I → X), Function.Injective g →
        (∀ i, (2 ^ l : ℕ) • g i = 0) → (∀ i, X.Rat K (g i)) →
      ∃ m : ℕ, ∀ T : ℕ, 0 < T → ∀ᶠ n : ℕ in atTop,
        ∀ N, T * N ≤ (T-1) * X.e * (m+n) →
          HasRI (Short K S (c * (T^4 + l + 1 : ℝ) * n)) (atomEval X b l m n N g 0) ∧
          ∀ p ∉ S, ∀ (e : ℂ ≃+* Cp p) (x : X),
            X.size (.fin e) ((2 ^ l : ℕ) • x) ≤
              (World.fin e).v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x)) →
            HasRI (fun z => (World.fin e).v z ≤ 1) (atomEval X b l m n N g x)

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
end
