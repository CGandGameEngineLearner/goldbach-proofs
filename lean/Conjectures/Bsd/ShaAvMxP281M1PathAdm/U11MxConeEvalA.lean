import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U02Base
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U08MxRiCoreB
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U09MxPathB
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX
open Conjectures.Bsd.ShaAvArenaV2

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Cone.lean -/
/-!
# Cone laws

Bookkeeping for duplication, the biquadratic law and linear forms
on raw coordinate vectors. Used for the grid separator and for
local records of the transfers.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Cone

open MvPolynomial hiding X

variable (X : AV)
variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

def dot (b : X.ι → ℂ) (u : X.ι → R) : R :=
  ∑ i, algebraMap ℂ R (b i) * u i

def step (u : X.ι → R) : X.ι → R :=
  fun i => aeval u (X.dup i)

def iter (l : ℕ) : (X.ι → R) → (X.ι → R) :=
  (step X)^[l]

def pair (u v : X.ι → R) (i j : X.ι) : R :=
  aeval (fun k => u (ofLex k).1 * v (ofLex k).2) (X.addPoly i j)

variable (b : X.ι → ℂ) (u v : X.ι → R)

lemma iter_zero : iter X 0 u = u := rfl

lemma iter_add (l k : ℕ) : iter X (l + k) u = iter X l (iter X k u) :=
  Function.iterate_add_apply ..

lemma iter_succ (l : ℕ) : iter X (l + 1) u = step X (iter X l u) :=
  Function.iterate_succ_apply' ..

section

variable (f : R →ₐ[ℂ] S)
variable {u v} {x y : X.ι → S}

lemma map_dot (h : ∀ i, f (u i) = x i) : f (dot X b u) = dot X b x := by
  simp only [dot, map_sum, map_mul, AlgHom.commutes, h]

lemma map_iter (h : ∀ i, f (u i) = x i) (l : ℕ) :
    ∀ i, f (iter X l u i) = iter X l x i := by
  induction l with
  | zero => exact h
  | succ l ih =>
    intro i
    rw [iter_succ, iter_succ]
    simp only [step, comp_aeval_apply, ih]

lemma map_pair (hu : ∀ i, f (u i) = x i) (hv : ∀ i, f (v i) = y i) (i j : X.ι) :
    f (pair X u v i j) = pair X x y i j := by
  simp only [pair, comp_aeval_apply, map_mul, hu, hv]

end

lemma dot_zero : dot X (R := R) b 0 = 0 := by simp [dot]

lemma dot_cplx (u : X.ι → ℂ) : dot X b u = b ⬝ᵥ u := rfl

lemma dot_smul (r : R) : dot X b (r • u) = r * dot X b u := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm ..

private lemma scale {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) (r : R) (u : ι → R) :
    aeval (r • u) p = r ^ n * aeval u p := by
  have e := (hp.map (algebraMap ℂ R)).eval_smul r u
  rw [eval_map, eval_map] at e
  exact e

variable [X.Standard]

lemma step_smul (r : R) : step X (r • u) = r ^ 4 • step X u :=
  funext fun i => scale (AVX.mulPoly_homogeneous X 2 i) r u

lemma pair_smul (r s : R) (i j : X.ι) :
    pair X (r • u) (s • v) i j = (r * s)^2 * pair X u v i j := by
  rw [pair, pair, ← scale (AVX.addPoly_homogeneous X i j)]
  congr 2
  funext k
  exact mul_mul_mul_comm r _ s _

lemma iter_smul (r : R) (l : ℕ) : iter X l (r • u) = r ^ (4 ^ l : ℕ) • iter X l u := by
  induction l with
  | zero => rw [iter_zero, iter_zero, pow_zero, pow_one]
  | succ l ih =>
    rw [iter_succ, ih, step_smul, iter_succ, pow_succ _ l, pow_mul]

lemma iter_all_zero (l : ℕ) : iter X (R := R) l 0 = 0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [iter_succ, ih]
    simpa using step_smul X 0 (0 : R)

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Cone
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/ConeInf.lean -/
/-!
# Cone laws on infinitesimal points
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Cone

variable (X : AV) {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]

lemma dot_lift (b : X.ι → ℂ) (x : X) :
    dot X b (X.lift x : X.Inf R).coord = algebraMap ℂ R (b ⬝ᵥ X.coord x) := by
  simp [dot, dotProduct]

variable [X.Standard] (p q : X.Inf R)

lemma step_coord : step X p.coord = p.normer 2 • ((2 : ℕ) • p).coord :=
  funext (p.dup_eval)

lemma pair_coord (i j : X.ι) : pair X p.coord q.coord i j =
    p.para q * (p + q).coord i * (p - q).coord j :=
  p.addPoly_eval q i j

private lemma normer_one : p.normer 1 = 1 := by
  apply (p.unit_normer 1).mul_left_cancel
  simpa using (p.normer_mul 1 1).symm

lemma iter_coord (l : ℕ) :
    iter X l p.coord = p.normer (2 ^ l) • ((2 ^ l : ℕ) • p).coord := by
  induction l with
  | zero => rw [iter_zero, pow_zero, pow_zero, one_smul, normer_one, one_smul]
  | succ l ih =>
    rw [iter_succ, ih, step_smul, step_coord, smul_smul,
      pow_succ' _ l, p.normer_mul, pow_succ' _ l, mul_smul _ _ p, mul_comm]
    rw [show (2 ^ l : ℤ) • p = (2 ^ l : ℕ) • p from by
      simpa using natCast_zsmul p (2 ^ l)]
    rfl

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Cone
end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Eval/Defs.lean -/
section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

open Classical

variable (X : AV)

/-- Word pairs for indexing atoms. -/
abbrev Atom (l m n : ℕ) :=
  (Fin (4 ^ l * m) → X.ι) × (Fin n → X.ι)

lemma card_atom (l m n : ℕ) :
    Fintype.card (Atom X l m n) = Fintype.card X.ι ^ (4 ^ l * m + n) := by
  simp [Atom, pow_add]

/-- Product form for a word pair. -/
def atom (l m n : ℕ) (a : Atom X l m n) (x : X) : ℂ :=
  (∏ i, X.coord x (a.1 i)) *
    ∏ i, (X.normer (2 ^ l) x * X.coord ((2 ^ l : ℕ) • x) (a.2 i))

/-- Linear combinations (the columns of a matrix of coefficients). -/
def columns {l m n : ℕ} {κ : Type}
    (A : Matrix (Atom X l m n) κ ℂ) (c : κ) : X → ℂ :=
  ∑ a, A a c • atom X l m n a

variable (b : X.ι → ℂ)

/-- Pullback of the linear form `b`. -/
def frame (l : ℕ) (x : X) : ℂ :=
  X.normer (2 ^ l) x * (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x))

variable {σ : Type*}

/-- Evaluation normalized by the pole frame. -/
def frameEval (l J : ℕ) (t : X.Arc σ) (f : X → ℂ) : MvPowerSeries σ ℂ :=
  t.form (4 ^ l * J) f * (t.form (4 ^ l) (frame X b l))⁻¹ ^ J

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Eval/Basic.lean -/
/-!
# Laws for frame evaluation
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

open Classical

section

variable {X : PV} {α : Type*} {d : ℕ} {F : α → X → ℂ}

lemma prod_forms_mem (s : Finset α) (h : ∀ i ∈ s, F i ∈ X.forms d) :
    ∏ i ∈ s, F i ∈ X.forms (d * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using PVX.one_mem X
  | @insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_add, mul_one, add_comm]
    exact X.mul_mem h.1 (ih h.2)

lemma prod_form {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    (p : X.Inf R) (s : Finset α) (h : ∀ i ∈ s, F i ∈ X.forms d) :
    p.form (d * s.card) (∏ i ∈ s, F i) = ∏ i ∈ s, p.form d (F i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      mul_add, mul_one, add_comm, p.form_mul h.1 (prod_forms_mem s h.2), ih h.2]

end

variable (X : AV)

/-- A coordinate pulled back from downstairs. -/
def down (l : ℕ) (i : X.ι) (x : X) : ℂ :=
  X.normer (2 ^ l) x * X.coord ((2 ^ l : ℕ) • x) i

lemma frame_eq (b : X.ι → ℂ) (l : ℕ) :
    frame X b l = ∑ i, b i • down X l i := by
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, down, smul_eq_mul, frame, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma atom_eq {l m n : ℕ} (a : Atom X l m n) :
    atom X l m n a =
      (∏ i, X.var (a.1 i)) * (∏ i, down X l (a.2 i)) := by
  ext x
  simp only [atom, Pi.mul_apply, Finset.prod_apply, down]

lemma natAbs_sq (l : ℕ) : ((2 : ℤ) ^ l).natAbs ^ 2 = 4 ^ l := by
  rw [Int.natAbs_pow, pow_right_comm]
  rfl

lemma zpow_smul {A : Type*} [AddGroup A] (l : ℕ) (x : A) :
    (2 ^ l : ℤ) • x = (2 ^ l : ℕ) • x := by
  rw [← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat]

section mem

variable [X.Standard]

lemma down_mem (l : ℕ) (i : X.ι) : down X l i ∈ X.forms (4 ^ l) := by
  unfold down
  simpa only [natAbs_sq, zpow_smul] using (show _ ∈ X.toPV.forms _ from ⟨X.mulPoly (2 ^ l) i, AVX.mulPoly_homogeneous X (2 ^ l) i, funext fun x => (congrFun (MvPolynomial.aeval_eq_eval _) _).trans (AVX.mulPoly_eval X (2 ^ l) x i)⟩)

lemma frame_mem (b : X.ι → ℂ) (l : ℕ) :
    frame X b l ∈ X.forms (4 ^ l) := by
  rw [frame_eq]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (down_mem X l i))

lemma atom_mem {l m n : ℕ} (a : Atom X l m n) :
    atom X l m n a ∈ X.forms (4 ^ l * (m + n)) := by
  rw [atom_eq, mul_add]
  apply X.mul_mem
  · simpa using prod_forms_mem Finset.univ (fun i _ => X.var_mem (a.1 i))
  · simpa using prod_forms_mem Finset.univ (fun i _ => down_mem X l (a.2 i))

lemma columns_mem {κ : Type} {l m n : ℕ} (A : Matrix (Atom X l m n) κ ℂ) (c : κ) :
    columns X A c ∈ X.forms (4 ^ l * (m + n)) :=
  Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (atom_mem X a))

end mem

variable (b : X.ι → ℂ) (l J : ℕ) {σ : Type*} (t : X.Arc σ)

lemma frameEval_zero : frameEval X b l J t 0 = 0 := by
  rw [frameEval, t.form_zero, zero_mul]

variable {f g : X → ℂ}

lemma frameEval_add
    (hf : f ∈ X.forms (4 ^ l * J)) (hg : g ∈ X.forms (4 ^ l * J)) :
    frameEval X b l J t (f + g) =
      frameEval X b l J t f + frameEval X b l J t g := by
  simp only [frameEval, t.form_add hf hg, add_mul]

lemma frameEval_sum {α : Type*} (s : Finset α) {F : α → X → ℂ}
    (h : ∀ a ∈ s, F a ∈ X.forms (4 ^ l * J)) :
    frameEval X b l J t (∑ a ∈ s, F a) =
      ∑ a ∈ s, frameEval X b l J t (F a) := by
  simp only [frameEval, t.form_sum s h, Finset.sum_mul]

lemma frameEval_smul (c : ℂ) (hf : f ∈ X.forms (4 ^ l * J)) :
    frameEval X b l J t (c • f) = c • frameEval X b l J t f := by
  simp only [frameEval, t.form_smul c hf, smul_mul_assoc]

lemma frameEval_mul {J J' : ℕ}
    (hf : f ∈ X.forms (4 ^ l * J)) (hg : g ∈ X.forms (4 ^ l * J')) :
    frameEval X b l (J + J') t (f * g) =
      frameEval X b l J t f * frameEval X b l J' t g := by
  simp only [frameEval, mul_add, t.form_mul hf hg, pow_add]
  exact mul_mul_mul_comm _ _ _ _

lemma frameEval_columns [X.Standard] {κ : Type} {m n : ℕ}
    (A : Matrix (Atom X l m n) κ ℂ) (c : κ) :
    frameEval X b l (m+n) t (columns X A c) =
      ∑ a, A a c • frameEval X b l (m+n) t (atom X l m n a) := by
  unfold columns
  rw [frameEval_sum]
  · exact Finset.sum_congr rfl fun a _ => frameEval_smul X _ _ _ _ _ (atom_mem X a)
  · exact fun a _ => Submodule.smul_mem _ _ (atom_mem X a)

lemma form_frame_unit [X.Standard]
    (h : b ⬝ᵥ X.coord ((2 ^ l : ℕ) • t.base) ≠ 0) :
    IsUnit (t.form (4 ^ l) (frame X b l)) := by
  rw [t.unit_form]
  exact mul_ne_zero (AVX.normer_ne_zero X _ _) h

lemma series_inverse (F : MvPowerSeries σ ℂ) :
    Ring.inverse F = F⁻¹ := by
  by_cases h : F.constantCoeff = 0
  · rw [MvPowerSeries.inv_eq_zero.mpr h]
    exact Ring.inverse_non_unit _ (by rw [Aug.isUnit_iff, Aug.res_series]; exact not_not_intro h)
  · rw [MvPowerSeries.eq_inv_iff_mul_eq_one h]
    exact Ring.inverse_mul_cancel F (Aug.unit h)

lemma frameEval_map {τ : Type*} (φ : MvPowerSeries σ ℂ →ₐ[ℂ] MvPowerSeries τ ℂ)
    (f : X → ℂ) :
    frameEval X b l J (t.map φ) f = φ (frameEval X b l J t f) := by
  simp only [frameEval, t.map_form, map_mul, map_pow, ← series_inverse, Aug.map_inverse]

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Eval/Formula.lean -/
/-!
# Formula for evaluation of atoms

An upstairs word and a downstairs word, each divided by the appropriate
frame power, can be evaluated independently and multiplied. This works
on infinitesimal arcs as well. With the prover's inverse convention (zero
for a nonunit) the identity even holds in case of a pole.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

open MvPowerSeries hiding X

lemma series_cancel {σ : Type*} {F : MvPowerSeries σ ℂ} (h : IsUnit F) :
    F * F⁻¹ = 1 := by
  rw [← series_inverse, Ring.mul_inverse_cancel F h]

lemma series_inv_cancel {σ : Type*} {F : MvPowerSeries σ ℂ} (h : IsUnit F)
    (G : MvPowerSeries σ ℂ) :
    F * (F * G)⁻¹ = G⁻¹ := by
  rw [MvPowerSeries.mul_inv_rev, mul_comm _ F⁻¹, ← mul_assoc, series_cancel h, one_mul]

variable (X : AV) [X.Standard]
variable (b : X.ι → ℂ) (l m n : ℕ) {σ : Type*} (t : X.Arc σ)

lemma form_down (i : X.ι) :
    t.form (4 ^ l) (down X l i) =
      t.normer (2 ^ l) * ((2 ^ l : ℕ) • t).coord i := by
  unfold down
  simpa only [natAbs_sq, zpow_smul] using t.form_normer (2 ^ l) i

lemma form_frame :
    t.form (4 ^ l) (frame X b l) =
      t.normer (2 ^ l) * ∑ i, C (b i) * ((2 ^ l : ℕ) • t).coord i := by
  rw [frame_eq, t.form_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [t.form_smul _ (down_mem X l i), form_down, Algebra.smul_def,
      MvPowerSeries.algebraMap_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    exact mul_left_comm ..
  · exact fun i _ => Submodule.smul_mem _ _ (down_mem X l i)

lemma form_atom (a : Atom X l m n) :
    t.form (4 ^ l * (m + n)) (atom X l m n a) =
      (∏ i, t.coord (a.1 i)) *
      ((∏ i, ((2 ^ l : ℕ) • t).coord (a.2 i)) * t.normer (2 ^ l) ^ n) := by
  have h := t.form_mul (prod_forms_mem Finset.univ fun i _ => X.var_mem (a.1 i))
    (prod_forms_mem Finset.univ fun i _ => down_mem X l (a.2 i))
  rw [prod_form t Finset.univ (fun i _ => X.var_mem (a.1 i)),
    prod_form t Finset.univ (fun i _ => down_mem X l (a.2 i))] at h
  rw [atom_eq, mul_add, mul_comm _ (_ ^ n)]
  simpa [form_down, Finset.prod_mul_distrib] using h

private lemma split_mul {R : Type*} [CommSemiring R]
    (u v r f : R) (m n : ℕ) :
    (u * (v * r^n)) * f ^ (m + n) =
      (u * f^m) * (v * (r * f)^n) := by ring

lemma frameEval_atom (a : Atom X l m n) :
    frameEval X b l (m + n) t (atom X l m n a) =
      ((∏ i, t.coord (a.1 i)) * (t.form (4 ^ l) (frame X b l))⁻¹ ^ m) *
      ((∏ i, ((2 ^ l : ℕ) • t).coord (a.2 i)) *
        (∑ i, C (b i) * ((2 ^ l : ℕ) • t).coord i)⁻¹ ^ n) := by
  rw [frameEval, form_atom, split_mul, form_frame, series_inv_cancel (t.unit_normer _)]

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Eval/Affine.lean -/
/-!
# Affine evaluation of atoms

We rewrite the evaluation in well-conditioned affine coordinates chosen
upstairs and downstairs. A scalar transition appears due to pulling back
the downstairs frame. For bounds we need its reciprocal, which we can
compute by iteration carrying along well-conditioned frames.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

open MvPowerSeries hiding X

variable {σ : Type*}

lemma series_inv_mul (F G : MvPowerSeries σ ℂ) : (F * G)⁻¹ = F⁻¹ * G⁻¹ := by
  rw [MvPowerSeries.mul_inv_rev, mul_comm]

lemma series_inv_pow (F : MvPowerSeries σ ℂ) (n : ℕ) :
    (F ^ n)⁻¹ = F⁻¹ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, series_inv_mul, ih]

variable {X : AV}

/-- Transition for the pullback of a downstairs coordinate frame (`j`)
in terms of the upstairs coordinate frame (`i`). -/
def transition (t : X.Arc σ) (i j : X.ι) (l : ℕ) : MvPowerSeries σ ℂ :=
  (t.coord i)⁻¹ ^ (4 ^ l) *
    (t.normer (2 ^ l) * ((2 ^ l : ℕ) • t).coord j)

/-- Pole hyperplane in affine coordinates. -/
def affinePole (b : X.ι → ℂ) (t : X.Arc σ) (i : X.ι) : MvPowerSeries σ ℂ :=
  ∑ j, C (b j) * t.aff i j

variable (b : X.ι → ℂ) (t : X.Arc σ) {i j : X.ι}

lemma affinePole_eq (hi : X.coord t.base i ≠ 0) :
    affinePole b t i * t.coord i = ∑ j, C (b j) * t.coord j := by
  rw [affinePole, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, t.aff_mul_coord hi]

private lemma affine_word (i) {d m e : ℕ} (hd : d = e*m)
    (f p : MvPowerSeries σ ℂ) (he : p * t.coord i ^ e = f)
    (a : Fin d → X.ι) :
    (∏ r, t.coord (a r)) * f⁻¹ ^ m =
      (∏ r, t.aff i (a r)) * p⁻¹ ^ m := by
  subst d
  simp only [PV.Inf.aff, series_inverse, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← he, series_inv_mul, series_inv_pow, pow_mul, mul_pow]
  ring

lemma transition_mul (hi : X.coord t.base i ≠ 0) (j) (l) :
    transition t i j l * t.coord i ^ (4 ^ l) =
      t.normer (2 ^ l) * ((2 ^ l : ℕ) • t).coord j := by
  rw [mul_comm, transition, ← mul_assoc, ← mul_pow, series_cancel (t.unit_coord hi),
    one_pow, one_mul]

variable [X.Standard]

lemma frameEval_affine (l m n : ℕ)
    (hi : X.coord t.base i ≠ 0) (hj : X.coord ((2 ^ l : ℕ) • t).base j ≠ 0)
    (a : Atom X l m n) :
    frameEval X b l (m+n) t (atom X l m n a) =
      ((∏ r, t.aff i (a.1 r)) *
        ((affinePole b ((2 ^ l : ℕ) • t) j)⁻¹ * (transition t i j l)⁻¹) ^ m) *
      ((∏ r, ((2 ^ l : ℕ) • t).aff j (a.2 r)) *
        (affinePole b ((2 ^ l : ℕ) • t) j)⁻¹ ^ n) := by
  rw [frameEval_atom, ← series_inv_mul]
  refine congrArg₂ (· * ·) (affine_word _ _ rfl _ _ ?_ _)
    (affine_word _ _ (one_mul n).symm _ _ ?_ _)
  · rw [mul_assoc, transition_mul t hi, mul_left_comm, affinePole_eq _ _ hj, form_frame]
  · rw [pow_one, affinePole_eq _ _ hj]

lemma transition_zero (hi : X.coord t.base i ≠ 0) :
    transition t i i 0 = 1 := by
  have h : t.normer 1 = 1 := by
    apply (t.unit_normer 1).mul_left_cancel
    simpa using (t.normer_mul 1 1).symm
  rw [transition, pow_zero, pow_one, pow_zero, h, pow_zero, one_smul, one_mul,
    mul_comm, series_cancel (t.unit_coord hi)]

lemma transition_one (i j) :
    transition t i j 1 = MvPolynomial.aeval (t.aff i) (X.dup j) := by
  simp only [transition, pow_one]
  have hd : (X.mulPoly 2 j).IsHomogeneous 4 := by simpa using AVX.mulPoly_homogeneous X 2 j
  rw [show X.dup j = X.mulPoly 2 j from rfl, t.aeval_aff hd, series_inverse, t.dup_eval]

lemma transition_succ (l : ℕ)
    (hi : X.coord t.base i ≠ 0) (hj : X.coord ((2 ^ l : ℕ) • t).base j ≠ 0)
    (k : X.ι) :
    transition t i k (l+1) =
      transition t i j l ^ 4 * transition ((2 ^ l : ℕ) • t) j k 1 := by
  apply ((t.unit_coord hi).pow (4 ^ (l+1))).mul_right_cancel
  rw [transition_mul t hi, pow_succ' (2:ℤ), pow_succ' (2:ℕ), mul_smul,
    t.normer_mul, zpow_smul]
  conv_rhs =>
    rw [pow_succ 4, pow_mul, mul_right_comm, ← mul_pow, transition_mul t hi,
      mul_pow, mul_assoc, mul_comm (_ ^ 4) (transition _ _ _ _)]
  have he := transition_mul _ hj k 1
  simp only [pow_one] at he
  rw [he, mul_comm _ (_ ^ ((2 : ℤ).natAbs ^ 2)), mul_assoc]
  rfl

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
end
end

