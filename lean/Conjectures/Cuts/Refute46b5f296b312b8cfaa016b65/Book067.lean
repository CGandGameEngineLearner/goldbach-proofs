import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book043
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book055
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book060
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Choose
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Spectral Finset

variable {ι : Type} [Fintype ι]

def length (L : ι → ℕ) : Option ι → ℕ
  | none => ∑ i, L i
  | some i => L i

abbrev leg (L : ι → ℕ) (s : Option ι) := Fin (length L s)

variable (K : Type) [Field K] (L : ι → ℕ)

def entry (x : ∀ s, leg L s) : K := if ∑ i, (x (some i)).val = (x none).val then 1 else 0

def polynomial : Tensor K (Option ι) := Tensor.ofRaw (Raw.ofTable (leg L) (entry K L))

variable {L}

theorem polynomial_mono : Monotone (polynomial (ι := ι) K) := by
  intro L L' h
  have he (s) : length L s ≤ length L' s := by
    cases s with
    | none => exact sum_le_sum (fun i _ => h i)
    | some i => exact h i
  refine Raw.Restricts.pullback (fun s x => Fin.castLE (he s) x) ?_
  intro x
  change (∀ s, leg L s) at x
  refine (Raw.coeff_ofTable _ _ x).trans ?_
  exact (Raw.coeff_ofTable (leg L') (entry K L') (fun s => Fin.castLE (he s) (x s))).symm

theorem polynomial_ne_zero [Nonempty ι] (hL : ∀ i, 0 < L i) : polynomial K L ≠ 0 := by
  have hp (s) : 0 < length L s := by
    cases s with
    | none => exact sum_pos (fun i _ => hL i) univ_nonempty
    | some i => exact hL i
  intro h
  let x (s) : leg L s := ⟨0, hp s⟩
  have h' := (Tensor.ofRaw_eq_zero _).mp h x
  rw [Raw.coeff_ofTable] at h'
  simp [entry, x] at h'

theorem polynomial_rank [Infinite K] [Nonempty ι] (L : ι → ℕ) :
    polynomial K L ≤ (∑ i, L i : ℕ) := by
  classical
  let m := ∑ i, L i
  let v (i : Fin m) := Infinite.natEmbedding K i.val
  let M := Matrix.vandermonde v
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr ((Infinite.natEmbedding K).injective.comp Fin.val_injective))
  let f (l : Fin m) : (s : Option ι) → leg L s → K
    | none, u => M⁻¹ u l
    | some _, u => v l ^ u.val
  let A : Raw K (Option ι) := ⟨leg L, Fin m, f⟩
  have he : polynomial K L = Tensor.ofRaw A := by
    refine Tensor.ofRaw_eq (Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_)
    change (∀ s, leg L s) at x
    refine (Raw.coeff_ofTable _ _ x).trans ?_
    change entry K L x = ∑ l, ∏ s, f l s (x s)
    let b : Fin m := ⟨∑ i, (x (some i)).val,
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => (x (some i)).isLt)⟩
    simp only [Fintype.prod_option, f, prod_pow_eq_pow_sum]
    let a : Fin m := x none
    change entry K L x = (M⁻¹ * M) a b
    rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
    change (if b.val = a.val then (1 : K) else 0) = _
    simp only [Fin.ext_iff, eq_comm]
  rw [he]
  have h := Tensor.le_term_count A
  change _ ≤ (Fintype.card (Fin m) : Tensor K (Option ι)) at h
  rwa [Fintype.card_fin] at h

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Spectral

abbrev Site := Option Bool

abbrev sides (X Y Z : Type) : Site → Type
  | some false => X
  | some true => Y
  | none => Z

variable {K X Y Z U V W : Type} [Field K]
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]

instance instSides : (s : Site) → Fintype (sides X Y Z s)
  | some false => inferInstanceAs (Fintype X)
  | some true => inferInstanceAs (Fintype Y)
  | none => inferInstanceAs (Fintype Z)

def tuple {L : Site → Type} (x : L (some false)) (y : L (some true)) (z : L none) : ∀ s, L s
  | some false => x
  | some true => y
  | none => z

@[simp] theorem tuple_eta {L : Site → Type} (x : ∀ s, L s) :
    tuple (x (some false)) (x (some true)) (x none) = x := by
  funext s
  rcases s with _ | (_ | _) <;> rfl

def triple (T : X → Y → Z → K) : Raw K Site :=
  Raw.ofTable (sides X Y Z) (fun x => T (x (some false)) (x (some true)) (x none))

def read (A : Raw K Site) (x : A.leg (some false)) (y : A.leg (some true)) (z : A.leg none) :=
  A.coeff (tuple x y z)

theorem prod_site (f : Site → K) : ∏ s, f s = f (some false) * f (some true) * f none := by
  rw [Fintype.prod_option, Fintype.prod_bool]
  ring

theorem read_apply (A : Raw K Site) (x : A.leg (some false)) (y : A.leg (some true)) (z : A.leg none) :
    read A x y z = ∑ i, A.factor i (some false) x * A.factor i (some true) y * A.factor i none z := by
  simp only [read, Raw.coeff, prod_site, tuple]

theorem read_triple (T : X → Y → Z → K) : read (triple T) = T := by
  funext x y z
  exact Raw.coeff_ofTable _ _ _

theorem triple_read (A : Raw K Site) : Tensor.ofRaw (triple (read A)) = Tensor.ofRaw A := by
  let e (s : Site) : (triple (read A)).leg s ≃ A.leg s := match s with
    | none => Equiv.refl _
    | some false => Equiv.refl _
    | some true => Equiv.refl _
  refine Tensor.ofRaw_eq (Raw.equiv_coeff e fun x => ?_)
  refine (Raw.coeff_ofTable _ _ x).trans ?_
  apply congrArg A.coeff
  funext s
  rcases s with _ | (_ | _) <;> rfl

private def coordinates (L : Site → Type) :
    L (some false) × L (some true) × L none ≃ (∀ s, L s) where
  toFun p := tuple p.1 p.2.1 p.2.2
  invFun x := (x (some false), x (some true), x none)
  left_inv _ := rfl
  right_inv _ := tuple_eta _

theorem restricts_triple (A : X → Y → Z → K) (B : U → V → W → K)
    (f : U → X → K) (g : V → Y → K) (h : W → Z → K)
    (he : ∀ u v w, B u v w = ∑ x, ∑ y, ∑ z, f u x * g v y * h w z * A x y z) :
    (triple A).Restricts (triple B) := by
  let L (s : Site) : (triple B).leg s → (triple A).leg s → K := match s with
    | none => h
    | some false => f
    | some true => g
  refine (Raw.restricts_iff _ _).mpr ⟨L, fun x => ?_⟩
  rw [← (coordinates (triple A).leg).sum_comp]
  simp only [Fintype.sum_prod_type, prod_site]
  refine (Raw.coeff_ofTable _ _ x).trans ((he _ _ _).trans ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  exact congrArg _ (congrFun (congrFun (congrFun (read_triple A).symm i) j) k)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Spectral

variable (K : Type) [Field K]

def convolution (a b : ℕ) (x : Fin a) (y : Fin b) (z : Fin (a + b - 1)) : K :=
  if x.val + y.val = z.val then 1 else 0

def binary (a b : ℕ) := Tensor.ofRaw (triple (convolution K a b))

def reverseOutput (a b : ℕ) := Tensor.ofRaw (triple (fun x z y => convolution K a b x y z))

def BinaryLaw : Prop :=
  ∀ (f : Tensor K Site →+* NNReal), Monotone f → ∀ p : ℝ, 0 < p →
    (f (Tensor.wire K (some true) none 2) : ℝ) = (2 : ℝ) ^ p → ∀ m : ℕ,
    Row (fun n => (f (binary K (m + 1) (n + 1)) : ℝ) ^ (1 / p))
      (fun n => (f (reverseOutput K (m + 1) (n + 1)) : ℝ) ^ (1 / p)) m

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Spectral Finset

variable {K S : Type} [Field K] [Fintype S] [Nonempty S] {X : S → Type} [∀ s, Fintype (X s)]

abbrev array (v : (∀ s, X s) → K) := Tensor.ofRaw (Raw.ofTable X v)

def grade (w : (s : S) → X s → ℤ) (v : (∀ s, X s) → K) (x : ∀ s, X s) : K :=
  if ∑ s, w s (x s) = 0 then v x else 0

private theorem rescale (v : (∀ s, X s) → K) (f : (s : S) → X s → K) :
    array (fun x => (∏ s, f s (x s)) * v x) ≤ array v := by
  classical
  let A := Raw.ofTable X v
  let B := Raw.ofTable X (fun x => (∏ s, f s (x s)) * v x)
  let L (s) (x y : X s) := if y = x then f s x else 0
  refine ⟨L, fun x => ?_⟩
  change (∀ s, X s) at x
  change B.coeff x = ∑ l : A.term, ∏ s, ∑ y : X s, L s (x s) y * A.factor l s y
  simp only [L, ite_mul, zero_mul, Fintype.sum_ite_eq', prod_mul_distrib, ← mul_sum]
  exact (Raw.coeff_ofTable _ _ x).trans (congrArg _ (Raw.coeff_ofTable X v x).symm)

theorem grade_price [Infinite K] [DecidableEq S] (f : Tensor K S →+* NNReal) (hf : Monotone f)
    (v : (∀ s, X s) → K) (w : (s : S) → X s → ℤ)
    (hw : ∀ x, v x ≠ 0 → 0 ≤ ∑ s, w s (x s)) : f (array (grade w v)) ≤ f (array v) := by
  classical
  let P x := Polynomial.X ^ (∑ s, w s (x s)).toNat * Polynomial.C (v x)
  have he : (fun x => (P x).eval 0) = grade w v := by
    funext x
    by_cases hv : v x = 0
    · simp [P, grade, hv]
    by_cases hz : ∑ s, w s (x s) = 0
    · simp [P, grade, hz]
    have hn : (∑ s, w s (x s)).toNat ≠ 0 := by have := hw x hv; omega
    simp [P, grade, hz, hn]
  have h : ZClosure {u | array u ≤ array v} (grade w v) := by
    rw [← he]
    apply Speedup.path_closure P Polynomial.X Polynomial.X_ne_zero
    intro t ht
    rw [Polynomial.eval_X] at ht
    let a s x := t ^ (w s x)
    have ha (x : ∀ s, X s) (l : Finset S) : ∏ s ∈ l, a s (x s) = t ^ (∑ s ∈ l, w s (x s)) := by
      induction l using Finset.induction_on with
      | empty => simp
      | insert i l hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ ht]
    have hp : (fun x => (P x).eval t) = fun x => (∏ s, a s (x s)) * v x := by
      funext x
      by_cases hv : v x = 0
      · simp [P, hv]
      simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        ha, ← zpow_natCast, Int.toNat_of_nonneg (hw x hv)]
    rw [hp]
    exact rescale v a
  exact NNReal.coe_le_coe.mp (h.price f hf (by positivity) (fun _ ht => NNReal.coe_le_coe.mpr (hf ht)))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Spectral Finset

variable {F ι B : Type} [Field F] [Fintype ι] [Fintype B] [DecidableEq B]
  {X : Option ι → Type} [∀ s, Fintype (X s)]

theorem grade_labels (w : ∀ s, B × X s → ℤ) (v : (∀ s, B × X s) → F) (u : (∀ s, X s) → F)
    (rule : ∀ x, v x ≠ 0 → ((∑ s, w s (x s)) = 0 ↔ ∀ i, (x (some i)).1 = (x none).1))
    (aligned : ∀ x, (∀ i, (x (some i)).1 = (x none).1) → v x = u (fun s => (x s).2)) :
    array (grade w v) = (Fintype.card B : Tensor F (Option ι)) * array u := by
  classical
  rw [← Tensor.diag_eq_natCast B]
  refine Tensor.ofRaw_eq (Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_)
  change (∀ s, B × X s) at x
  erw [Raw.coeff_ofTable, Raw.coeff_mul, Raw.coeff_ofTable]
  have hd : (Raw.diag F (Option ι) B).coeff (fun s => (x s).1) =
      if ∀ i, (x (some i)).1 = (x none).1 then 1 else 0 := by
    change ∑ p, ∏ s, (if (x s).1 = p then (1 : F) else 0) = _
    rw [Fintype.sum_eq_single (x none).1]
    · rw [Fintype.prod_option]
      simp [Fintype.prod_ite_zero]
    · intro p hp
      exact prod_eq_zero (mem_univ none) (ite_eq_right hp.symm)
  change grade w v x = (Raw.diag F (Option ι) B).coeff (fun s => (x s).1) * u (fun s => (x s).2)
  rw [hd, grade]
  by_cases h : ∀ i, (x (some i)).1 = (x none).1
  · rw [ite_eq_left h, one_mul, ← aligned x h]
    by_cases hv : v x = 0
    · simp [hv]
    · rw [ite_eq_left ((rule x hv).mpr h)]
  · rw [ite_eq_right h, zero_mul]
    by_cases hv : v x = 0
    · simp [hv]
    · rw [ite_eq_right (mt (rule x hv).mp h)]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Finset Spectral

variable {ι : Type} [Fintype ι]

def weight (a l d m : ℤ) := a * (a - 1) * l + a * (2 * d + m)

private theorem excess (a b l d : ℤ) (hd : 0 ≤ d) (hl : d < l) (hne : a ≠ b) :
    0 < (a - b) * ((a - b - 1) * l + 2 * d + 1) := by
  rcases lt_or_gt_of_ne hne with h | h
  · have ht := mul_le_mul_of_nonneg_right (show a - b - 1 ≤ -2 by omega) (show 0 ≤ l by omega)
    exact mul_pos_of_neg_of_neg (by omega) (by omega)
  · have ht := mul_nonneg (show 0 ≤ a - b - 1 by omega) (show 0 ≤ l by omega)
    exact mul_pos (by omega) (by omega)

theorem weights (a l d : ι → ℤ) (b u : ℤ)
    (hd : ∀ i, 0 ≤ d i) (hl : ∀ i, d i < l i) (he : ∑ i, (a i * l i + d i) = b * (∑ i, l i) + u) :
    let W := -weight b (∑ i, l i) u (Fintype.card ι) + ∑ i, weight (a i) (l i) (d i) 1
    0 ≤ W ∧ (W = 0 ↔ ∀ i, a i = b) := by
  let v i := (a i - b) * ((a i - b - 1) * l i + 2 * d i + 1)
  have hv i : 0 ≤ v i ∧ (v i = 0 ↔ a i = b) := by
    by_cases h : a i = b
    · simp [v, h]
    · have hp : 0 < v i := excess _ _ _ _ (hd i) (hl i) h
      exact ⟨hp.le, iff_of_false hp.ne' h⟩
  have he' i : weight (a i) (l i) (d i) 1 =
      v i + (2 * b) * (a i * l i + d i) - b * (b + 1) * l i + b := by unfold v weight; ring
  have hW : -weight b (∑ i, l i) u (Fintype.card ι) + ∑ i, weight (a i) (l i) (d i) 1 =
      ∑ i, v i := by
    simp_rw [he']
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, he, ← mul_sum, sum_const]
    simp only [weight, card_univ, nsmul_eq_mul]
    ring
  dsimp only
  rw [hW]
  refine ⟨sum_nonneg (fun i _ => (hv i).1), ?_⟩
  simp only [sum_eq_zero_iff_of_nonneg (fun i _ => (hv i).1), mem_univ, forall_true_left, (hv _).2]

variable (K : Type) [Field K] (L : ι → ℕ) (k : ℕ)

private abbrev block (s : Option ι) := Fin k × leg L s

private def join (s : Option ι) (p : block L k s) : leg (fun i => k * L i) s :=
  Fin.cast (by cases s <;> simp [length, mul_sum]) (finProdFinEquiv p)

private theorem join_val (s : Option ι) (p : block L k s) :
    (join L k s p).val = p.1.val * length L s + p.2.val := by
  simp [join, finProdFinEquiv, add_comm, mul_comm]

private def big (x : ∀ s, block L k s) := entry K (fun i => k * L i) (fun s => join L k s (x s))

private def grading (s : Option ι) (p : block L k s) : ℤ :=
  if s.isNone then -weight p.1.val (length L s) p.2.val (Fintype.card ι)
  else weight p.1.val (length L s) p.2.val 1

private theorem grading_rule (x : ∀ s, block L k s) (hx : big K L k x ≠ 0) :
    0 ≤ ∑ s, grading L k s (x s) ∧
      ((∑ s, grading L k s (x s)) = 0 ↔ ∀ i, (x (some i)).1 = (x none).1) := by
  have he : ∑ i, ((x (some i)).1.val * L i + (x (some i)).2.val) =
      (x none).1.val * (∑ i, L i) + (x none).2.val := by
    simpa [big, entry, join_val, length] using hx
  have hw := weights (fun i => ((x (some i)).1.val : ℤ)) (fun i => (L i : ℤ))
    (fun i => ((x (some i)).2.val : ℤ)) (x none).1.val (x none).2.val
    (fun _ => by positivity) (fun i => by exact_mod_cast (x (some i)).2.isLt) (by exact_mod_cast he)
  simpa [Fintype.sum_option, grading, length, Fin.ext_iff] using hw

private theorem table_blocks :
    array (grade (grading L k) (big K L k)) = (k : Tensor K (Option ι)) * polynomial K L := by
  have he := grade_labels (grading L k) (big K L k) (entry K L)
    (fun x hx => (grading_rule K L k x hx).2) (by
      intro x h
      simp only [big, entry, join_val, length, h, sum_add_distrib, ← mul_sum, add_right_inj])
  rw [Fintype.card_fin] at he
  exact he

theorem polynomial_dilate [Infinite K] [DecidableEq ι] (f : Tensor K (Option ι) →+* NNReal)
    (hf : Monotone f) : k * f (polynomial K L) ≤ f (polynomial K (fun i => k * L i)) := by
  have hb : array (big K L k) ≤ polynomial K (fun i => k * L i) := by
    refine Raw.Restricts.pullback (join L k) fun x => ?_
    change (∀ s, block L k s) at x
    refine (Raw.coeff_ofTable _ _ x).trans ?_
    exact (Raw.coeff_ofTable _ (entry K (fun i => k * L i)) (fun s => join L k s (x s))).symm
  have h := grade_price f hf (big K L k) (grading L k) (fun x hx => (grading_rule K L k x hx).1)
  rw [table_blocks, map_mul, map_natCast] at h
  exact h.trans (hf hb)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Spectral Filter
open scoped Topology

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K] [Infinite K]

theorem scaling_polynomial (f : Tensor K (Option ι) →+* NNReal) (hf : Monotone f) :
    Scaling (fun L => (f (polynomial K L) : ℝ)) := by
  refine ⟨fun _ => by positivity, fun _ _ h => NNReal.coe_le_coe.mpr (hf (polynomial_mono K h)), ?_, ?_⟩
  · intro L
    have h := hf (polynomial_rank K L)
    rw [map_natCast] at h
    exact_mod_cast h
  · intro k L
    exact_mod_cast polynomial_dilate K L k f hf

def profile (f : Tensor K (Option ι) →+* NNReal) (t : ι → ℝ) :=
  scale (fun L => (f (polynomial K L) : ℝ)) t

variable {f : Tensor K (Option ι) →+* NNReal} (hf : Monotone f) {t : ι → ℝ} (ht : ∀ i, 0 < t i)
include hf ht

theorem profile_pos : 0 < profile f t := by
  apply (scaling_polynomial f hf).scale_pos ht (L := fun _ => 1)
  have h := hf (Tensor.one_le _ (polynomial_ne_zero K (L := fun _ => 1) (fun _ => zero_lt_one)))
  rw [map_one] at h
  exact_mod_cast zero_lt_one.trans_le h

theorem log_profile_limit {α : Type*} {l : Filter α} {N : α → ℝ}
    (hN : Tendsto N l atTop) {L : α → ι → ℕ}
    (hL : ∀ i, Tendsto (fun n => (L n i : ℝ) / N n) l (𝓝 (t i))) :
    Tendsto (fun n => Real.log (f (polynomial K (L n))) - Real.log (N n))
      l (𝓝 (Real.log (profile f t))) := by
  have h := (scaling_polynomial f hf).limit ht hN hL
  have hp := profile_pos hf ht
  apply (h.log hp.ne').congr'
  filter_upwards [hN.eventually_gt_atTop 0, h.eventually_const_lt hp] with n hn hn'
  exact Real.log_div ((div_pos_iff_of_pos_right hn).mp hn').ne' hn.ne'

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Spectral

def two {α : Type*} (x y : α) : Bool → α
  | false => x
  | true => y

def pairSite (i j : Fin 3) : Site → Fin 3
  | none => -i - j
  | some false => i
  | some true => j

def placement {X : Type*} (v : Fin 3 → X) (i j : Fin 3) := v ∘ pairSite i j

theorem pairSite_bijective {i j : Fin 3} (hij : i ≠ j) : Function.Bijective (pairSite i j) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

variable {K S : Type} [Field K] [Fintype S] [Nontrivial S] [DecidableEq S]
    {X : Type*} [PseudoMetricSpace X] (A : MatrixExponent.Prices.Atlas K X) (v : S → X)

private theorem exists_point :
    ∃ f : Tensor K S →+* NNReal, Monotone f ∧
      ∀ B, Real.log 2 * A.price v B = A.price v 2 * Real.log (f B) := by
  obtain ⟨_, d, _, f, hf, he⟩ := A.valid v
  have hn (B : Tensor K S) : 0 ≤ f B := by simpa using hf (Tensor.zero_le B)
  let g : Tensor K S →+* NNReal :=
    { toFun := fun B => ⟨f B, hn B⟩
      map_zero' := Subtype.ext (map_zero f)
      map_one' := Subtype.ext (map_one f)
      map_add' := fun a b => Subtype.ext (f.map_add a b)
      map_mul' := fun a b => Subtype.ext (f.map_mul a b) }
  refine ⟨g, hf, fun B => ?_⟩
  change Real.log 2 * A.price v B = A.price v 2 * Real.log (f B)
  rw [he, Tensor.values, Tensor.values, map_ofNat]
  ring

def point : Tensor K S →+* NNReal := (exists_point A v).choose

theorem point_mono : Monotone (point A v) := (exists_point A v).choose_spec.1

theorem price_eq (B : Tensor K S) :
    Real.log 2 * A.price v B = A.price v 2 * Real.log (point A v B) :=
  (exists_point A v).choose_spec.2 B

theorem placement_two (v : Fin 3 → X) {i j : Fin 3} (hij : i ≠ j) :
    A.price (placement v i j) 2 = A.price v 2 := by
  unfold placement
  rw [A.place, Function.comp_apply, Tensor.place_eq_group _ (pairSite_bijective hij).2, map_ofNat]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Spectral

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]

def flip : Site → Site
  | none => none
  | some false => some true
  | some true => some false

def turn : Site → Site
  | none => some true
  | some false => some false
  | some true => none

private theorem turn_le (T : X → Y → Z → K) :
    Tensor.place turn (Tensor.ofRaw (triple T)) ≤ Tensor.ofRaw (triple (fun x z y => T x y z)) := by
  let A := (triple T).group turn
  let L (s : Site) : A.leg s → sides X Z Y s := match s with
    | none => fun x => x ⟨some true, rfl⟩
    | some false => fun x => x ⟨some false, rfl⟩
    | some true => fun x => x ⟨none, rfl⟩
  refine Raw.Restricts.pullback L fun x => ?_
  erw [Raw.coeff_group, Raw.coeff_ofTable, Raw.coeff_ofTable]
  rfl

theorem place_turn (a b : ℕ) : Tensor.place turn (binary K a b) = reverseOutput K a b := by
  apply le_antisymm (turn_le _)
  have h := Tensor.place_mono turn (turn_le (fun x z y => convolution K a b x y z))
  rw [← Tensor.place_comp, show turn ∘ turn = id by funext s; rcases s with _ | (_ | _) <;> rfl,
    Tensor.place_id] at h
  exact h

private theorem flip_le (a b : ℕ) : Tensor.place flip (binary K a b) ≤ binary K b a := by
  let A := (triple (convolution K a b)).group flip
  let L (s : Site) : A.leg s → sides (Fin b) (Fin a) (Fin (b + a - 1)) s := match s with
    | none => fun x => Fin.cast (show a + b - 1 = b + a - 1 by omega) (x ⟨none, rfl⟩)
    | some false => fun x => x ⟨some true, rfl⟩
    | some true => fun x => x ⟨some false, rfl⟩
  refine Raw.Restricts.pullback L fun x => ?_
  erw [Raw.coeff_group, Raw.coeff_ofTable, Raw.coeff_ofTable]
  unfold convolution
  rw [Nat.add_comm]
  rfl

theorem place_flip (a b : ℕ) : Tensor.place flip (binary K a b) = binary K b a := by
  apply le_antisymm (flip_le _ _)
  have h := Tensor.place_mono flip (flip_le (K := K) b a)
  rw [← Tensor.place_comp, show flip ∘ flip = id by funext s; rcases s with _ | (_ | _) <;> rfl,
    Tensor.place_id] at h
  exact h

theorem binary_eq (a b : ℕ) : binary K a b = polynomial K (two a b) := by
  classical
  let d := length (two a b) none
  have hd : d = a + b := by simp [d, length, two, add_comm]
  let W (x : Fin a) (y : Fin b) (z : Fin d) : K := if x.val + y.val = z.val then 1 else 0
  let A := Raw.ofTable (leg (two a b)) (entry K (two a b))
  have he : read A = W := by
    funext x y z
    refine (Raw.coeff_ofTable _ _ _).trans ?_
    simp [entry, W, tuple, Nat.add_comm]
  change Tensor.ofRaw (triple _) = Tensor.ofRaw A
  rw [← triple_read A, he]
  change Tensor.ofRaw (triple (convolution K a b)) = Tensor.ofRaw (triple W)
  let e := Fin.castLE (show a + b - 1 ≤ d by omega)
  let δ {α : Type} (x y : α) : K := if x = y then 1 else 0
  apply Tensor.ofRaw_eq
  constructor
  · refine restricts_triple _ _ δ δ (fun z z' => δ z (e z')) fun x y z => ?_
    simp only [δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Fintype.sum_ite_eq]
    let l : Fin (a + b - 1) := ⟨x.val + y.val, by have := x.isLt; have := y.isLt; omega⟩
    rw [Fintype.sum_eq_single l]
    · simp [convolution, l, W, e, Fin.ext_iff, eq_comm]
    · intro j hj
      have h' : x.val + y.val ≠ j.val := fun h' => hj (Fin.ext h'.symm)
      simp [convolution, h']
  · refine restricts_triple _ _ δ δ (fun z z' => δ (e z) z') fun x y z => ?_
    simp only [δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Fintype.sum_ite_eq]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Filter
open scoped Topology

variable {K : Type} [Field K] {X : Type*} [PseudoMetricSpace X] (A : MatrixExponent.Prices.Atlas K X)
    (v : Fin 3 → X)

def pairs (i j : Fin 3) (x y : ℝ) : ℝ :=
  if i ≠ j ∧ 0 < x ∧ 0 < y then
    A.price v 2 * Real.log (profile (point A (placement v i j)) (two x y))
  else 0

variable [Infinite K] {i j : Fin 3} {x y : ℝ}

theorem pairs_limit (hij : i ≠ j) (hx : 0 < x) (hy : 0 < y)
    {α : Type*} {l : Filter α} {N : α → ℝ} (hN : Tendsto N l atTop) {L : α → Bool → ℕ}
    (hL : ∀ i, Tendsto (fun n => (L n i : ℝ) / N n) l (𝓝 (two x y i))) :
    Tendsto (fun n => Real.log 2 * A.price (placement v i j) (polynomial K (L n)) -
      A.price v 2 * Real.log (N n)) l (𝓝 (pairs A v i j x y)) := by
  have ht : ∀ b, 0 < two x y b := by rintro (_ | _) <;> assumption
  have h := (log_profile_limit (point_mono A (placement v i j)) ht hN hL).const_mul (A.price v 2)
  rw [pairs, ite_eq_left ⟨hij, hx, hy⟩]
  apply h.congr'
  filter_upwards [] with n
  rw [price_eq A (placement v i j), placement_two A v hij, mul_sub]

theorem pairs_scale (hij : i ≠ j) {s : ℝ} (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    pairs A v i j (s * x) (s * y) = pairs A v i j x y + A.price v 2 * Real.log s := by
  have ht : ∀ b, 0 < two x y b := by rintro (_ | _) <;> assumption
  let f := point A (placement v i j)
  have hf : Monotone f := point_mono _ _
  have he : profile f (two (s * x) (s * y)) = s * profile f (two x y) := by
    rw [show two (s * x) (s * y) = s • two x y by funext b; cases b <;> rfl]
    exact (scaling_polynomial f hf).scale_smul ht hs
  rw [pairs, pairs, ite_eq_left ⟨hij, mul_pos hs hx, mul_pos hs hy⟩, ite_eq_left ⟨hij, hx, hy⟩,
    he, Real.log_mul hs.ne' (profile_pos hf ht).ne']
  ring

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Spectral Finset

variable {K : Type} [Field K]

private theorem placed_le {S T U : Type} [Fintype S] [Fintype T] [Fintype U]
    [DecidableEq S] [DecidableEq T] [DecidableEq U] {L : S → ℕ} {M : T → ℕ}
    (f : Option S → U) (g : Option T → U)
    (v : ∀ t, (∀ s, f s = g t → leg L s) → leg M t)
    (he : ∀ x, entry K L x = entry K M (fun t => v t (fun s _ => x s))) :
    Tensor.place f (polynomial K L) ≤ Tensor.place g (polynomial K M) := by
  let A := Raw.ofTable (leg L) (entry K L)
  let B := Raw.ofTable (leg M) (entry K M)
  let V (u : U) (x : (A.group f).leg u) : (B.group g).leg u :=
    fun t => v t (fun s h => x ⟨s, h.trans t.property⟩)
  refine Raw.Restricts.pullback V fun x => ?_
  erw [Raw.coeff_group, Raw.coeff_group, Raw.coeff_ofTable, Raw.coeff_ofTable, he]
  congr 1
  funext t
  unfold V
  congr 1
  funext s h
  have aux (u : U) (h : f s = u) : x (f s) ⟨s, rfl⟩ = x u ⟨s, h⟩ := by cases h; rfl
  exact aux _ h

private def pins (i j k : Fin 3) : Site → Fin 3
  | none => k
  | some false => i
  | some true => j

def terminal (k : Fin 3) : Option (Fin 3) → Fin 3
  | none => k
  | some i => i

variable {i j k : Fin 3} {L : Fin 3 → ℕ}

private theorem pairSite_eq (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    pairSite i j = pins i j k := by
  funext t
  rcases t with _ | (_ | _) <;> simp [pairSite, pins]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | decide

private theorem sum_three (v : Fin 3 → ℕ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ t, v t = v i + v j + v k := by
  have he : {i, j, k} = (univ : Finset (Fin 3)) := by
    apply Finset.eq_univ_of_card
    simp [hij, hik, hjk]
  simp [← he, hij, hik, hjk, add_assoc]

private theorem pair_length (a b : ℕ) : length (two a b) none = a + b := by
  simp [length, two, add_comm]

private def shift (d z w : ℕ) : ℕ :=
  if w ≤ z ∧ z - w < d then z - w else d - 1

theorem absorb (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : 0 < L i) :
    Tensor.place (terminal k) (polynomial K L) ≤
      Tensor.place (pairSite i j) (polynomial K (two (L i) (L j))) := by
  rw [pairSite_eq hij hik hjk]
  let M := two (L i) (L j)
  let D := L i + L j
  have hd : length M none = D := pair_length _ _
  have hshift (z w : ℕ) : shift D z w < length M none := by
    rw [hd]
    unfold shift D
    split <;> omega
  let v : ∀ t, (∀ s, terminal k s = pins i j k t → leg L s) → leg M t
    | some false, x => x (some i) rfl
    | some true, x => x (some j) rfl
    | none, x => ⟨shift D (x none rfl).val (x (some k) rfl).val, hshift _ _⟩
  refine placed_le _ _ v fun x => ?_
  have h₁ : (x (some i)).val < L i := (x (some i)).isLt
  have h₂ : (x (some j)).val < L j := (x (some j)).isLt
  simp only [entry, sum_three _ hij hik hjk, Fintype.sum_bool, v]
  congr 1
  apply propext
  unfold shift D
  split <;> omega

theorem extract_pair (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : 0 < L i)
    (hk : L i + L j ≤ L k) :
    Tensor.place (some ∘ pairSite i j) (polynomial K (two (L i) (L j))) ≤ polynomial K L := by
  rw [pairSite_eq hij hik hjk]
  let M := two (L i) (L j)
  let D := L i + L j
  have hd : length M none = D := pair_length _ _
  have hout : D - 1 < length L none := by
    rw [length, sum_three _ hij hik hjk]
    unfold D
    omega
  let v : ∀ t, (∀ s, some (pins i j k s) = t → leg M s) → leg L t
    | none, _ => ⟨D - 1, hout⟩
    | some l, x =>
      if hi' : i = l then Fin.cast (congrArg L hi') (x (some false) (congrArg some hi'))
      else if hj' : j = l then Fin.cast (congrArg L hj') (x (some true) (congrArg some hj'))
      else
        have eq : k = l := by omega
        have hD : D - 1 < L l := by rw [← eq]; unfold D; omega
        ⟨D - 1 - (x none (congrArg some eq)).val, (Nat.sub_le _ _).trans_lt hD⟩
  rw [← Tensor.place_id (polynomial K L)]
  refine placed_le _ _ v fun x => ?_
  have h₁ : (x none).val < D := hd ▸ (x none).isLt
  simp only [entry, sum_three _ hij hik hjk, Fintype.sum_bool, v, hij, hik, hjk,
    dite_eq_right, dite_eq_left, eq_self, not_false_eq_true]
  congr 1
  apply propext
  change (x (some true)).val + (x (some false)).val = (x none).val ↔
    (x (some false)).val + (x (some true)).val + (D - 1 - (x none).val) = D - 1
  omega

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Filter Spectral
open scoped Topology

variable {K : Type} [Field K] {X : Type*} [PseudoMetricSpace X] (A : MatrixExponent.Prices.Atlas K X)
    (v : Fin 3 → X) {i j k : Fin 3} {x y : ℝ}

theorem remaining (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : -i - j = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | decide

theorem price_flip (i j : Fin 3) (a b : ℕ) :
    A.price (placement v i j) (binary K a b) = A.price (placement v j i) (binary K b a) := by
  have he : placement v i j = placement v j i ∘ flip := by
    funext s
    rcases s with _ | (_ | _) <;> simp [placement, pairSite, flip, sub_eq_add_neg, add_comm]
  rw [he, A.place, Function.comp_apply, place_flip]

theorem price_turn (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : ℕ) :
    A.price (placement v i k) (binary K a b) = A.price (placement v i j) (reverseOutput K a b) := by
  have he : placement v i k = placement v i j ∘ turn := by
    funext s
    rcases s with _ | (_ | _) <;>
      simp [placement, pairSite, turn, remaining hij hik hjk, remaining hik hij hjk.symm]
  rw [he, A.place, Function.comp_apply, place_turn]

theorem binary_ne_zero (a b : ℕ) : binary K (a + 1) (b + 1) ≠ 0 := by
  rw [binary_eq]
  exact polynomial_ne_zero K (by rintro (_|_) <;> exact Nat.succ_pos _)

theorem reverse_ne_zero (a b : ℕ) : reverseOutput K (a + 1) (b + 1) ≠ 0 := by
  rw [← place_turn]
  intro hz
  have he := congrArg (Tensor.place turn) hz
  rw [← Tensor.place_comp, show turn ∘ turn = id by funext s; rcases s with _ | (_ | _) <;> rfl,
    Tensor.place_id, Tensor.place_zero] at he
  exact binary_ne_zero a b he

theorem point_pos {f : Tensor K Site →+* NNReal} (hf : Monotone f)
    {T : Tensor K Site} (hT : T ≠ 0) : 0 < (f T : ℝ) := by
  have h := hf (Tensor.one_le _ hT)
  rw [map_one] at h
  exact_mod_cast zero_lt_one.trans_le h

theorem scaled_wire (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {d : ℝ} (hd : 0 < d) (he : Dist.dist (v j) (v k) = d) :
    0 < A.price v 2 ∧
      (point A (placement v i j) (Tensor.wire K (some true) none 2) : ℝ) = (2 : ℝ) ^ (d / A.price v 2) := by
  let w := placement v i j
  let B := Tensor.wire K (some true) none 2
  have he' : A.price w B = d := by
    rw [show A.price w B = Dist.dist (w (some true)) (w none) from A.wire _ _ _]
    simpa [w, placement, pairSite, remaining hij hik hjk] using he
  have hD := price_eq A w B
  rw [he', placement_two A v hij] at hD
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hone : (1 : ℝ) ≤ point A w B := by
    have h := point_mono A w (Tensor.one_le_wire K (some true) none (n := 2) (by decide))
    rw [map_one] at h
    exact_mod_cast h
  have hpos : 0 < A.price v 2 := pos_of_mul_pos_left (hD ▸ mul_pos hlog hd) (Real.log_nonneg hone)
  refine ⟨hpos, ?_⟩
  rw [Real.rpow_def_of_pos (by norm_num), ← mul_div_assoc, hD, mul_div_cancel_left₀ _ hpos.ne',
    Real.exp_log (zero_lt_one.trans_le hone)]

variable [Infinite K]

theorem binary_limit (hij : i ≠ j) (hx : 0 < x) (hy : 0 < y) {a b : ℝ → ℕ}
    (ha : Tendsto (fun n => (a n : ℝ) / n) atTop (𝓝 x))
    (hb : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 y)) :
    Tendsto (fun n => Real.log 2 * A.price (placement v i j) (binary K (a n + 1) (b n + 1)) -
      A.price v 2 * Real.log n) atTop (𝓝 (pairs A v i j x y)) := by
  have h₁ : Tendsto (fun n : ℝ => 1 / n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simp_rw [binary_eq]
  apply pairs_limit A v hij hx hy tendsto_id
  rintro (_ | _)
  · simpa only [two, Nat.cast_add, Nat.cast_one, add_div, add_zero, id_eq] using ha.add h₁
  · simpa only [two, Nat.cast_add, Nat.cast_one, add_div, add_zero, id_eq] using hb.add h₁

theorem pairs_symm (i j : Fin 3) (x y : ℝ) : pairs A v i j x y = pairs A v j i y x := by
  by_cases h : i ≠ j ∧ 0 < x ∧ 0 < y
  swap; · have : ¬(j ≠ i ∧ 0 < y ∧ 0 < x) := by tauto
          simp only [pairs, ite_eq_right h, ite_eq_right this]
  obtain ⟨hij, hx, hy⟩ := h
  have ha := tendsto_nat_floor_mul_div_atTop hx.le
  have hb := tendsto_nat_floor_mul_div_atTop hy.le
  have h := binary_limit A v hij hx hy ha hb
  simp_rw [price_flip A v i j] at h
  exact tendsto_nhds_unique h (binary_limit A v hij.symm hy hx hb ha)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Filter
open scoped Topology

private def volume (n : ℕ) : ℝ := n * Real.log n - Real.log n.factorial

def correction (n : ℕ) := Real.log n - Real.log n.factorial / n

private theorem volume_step (n : ℕ) :
    (n : ℝ) / (n + 1) ≤ volume (n + 1) - volume n ∧ volume (n + 1) - volume n ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num [volume]
  have h₀ : 0 < (n : ℝ) := by positivity
  have h₁ : 0 < (n : ℝ) + 1 := by positivity
  have he : volume (n + 1) - volume n = (n : ℝ) * (Real.log (n + 1) - Real.log n) := by
    unfold volume
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.log_mul h₁.ne' (by positivity)]
    ring
  rw [he]
  have hl := Real.log_le_sub_one_of_pos (div_pos h₀ h₁)
  have hu := Real.log_le_sub_one_of_pos (div_pos h₁ h₀)
  rw [Real.log_div h₀.ne' h₁.ne', show (n : ℝ) / (n + 1) - 1 = -1 / (n + 1) by field_simp; ring, neg_div] at hl
  rw [Real.log_div h₁.ne' h₀.ne', add_div, div_self h₀.ne', add_sub_cancel_left] at hu
  constructor
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by rw [one_div] at hl; linarith) h₀.le
  · rw [mul_comm, ← le_div_iff₀ h₀]
    exact hu

theorem correction_le (n : ℕ) : correction n ≤ 1 := by
  have h (m : ℕ) : volume m ≤ m := by
    induction m with
    | zero => simp [volume]
    | succ m ih => rw [Nat.cast_succ]; linarith [(volume_step m).2]
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num [correction]
  have he := h n
  unfold volume at he
  unfold correction
  field_simp
  linarith

theorem correction_limit : Tendsto correction atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) := by
    simpa using tendsto_natCast_div_add_atTop (1 : ℝ)
  have h := (tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => (volume_step n).1) (fun n => (volume_step n).2)).cesaro
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Finset.sum_range_sub]
  unfold volume correction
  simp only [Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, Real.log_one, zero_mul, sub_zero]
  field_simp

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Finset

variable {m : ℕ} {ι : Type} [Fintype ι]

private def support (q : Equiv.Perm (Fin m)) (x : Fin m → ℤ) (p : Fin m × Fin m) :=
  if q p.1 < q p.2 then x p.2 - x p.1 else 0

def variation (x : Fin m → ℤ) := ∑ p : Fin m × Fin m, max (x p.2 - x p.1) 0

private theorem support_le (q : Equiv.Perm (Fin m)) (x : Fin m → ℤ) (p : Fin m × Fin m) :
    support q x p ≤ max (x p.2 - x p.1) 0 := by
  unfold support
  split <;> simp

private theorem support_eq (p q : Equiv.Perm (Fin m)) (x : Fin m → ℤ)
    (hx : ∀ a b, x a < x b ↔ p a < p b) :
    (∑ u, support q x u) = variation x ↔ p = q := by
  rw [variation, sum_eq_sum_iff_of_le (fun u _ => support_le q x u)]
  constructor
  · intro he
    have hm : StrictMono (fun i => q (p.symm i)) := by
      intro a b hab
      have h := he (p.symm a, p.symm b) (mem_univ _)
      have h' : x (p.symm a) < x (p.symm b) := (hx _ _).mpr (by simpa using hab)
      by_contra! hc
      simp [support, not_lt.mpr hc] at h
      omega
    apply Equiv.ext
    intro a
    simpa using (congrFun hm.eq_id (p a)).symm
  · rintro rfl u _
    simp only [support, ← hx]
    split <;> omega

theorem variation_rule (p : Option ι → Equiv.Perm (Fin m)) (x : Option ι → Fin m → ℤ)
    (hx : ∀ s a b, x s a < x s b ↔ p s a < p s b)
    (he : ∀ a, ∑ i, x (some i) a = x none a) :
    variation (x none) ≤ ∑ i, variation (x (some i)) ∧
      (variation (x none) = ∑ i, variation (x (some i)) ↔ ∀ i, p (some i) = p none) := by
  have hr : variation (x none) = ∑ i, ∑ u, support (p none) (x (some i)) u := by
    rw [← (support_eq _ _ _ (hx none)).mpr rfl, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    unfold support
    split <;> simp [*, sum_sub_distrib]
  have hl i : (∑ u, support (p none) (x (some i)) u) ≤ variation (x (some i)) :=
    sum_le_sum fun u _ => support_le _ _ u
  rw [hr]
  refine ⟨sum_le_sum fun i _ => hl i, ?_⟩
  simp only [sum_eq_sum_iff_of_le (fun i _ => hl i), mem_univ, forall_true_left,
    support_eq _ _ _ (hx _)]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Spectral Finset

abbrev Deg (m d : ℕ) := {x : Fin m → ℕ // ∑ i, x i ≤ d}

instance (m d : ℕ) : Fintype (Deg m d) := by
  classical
  let f (x : Deg m d) (i : Fin m) : Fin (d + 1) :=
    ⟨x.val i, Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans x.property)⟩
  exact Fintype.ofInjective f (fun x y h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

variable {ι : Type} [Fintype ι]

abbrev leg (m : ℕ) (L : ι → ℕ) (s : Option ι) := Deg m (Profile.length L s)

variable (F : Type) [Field F] (m : ℕ) (L : ι → ℕ)

def entry (x : ∀ s, leg m L s) : F := if ∑ i, (x (some i)).val = (x none).val then 1 else 0

def simplex : Tensor F (Option ι) := Tensor.ofRaw (Raw.ofTable (leg m L) (entry F m L))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Spectral Finset

abbrev Letter (m : ℕ) := Option (Fin m)
abbrev Word (m d : ℕ) := Sym (Letter m) d

variable {m d : ℕ}

private theorem size (t : Multiset (Letter m)) :
    t.count none + ∑ i, t.count (some i) = t.card := by
  rw [← Fintype.sum_option (fun i => t.count i),
    Multiset.sum_count_eq_card (fun _ _ => mem_univ _)]

private theorem ext_word {t u : Multiset (Letter m)} (hd : t.card = u.card) :
    t = u ↔ ∀ i, t.count (some i) = u.count (some i) := by
  refine ⟨fun h => by rw [h]; simp, fun h => Multiset.ext.mpr ?_⟩
  rintro (_ | i)
  · have ht := size t
    have hu := size u
    simp_rw [h] at ht
    omega
  · exact h i

private def unpad (t : Word m d) : Deg m d :=
  ⟨fun i => t.val.count (some i),
    (Nat.le_add_left _ _).trans_eq ((size t.val).trans t.property)⟩

def coordinates (m d : ℕ) : Word m d ≃ Deg m d := Equiv.ofBijective unpad (by
  constructor
  · intro t u h
    exact Subtype.ext ((ext_word (t.property.trans u.property.symm)).mpr
      (fun i => congrFun (congrArg Subtype.val h) i))
  · intro x
    let t := Multiset.replicate (d - ∑ i, x.val i) none +
      ∑ i, Multiset.replicate (x.val i) (some i)
    have he : t.card = d := by
      simp only [t, Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]
      exact Nat.sub_add_cancel x.property
    refine ⟨⟨t, he⟩, Subtype.ext (funext fun i => ?_)⟩
    simp [unpad, t, Multiset.count_replicate, Multiset.count_sum'])

variable {ι : Type} [Fintype ι] (L R : ι → ℕ)

def merge (x : ∀ i, Word m (L i)) : Word m (∑ i, L i) :=
  ⟨∑ i, (x i).val, by rw [Multiset.card_sum]; exact sum_congr rfl fun i _ => (x i).property⟩

private theorem merge_eq (x : ∀ s, Word m (Profile.length L s)) :
    merge L (fun i => x (some i)) = x none ↔
      ∑ i, (unpad (x (some i))).val = (unpad (x none)).val := by
  erw [Subtype.ext_iff, ext_word ((merge L _).property.trans (x none).property.symm)]
  simp only [merge, Multiset.count_sum', unpad, funext_iff, Finset.sum_apply]

abbrev Both (m : ℕ) (s : Option ι) := Word m (Profile.length L s) × Word m (Profile.length R s)
abbrev Inputs (m : ℕ) := ∀ i, Both L R m (some i)

def extend (x : Inputs L R m) : ∀ s, Both L R m s
  | some i => x i
  | none => (merge L (fun i => (x i).1), merge R (fun i => (x i).2))

variable (F : Type) [Field F] (m) [DecidableEq ι]

def double : Raw F (Option ι) :=
  ⟨Both L R m, Inputs L R m, fun x s y => if extend L R x s = y then 1 else 0⟩

theorem double_coeff (x : ∀ s, Both L R m s) :
    (double m L R F).coeff x =
      if extend L R (fun i => x (some i)) none = x none then 1 else 0 := by
  classical
  change ∑ y : Inputs L R m, ∏ s, (if extend L R y s = x s then (1 : F) else 0) = _
  rw [Fintype.sum_eq_single (fun i => x (some i))]
  · rw [Fintype.prod_option]
    simp [extend]
  · intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact prod_eq_zero (mem_univ (some i)) (ite_eq_right hi)

theorem double_eq : Tensor.ofRaw (double m L R F) = simplex F m L * simplex F m R := by
  unfold simplex
  rw [← Tensor.ofRaw_mul]
  let e s := (coordinates m (Profile.length L s)).prodCongr (coordinates m (Profile.length R s))
  refine Tensor.ofRaw_eq (Raw.equiv_coeff e fun x => ?_)
  change (∀ s, Both L R m s) at x
  erw [double_coeff, Raw.coeff_mul, Raw.coeff_ofTable, Raw.coeff_ofTable]
  change _ = entry F m L (fun s => unpad (x s).1) * entry F m R (fun s => unpad (x s).2)
  simp only [entry, ite_mul, one_mul, zero_mul, ← ite_and]
  congr 1
  exact propext (Prod.ext_iff.trans (and_congr (merge_eq L (fun s => (x s).1))
    (merge_eq R (fun s => (x s).2))))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Finset

theorem count_lower (m q : ℕ) : q ^ m ≤ m.factorial * Fintype.card (Deg m q) := by
  have h := (Fintype.card_congr (coordinates m q)).le
  change Fintype.card (Sym (Option (Fin m)) q) ≤ Fintype.card (Deg m q) at h
  rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin,
    show m + 1 + q - 1 = q + m by omega, Nat.choose_symm_add] at h
  calc
    _ ≤ (q + 1) ^ m := Nat.pow_le_pow_left (by omega) _
    _ ≤ (q + 1).ascFactorial m := Nat.pow_succ_le_ascFactorial _ _
    _ = m.factorial * (q + m).choose m := Nat.ascFactorial_eq_factorial_mul_choose _ _
    _ ≤ _ := Nat.mul_le_mul_left _ h

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Finset

abbrev Mon (m : ℕ) := Multiset (Letter m)
abbrev Poly (F : Type) [Field F] (m : ℕ) := AddMonoidAlgebra F (Mon m × Mon m)

variable (F : Type) [Field F] {m : ℕ}

private def mon (u v : Mon m) : Poly F m := AddMonoidAlgebra.single (u, v) 1

def mix (u v w : Mon m) : Poly F m :=
  mon F u v * (w.map fun i => mon F {i} 0 + mon F 0 {i}).prod

private theorem mon_mul (u v p q : Mon m) : mon F u v * mon F p q = mon F (u + p) (v + q) := by
  simp [mon]

private theorem mix_mul (u v w a b c : Mon m) :
    mix F u v w * mix F a b c = mix F (u + a) (v + b) (w + c) := by
  unfold mix
  rw [mul_mul_mul_comm, mon_mul, Multiset.map_add, Multiset.prod_add]

theorem mix_prod {ι : Type} (s : Finset ι) (u v w : ι → Mon m) :
    ∏ i ∈ s, mix F (u i) (v i) (w i) = mix F (∑ i ∈ s, u i) (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mix, mon, AddMonoidAlgebra.one_def]; rfl
  | insert i s hi ih => simp only [prod_insert hi, sum_insert hi, ih, mix_mul]

private theorem mix_cons (u v w : Mon m) (i : Letter m) :
    mix F u v (i ::ₘ w) = mix F (i ::ₘ u) v w + mix F u (i ::ₘ v) w := by
  unfold mix
  rw [Multiset.map_cons, Multiset.prod_cons, ← mul_assoc, mul_add, add_mul,
    mul_comm (mon F u v) (mon F _ _), mon_mul, mul_comm (mon F u v) (mon F _ _), mon_mul]
  simp

theorem mix_high (u v w p q : Mon m) (h : v.card + w.card ≤ q.card) :
    (mix F u v w).coeff (p, q) = if (u, v + w) = (p, q) then 1 else 0 := by
  induction w using Multiset.induction_on generalizing u v with
  | empty => simp [mix, mon, Finsupp.single_apply]
  | cons i w ih =>
    have hne : (i ::ₘ u, v + w) ≠ (p, q) := by
      intro he
      have he' := congrArg (fun z => z.2.card) he
      simp at he' h
      omega
    rw [mix_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, ih, ite_eq_right hne, zero_add]
    · simp
    all_goals simp at h ⊢; omega

theorem mix_low (u v w p q : Mon m) (h : q.card < v.card) :
    (mix F u v w).coeff (p, q) = 0 := by
  induction w using Multiset.induction_on generalizing u v with
  | empty =>
    have : v ≠ q := by rintro rfl; exact lt_irrefl _ h
    simp [mix, mon, this]
  | cons i w ih =>
    rw [mix_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih _ _ h, ih, add_zero]
    simp; omega

abbrev Part (m a b : ℕ) (t : Fin (a + 1)) := Word m (a + b - t.val) × Word m t.val

theorem expand_mix {a b : ℕ} (x : Word m a) (y : Word m b) :
    ∃ c : ∀ t : Fin (a + 1), Part m a b t → F,
      ∑ t, ∑ z, c t z • mix F 0 z.2.val z.1.val = mix F x.val 0 y.val := by
  classical
  let B (z : Σ t : Fin (a + 1), Part m a b t) := mix F 0 z.2.2.val z.2.1.val
  let W := Submodule.span F (Set.range B)
  have h (u v w : Mon m) (hu : u.card + v.card ≤ a) (hw : u.card + v.card + w.card = a + b) :
      mix F u v w ∈ W := by
    induction u using Multiset.induction_on generalizing v w with
    | empty =>
      simp only [Multiset.card_zero, zero_add] at hu hw
      let t : Fin (a + 1) := ⟨v.card, by omega⟩
      let z : Part m a b t := (⟨w, by dsimp [t]; omega⟩, ⟨v, rfl⟩)
      exact Submodule.subset_span ⟨⟨t, z⟩, rfl⟩
    | cons i u ih =>
      have h₁ : mix F u v (i ::ₘ w) ∈ W := ih _ _ (by simp at hu; omega) (by simp at hw ⊢; omega)
      have h₂ : mix F u (i ::ₘ v) w ∈ W := ih _ _ (by simp at hu ⊢; omega) (by simp at hw ⊢; omega)
      rw [mix_cons] at h₁
      exact (W.add_mem_iff_left h₂).mp h₁
  have he := h x.val 0 y.val (by simp) (by simp)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp he
  refine ⟨fun t z => c ⟨t, z⟩, ?_⟩
  rw [Fintype.sum_sigma] at hc
  exact hc

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Spectral Finset
open scoped NNReal

variable {ι F : Type} [Fintype ι] [Field F] {m : ℕ}

private abbrev Slot (L : ι → ℕ) := ∀ i, Fin (L i + 1)
private abbrev left {L : ι → ℕ} (R : ι → ℕ) (t : Slot L) (i : ι) := L i + R i - (t i).val
private abbrev right {L : ι → ℕ} (t : Slot L) (i : ι) := (t i).val

private def old (F : Type) [Field F] {a b : ℕ} (z : Word m a × Word m b) :=
  mix F z.1.val 0 z.2.val

private def new (F : Type) [Field F] {a b : ℕ} (z : Word m a × Word m b) :=
  mix F 0 z.2.val z.1.val

private def changeVar (F : Type) [Field F] {a b : ℕ} (z : Word m a × Word m b) :=
  (expand_mix F z.1 z.2).choose

private theorem changeVar_spec {a b : ℕ} (z : Word m a × Word m b) :
    old F z = ∑ t, ∑ y, changeVar F z t y • new F y :=
  (expand_mix F z.1 z.2).choose_spec.symm

private def read (F : Type) [Field F] {a b : ℕ} (z : Word m a × Word m b) : Poly F m →ₗ[F] F :=
  (Finsupp.lapply (z.1.val, z.2.val)).comp (AddMonoidAlgebra.coeffLinearEquiv F).toLinearMap

private theorem read_old {a b : ℕ} (z y : Word m a × Word m b) :
    read F z (old F y) = if y = z then 1 else 0 := by
  change (mix F y.1.val 0 y.2.val).coeff (z.1.val, z.2.val) = _
  rw [mix_high _ _ _ _ _ _ (by simp), zero_add]
  congr 1
  exact propext (Prod.ext_iff.trans ((and_congr Subtype.ext_iff.symm Subtype.ext_iff.symm).trans Prod.ext_iff.symm))

private theorem read_new {a b c d : ℕ} (z : Word m a × Word m b) (y : Word m c × Word m d)
    (h : b < d) : read F z (new F y) = 0 :=
  mix_low F 0 y.2.val y.1.val z.1.val z.2.val (by simpa using h)

variable (L R : ι → ℕ)

private theorem old_prod (x : Inputs L R m) :
    ∏ i, old F (x i) = old F (extend L R x none) := by
  unfold old
  rw [mix_prod, sum_const_zero]
  rfl

private theorem new_prod (x : Inputs L R m) :
    ∏ i, new F (x i) = new F (extend L R x none) := by
  unfold new
  rw [mix_prod, sum_const_zero]
  rfl

variable [DecidableEq ι]

private theorem expand_prod (x : Inputs L R m) :
    old F (extend L R x none) =
      ∑ t : Slot L, ∑ y : Inputs (left R t) (right t) m,
        (∏ i, changeVar F (x i) (t i) (y i)) • new F (extend (left R t) (right t) y none) := by
  rw [← old_prod]
  simp_rw [changeVar_spec]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  change Slot L at t
  change Inputs (left R t) (right t) m at y
  erw [← new_prod (left R t) (right t) y]
  simp only [Algebra.smul_def, prod_mul_distrib, map_prod]
  rfl

private def maps (t : Slot L) : Raw.Local (double m (left R t) (right t) F) (double m L R F)
  | none, x, y => read F x (new F y)
  | some i, x, y => changeVar F x (t i) y

private theorem apply_maps (t : Slot L) (x : ∀ s, Both L R m s) :
    (double m (left R t) (right t) F).applyLocal (maps L R t) x =
      ∑ y : Inputs (left R t) (right t) m,
        (∏ i, changeVar F (x (some i)) (t i) (y i)) *
          read F (x none) (new F (extend (left R t) (right t) y none)) := by
  unfold Raw.applyLocal
  refine sum_congr rfl fun y _ => ?_
  change Inputs (left R t) (right t) m at y
  change (∏ s, ∑ z : Both (left R t) (right t) m s,
    maps L R t s (x s) z * if extend (left R t) (right t) y s = z then 1 else 0) = _
  have hs s : (∑ z : Both (left R t) (right t) m s,
      maps (F := F) L R t s (x s) z * if extend (left R t) (right t) y s = z then 1 else 0) =
      maps L R t s (x s) (extend (left R t) (right t) y s) := by
    rw [Fintype.sum_eq_single (extend (left R t) (right t) y s)]
    · simp
    · intro z hz
      simp [hz.symm]
  simp_rw [hs]
  rw [Fintype.prod_option, mul_comm]
  rfl

private def sectors := (univ : Finset (Slot L)).filter (fun t => ∑ i, right t i ≤ ∑ i, R i)

private theorem redistribution :
    Tensor.ofRaw (double m L R F) ≤
      ∑ t ∈ sectors L R, Tensor.ofRaw (double m (left R t) (right t) F) := by
  refine (Raw.restriction_sum_iff _ _ _).mpr ⟨maps L R, fun x => ?_⟩
  change (∀ s, Both L R m s) at x
  have hfull : (double m L R F).coeff x =
      ∑ t : Slot L, (double m (left R t) (right t) F).applyLocal (maps L R t) x := by
    rw [double_coeff, ← read_old, expand_prod L R]
    simp only [map_sum, map_smul, smul_eq_mul, apply_maps]
  rw [hfull]
  symm
  apply sum_subset (subset_univ _)
  intro t _ ht
  have he : (∑ i, R i) < ∑ i, right t i := by simpa [sectors] using ht
  rw [apply_maps]
  apply sum_eq_zero
  intro y _
  exact mul_eq_zero_of_right _ (read_new _ _ he)

private theorem card_sectors :
    (sectors L R).card ≤ (1 + ∑ i, (L i + R i)) ^ Fintype.card ι := by
  calc
    _ ≤ Fintype.card (Slot L) := card_le_univ _
    _ = ∏ i, (L i + 1) := by simp [Slot, Fintype.card_pi]
    _ ≤ ∏ _i : ι, (1 + ∑ i, (L i + R i)) := by
      apply prod_le_prod
      intro i hi
      have h := single_le_sum (f := fun i => L i + R i) (fun _ _ => Nat.zero_le _) hi
      omega
    _ = _ := by simp

theorem sector (s : Finset ι) (hs : ∀ i ∈ s, L i = 0)
    (f : Tensor F (Option ι) →+* NNReal) (hf : Monotone f) :
    ∃ U V : ι → ℕ, U + V = L + R ∧ (∀ i ∈ s, V i = 0) ∧ (∑ i, V i) ≤ ∑ i, R i ∧
      f (simplex F m L) * f (simplex F m R) ≤
        ((1 + ∑ i, (L i + R i) : ℕ) : NNReal) ^ Fintype.card ι *
          f (simplex F m U) * f (simplex F m V) := by
  have he : (sectors L R).Nonempty := ⟨fun _ => 0, by simp [sectors, right]⟩
  let g (t : Slot L) := f (Tensor.ofRaw (double m (left R t) (right t) F))
  obtain ⟨t, ht, hmax⟩ := exists_max_image (sectors L R) g he
  refine ⟨left R t, right t, ?_, ?_, (mem_filter.mp ht).2, ?_⟩
  · funext i
    simp only [Pi.add_apply, left, right]
    have := (t i).isLt
    omega
  · intro i hi
    have := (t i).isLt
    have := hs i hi
    unfold right
    omega
  rw [mul_assoc, ← map_mul, ← map_mul, ← double_eq, ← double_eq]
  calc
    _ ≤ ∑ u ∈ sectors L R, g u := by
      rw [← map_sum]
      exact hf (redistribution L R)
    _ ≤ (sectors L R).card * g t := by
      simpa using sum_le_sum (fun u hu => hmax u hu)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_sectors L R) (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Spectral

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {X : Type*} [PseudoMetricSpace X]

def sites (o : X) (x : ι → X) : Option ι → X := fun i => i.elim o x

def H (A : MatrixExponent.Prices.Atlas K X) (o : X) (x : ι → X) (m : ℕ) (L : ι → ℕ) : ℝ :=
  Real.log 2 * A.price (sites o x) (simplex K m L)

theorem monotone_price [Nontrivial ι] (A : MatrixExponent.Prices.Atlas K X) (x : ι → X) :
    Monotone (A.price x) := by
  obtain ⟨_, d, hd, f, hf, he⟩ := A.valid x
  rw [he]
  intro B T h
  by_cases hb : B = 0
  · simpa [hb, Tensor.values] using Tensor.values_nonneg hd.1 hf T
  unfold Tensor.values
  apply mul_le_mul_of_nonneg_left _ hd.1
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  exact Real.log_le_log (zero_lt_one.trans_le (Tensor.value_one_le hf hb)) (hf h)

theorem H_chord (A : MatrixExponent.Prices.Atlas K X) (o : X) (x y z : ι → X) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : ∀ i, Dist.dist (x i) (z i) = t * Dist.dist (x i) (y i))
    (h₂ : ∀ i, Dist.dist (z i) (y i) = (1 - t) * Dist.dist (x i) (y i)) (m : ℕ) (L : ι → ℕ) :
    H A o z m L ≤ (1 - t) * H A o x m L + t * H A o y m L := by
  have h := A.chord (x := sites o x) (y := sites o y) (z := sites o z) ht ht'
    (by rintro (_|i); · simp [sites]
        exact h₁ i)
    (by rintro (_|i); · simp [sites]
        exact h₂ i) (simplex K m L)
  unfold H
  linarith only [mul_le_mul_of_nonneg_left h (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Spectral Finset

variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (m : ℕ) (L : ι → ℕ) (f : ι → Option κ)

def route (s : Option ι) := s.elim none f

def gather {G : Type*} [AddCommMonoid G] (g : ι → G) (s : Option κ) : G :=
  ∑ i, if f i = s then g i else 0

def merged (j : κ) := gather f L (some j)

omit [DecidableEq ι] in
private theorem gather_all {G : Type*} [AddCommMonoid G] (g : ι → G) :
    gather f g none + ∑ j, gather f g (some j) = ∑ i, g i := by
  rw [← Fintype.sum_option]
  unfold gather
  rw [sum_comm]
  simp

private abbrev Tuple (m : ℕ) (L : ι → ℕ) := ∀ s, leg m L s

private def total {m : ℕ} (v : Fin m → ℕ) : ℕ := ∑ i, v i

omit [DecidableEq ι] in
private theorem total_sum (g : ι → Fin m → ℕ) : total (∑ i, g i) = ∑ i, total (g i) := by
  simp only [total, Finset.sum_apply]
  exact sum_comm

private def collect (x : Tuple m L) : Tuple m (merged L f) := by
  let y j := gather f (fun i => (x (some i)).val) (some j)
  have hy j : total (y j) ≤ merged L f j := by
    unfold y merged gather
    rw [total_sum]
    refine sum_le_sum fun i _ => ?_
    split
    · exact (x (some i)).property
    · simp [total]
  exact fun s => match s with
    | some j => ⟨y j, hy j⟩
    | none => ⟨∑ j, y j, (total_sum _ _).le.trans (sum_le_sum (fun j _ => hy j))⟩

private abbrev Bundle (s : Option κ) := ∀ t : Raw.Fiber (route f) s, leg m L t

private def localSum (s : Option κ) (x : Bundle m L f s) : Fin m → ℕ :=
  ∑ i, if h : f i = s then (x ⟨some i, h⟩).val else 0

private def unbundle (x : ∀ s, Bundle m L f s) : Tuple m L := fun t => x (route f t) ⟨t, rfl⟩

omit [DecidableEq ι] [Fintype κ] in
private theorem localSum_eq (x : ∀ s, Bundle m L f s) (s : Option κ) :
    localSum m L f s (x s) = gather f (fun i => (unbundle m L f x (some i)).val) s := by
  unfold localSum gather
  refine sum_congr rfl fun i _ => ?_
  by_cases he : f i = s
  · subst s
    simp only [↓reduceDIte, ↓reduceIte]
    rfl
  · simp only [he, ↓reduceDIte, ↓reduceIte]

private def fits : (s : Option κ) → Bundle m L f s → leg m (merged L f) s → Prop
  | some j, x, y => y.val = localSum m L f (some j) x
  | none, x, y => localSum m L f none x + y.val = (x ⟨none, rfl⟩).val

omit [DecidableEq ι] in
private theorem valid (x : ∀ s, Bundle m L f s) (y : Tuple m (merged L f)) :
    ((∀ s, fits m L f s (x s) (y s)) ∧ ∑ j, (y (some j)).val = (y none).val) ↔
      y = collect m L f (unbundle m L f x) ∧
        ∑ i, (unbundle m L f x (some i)).val = (unbundle m L f x none).val := by
  let Y := collect m L f (unbundle m L f x)
  have he (j) : (Y (some j)).val = localSum m L f (some j) (x (some j)) :=
    (localSum_eq m L f x _).symm
  have hy : ∑ j, (Y (some j)).val = (Y none).val := rfl
  have hh : localSum m L f none (x none) + (Y none).val =
      ∑ i, (unbundle m L f x (some i)).val := by
    rw [localSum_eq]
    exact gather_all _ _
  constructor
  · rintro ⟨h, hs⟩
    have h' (j) : y (some j) = Y (some j) := Subtype.ext ((h (some j)).trans (he j).symm)
    have hz : y none = Y none := Subtype.ext (by simpa only [h', hy] using hs.symm)
    refine ⟨funext fun s => ?_, hh.symm.trans ?_⟩
    · cases s with
      | none => exact hz
      | some j => exact h' j
    · rw [← hz]
      exact h none
  · rintro ⟨rfl, h⟩
    exact ⟨fun s => match s with | none => hh.trans h | some j => he j, hy⟩

theorem simplex_merge : Tensor.place (route f) (simplex K m L) ≤ simplex K m (merged L f) := by
  classical
  let A := Raw.ofTable (leg m (merged L f)) (entry K m (merged L f))
  let B := (Raw.ofTable (leg m L) (entry K m L)).group (route f)
  let Q s (x : Bundle m L f s) (y : leg m (merged L f) s) : K := if fits m L f s x y then 1 else 0
  apply (Raw.restricts_iff A B).mpr
  refine ⟨Q, fun x => ?_⟩
  change (∀ s, Bundle m L f s) at x
  have hA (y : Tuple m (merged L f)) : A.coeff y = entry K m (merged L f) y := Raw.coeff_ofTable _ _ y
  have hB : B.coeff x = entry K m L (unbundle m L f x) :=
    (Raw.coeff_group _ _ _).trans (Raw.coeff_ofTable _ _ _)
  rw [hB]
  change _ = ∑ y : Tuple m (merged L f), (∏ s, Q s (x s) (y s)) * A.coeff y
  simp only [Q, hA, entry, Fintype.prod_ite_zero, prod_const_one, ite_mul, one_mul,
    zero_mul, ← ite_and, valid m L f x]
  simp only [ite_and, Fintype.sum_ite_eq']

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Spectral Finset

variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (m : ℕ) (L : ι → ℕ) (e : ι ↪ κ)

private theorem deg_zero {d : ℕ} (x : Deg m d) (hd : d = 0) : x.val = 0 := by
  funext i
  have := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans x.property
  change x.val i = 0
  omega

theorem simplex_embed :
    Tensor.place (route (some ∘ e)) (simplex K m L) = simplex K m (merged L (some ∘ e)) := by
  classical
  let M := merged L (some ∘ e)
  let f := route (some ∘ e)
  have hm (s) : Profile.length M (f s) = Profile.length L s := by
    cases s with
    | none =>
      simp only [f, route, Option.elim_none, Profile.length, M, merged, gather]
      rw [sum_comm]
      simp
    | some i => simp [f, route, Profile.length, M, merged, gather, e.injective.eq_iff]
  apply le_antisymm (simplex_merge m L _)
  let A := (Raw.ofTable (leg m L) (entry K m L)).group f
  let lift (t : Option κ) (x : leg m M t) : A.leg t := fun s =>
    ⟨x.val, x.property.trans_eq (by rw [← hm s.val, s.property])⟩
  refine Raw.Restricts.pullback lift fun x => ?_
  change (∀ s, leg m M s) at x
  have hzero {j} (hj : j ∉ univ.map e) : (x (some j)).val = 0 := by
    apply deg_zero
    have hne (i) : e i ≠ j := fun h => hj (mem_map.mpr ⟨i, mem_univ _, h⟩)
    simp [Profile.length, M, merged, gather, hne]
  have he : ∑ j, (x (some j)).val = ∑ i, (x (some (e i))).val := by
    rw [← sum_map univ e (fun j => (x (some j)).val)]
    exact (sum_subset (subset_univ _) (fun _ _ hj => hzero hj)).symm
  erw [Raw.coeff_ofTable, Raw.coeff_group, Raw.coeff_ofTable]
  change (if ∑ j, (x (some j)).val = (x none).val then (1 : K) else 0) =
    if ∑ i, (x (some (e i))).val = (x none).val then 1 else 0
  rw [he]

variable {X : Type*} [PseudoMetricSpace X] (A : MatrixExponent.Prices.Atlas K X) (o : X)

private theorem embedded_H (x : κ → X) :
    H A o x m (merged L (some ∘ e)) = H A o (x ∘ e) m L := by
  have hv : sites o (x ∘ e) = sites o x ∘ route (some ∘ e) := by
    funext s
    cases s <;> rfl
  rw [H, H, hv, A.place, Function.comp_apply, simplex_embed]

theorem left_H (x : ι → X) (y : κ → X) :
    H A o (Sum.elim x y) m (Sum.elim L 0) = H A o x m L := by
  let e : ι ↪ ι ⊕ κ := ⟨Sum.inl, Sum.inl_injective⟩
  have he : merged L (some ∘ e) = Sum.elim L 0 := by
    funext s
    rcases s with i | j <;> simp [merged, gather, e]
  rw [← he, embedded_H]
  rfl

theorem right_H (x : κ → X) (y : ι → X) :
    H A o (Sum.elim x y) m (Sum.elim 0 L) = H A o y m L := by
  let e : ι ↪ κ ⊕ ι := ⟨Sum.inr, Sum.inr_injective⟩
  have he : merged L (some ∘ e) = Sum.elim (0 : κ → ℕ) L := by
    funext s
    rcases s with i | j <;> simp [merged, gather, e]
  rw [← he, embedded_H]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Spectral Finset

variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Type*} [PseudoMetricSpace X] (A : MatrixExponent.Prices.Atlas K X) (o : X)

omit [DecidableEq ι] in
private theorem merged_cost (L : ι → ℕ) (r : ι → Option κ) (f : κ → ℝ) :
    ∑ j, f j * merged L r j = ∑ i, (r i).elim 0 f * L i := by
  simp only [merged, gather, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases r i <;> simp

private theorem merge_price [Nonempty κ] (x : κ → X) (m : ℕ) (L : ι → ℕ) (r : ι → Option κ) :
    H A o (fun i => (r i).elim o x) m L ≤ H A o x m (merged L r) := by
  have he : sites o (fun i => (r i).elim o x) = sites o x ∘ route r := by
    funext s
    cases s <;> rfl
  unfold H
  rw [he, A.place, Function.comp_apply]
  exact mul_le_mul_of_nonneg_left (monotone_price A _ (simplex_merge m L r))
    (Real.log_pos (by norm_num)).le

private theorem round_sites (x y : ι → X) (f g t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (h₁ : ∀ i, Dist.dist o (y i) = t i * Dist.dist o (x i))
    (h₂ : ∀ i, Dist.dist (y i) (x i) = (1 - t i) * Dist.dist o (x i))
    (hg : ∀ i, t i * f i ≤ g i) (m : ℕ) (L : ι → ℕ) :
    ∃ b : ι → Bool, H A o y m L - ∑ i, g i * L i ≤
      H A o (fun i => if b i then x i else o) m L - ∑ i, (if b i then f i else 0) * L i := by
  let p (b : ι → Option Bool) i := (b i).elim (y i) (fun a => if a then x i else o)
  let c (b : ι → Option Bool) i := (b i).elim (g i) (fun a => if a then f i else 0)
  let V b := H A o (p b) m L - ∑ i, c b i * L i
  have step (b : ι → Option Bool) i (hi : b i = none) :
      ∃ a : Bool, V b ≤ V (Function.update b i (some a)) := by
    let l := Function.update b i (some false)
    let r := Function.update b i (some true)
    have hl j : Dist.dist (p l j) (p b j) = t i * Dist.dist (p l j) (p r j) := by
      by_cases h : j = i
      · subst j; simpa [p, l, r, hi] using h₁ i
      · simp [p, l, r, h]
    have hr j : Dist.dist (p b j) (p r j) = (1 - t i) * Dist.dist (p l j) (p r j) := by
      by_cases h : j = i
      · subst j; simpa [p, l, r, hi] using h₂ i
      · simp [p, l, r, h]
    have hc j : (1 - t i) * c l j + t i * c r j ≤ c b j := by
      by_cases h : j = i
      · subst j; simpa [c, l, r, hi] using hg i
      · simp only [c, l, r, Function.update_of_ne h]
        exact le_of_eq (by ring)
    have hcost : (1 - t i) * (∑ j, c l j * L j) + t i * (∑ j, c r j * L j) ≤ ∑ j, c b j * L j := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro j _
      rw [← mul_assoc, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (hc j) (by positivity)
    have he : V b ≤ (1 - t i) * V l + t i * V r := by
      unfold V
      linarith only [H_chord A o _ _ _ (ht i) (ht' i) hl hr m L, hcost]
    rcases le_total (V l) (V r) with h | h
    · exact ⟨true, he.trans (by linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (ht' i))])⟩
    · exact ⟨false, he.trans (by linarith [mul_le_mul_of_nonneg_left h (ht i)])⟩
  have aux (s : Finset ι) : ∃ b : ι → Option Bool,
      (∀ i, b i = none ↔ i ∉ s) ∧ V (fun _ => none) ≤ V b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => none, by simp, le_rfl⟩
    | insert i s hi ih =>
      obtain ⟨b, hb, h⟩ := ih
      obtain ⟨a, ha⟩ := step b i ((hb i).mpr hi)
      refine ⟨_, fun j => ?_, h.trans ha⟩
      by_cases he : j = i <;> simp [he, hb]
  obtain ⟨b, hb, h⟩ := aux univ
  have he : ∀ i, ∃ a, b i = some a := by
    intro i
    have : b i ≠ none := by simp [hb]
    cases h' : b i <;> simp_all
  choose a ha using he
  refine ⟨a, ?_⟩
  have hba : b = fun i => some (a i) := funext ha
  rw [hba] at h
  exact h

theorem contract [Nonempty ι] (x y : ι → X) (f g t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (h₁ : ∀ i, Dist.dist o (y i) = t i * Dist.dist o (x i))
    (h₂ : ∀ i, Dist.dist (y i) (x i) = (1 - t i) * Dist.dist o (x i))
    (hg : ∀ i, t i * f i ≤ g i) (m : ℕ) (L : ι ⊕ ι → ℕ) :
    ∃ R, H A o (Sum.elim x y) m L - ∑ i, Sum.elim f g i * L i ≤ H A o x m R - ∑ i, f i * R i := by
  let a : ι ⊕ ι → ι := Sum.elim id id
  obtain ⟨b, hb⟩ := round_sites A o (x ∘ a) (Sum.elim x y) (f ∘ a) (Sum.elim f g)
    (Sum.elim (fun _ => 1) t) (by rintro (i|i) <;> simp [ht]) (by rintro (i|i) <;> simp [ht'])
    (by rintro (i|i) <;> simp [a, h₁]) (by rintro (i|i) <;> simp [a, h₂])
    (by rintro (i|i) <;> simp [a, hg]) m L
  let r i := if b i then some (a i) else none
  have he : (fun i => if b i then (x ∘ a) i else o) = fun i => (r i).elim o x := by
    funext i
    simp only [r]
    split <;> rfl
  have he' i : (if b i then (f ∘ a) i else 0) = (r i).elim 0 f := by
    simp only [r]
    split <;> rfl
  refine ⟨merged L r, hb.trans ?_⟩
  simp only [he, he', merged_cost]
  exact sub_le_sub_right (merge_price A o x m L r) _

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end
end

section

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent

structure ClosedField where
  carrier : Type
  [field : Field carrier]
  [closed : IsAlgClosed carrier]

instance proofInstance067_1 : ProjectionType (@ClosedField.field) := @ClosedField.field
instance proofInstance067_2 : ProjectionType (@ClosedField.closed) := @ClosedField.closed

instance : Nonempty ClosedField := ⟨⟨AlgebraicClosure ℚ⟩⟩

def Rectangle.DiscreteBound (F : Type*) [Field F] : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C →
    Rectangle.exponent F ((A : ℝ) * B) ((A : ℝ) * C) ((B : ℝ) * C) ≤ ((A : ℝ) + B + C) ^ 2 / 4

structure Fulfills (F : Type) [Field F] : Prop where
  discrete : Rectangle.DiscreteBound F
  density : Rectangle.DensityBound F
  cells : Rectangle.CellBound F
  binary : Rectangle.Profile.BinaryLaw F
  degrees : Rectangle.Sparse.DegreeBound F

def candidate : ClosedField :=
  Classical.epsilon (fun k : ClosedField => ¬ Fulfills k.carrier)

abbrev Coeff := candidate.carrier

theorem closed_laws (h : Fulfills Coeff) (K : Type) [Field K] [IsAlgClosed K] :
    Fulfills K := by
  by_contra bad
  have ex : ∃ k : ClosedField, ¬ Fulfills k.carrier := ⟨⟨K⟩, bad⟩
  exact Classical.epsilon_spec ex h

theorem exists_nonzero_nodes {F : Type*} [Field F] [Infinite F] (n : ℕ) :
    ∃ nodes : Fin n → F, Function.Injective nodes ∧ ∀ i, nodes i ≠ 0 := by
  let e : Fin n ↪ ({0}ᶜ : Set F) :=
    Fin.valEmbedding.trans ((Set.finite_singleton (0 : F)).infinite_compl.natEmbedding _)
  exact ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun i => (e i).property⟩

end OAI.LinearAlgebra.MatrixExponent

namespace OAI.LinearAlgebra.MatrixExponent.Upper
open OAI.MatrixMultiplication.Foundation

def matrixTensor (a b c : ℕ) :
    Tensor Coeff (Fin a × Fin b) (Fin b × Fin c) (Fin c × Fin a) :=
  Tensor.matrixCoefficients (Fin a) (Fin b) (Fin c)

end OAI.LinearAlgebra.MatrixExponent.Upper
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Fourier

theorem exists_weights {M : ℕ} (hM : 0 < M) :
    ∃ (ζ : Coeff) (w : Fin (5 * M) → Coeff), ζ ≠ 0 ∧
      ∀ e : ℤ, -(3 * (M : ℤ)) < e → e < 3 * (M : ℤ) →
        (∑ r : Fin (5 * M), w r * ζ ^ ((r : ℤ) * e)) = if e = 0 then 1 else 0 := by
  obtain ⟨L, hlow, hhigh, hL⟩ :
      ∃ L : ℕ, 3 * M ≤ L ∧ L ≤ 5 * M ∧ (L : Coeff) ≠ 0 := by
    by_cases h : ((5 * M : ℕ) : Coeff) = 0
    · refine ⟨5 * M - 1, by omega, by omega, ?_⟩
      rw [Nat.cast_sub (by omega), h, Nat.cast_one, zero_sub]
      exact neg_ne_zero.mpr one_ne_zero
    · exact ⟨5 * M, by omega, le_rfl, h⟩
  have : NeZero (L : Coeff) := ⟨hL⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Coeff L
  let w (r : ℕ) : Coeff := if r < L then (L : Coeff)⁻¹ else 0
  refine ⟨ζ, fun r => w r, hζ.ne_zero (by omega), ?_⟩
  intro e he he'
  have hs : (∑ r : Fin (5 * M), w r * ζ ^ ((r : ℤ) * e)) =
      (L : Coeff)⁻¹ * ∑ r ∈ Finset.range L, (ζ ^ e) ^ r := by
    simp_rw [zpow_mul', zpow_natCast]
    rw [← Finset.sum_range (fun r => w r * (ζ ^ e) ^ r), Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_mono hhigh) (by
      intro r _ hr
      simp [w, Finset.mem_range.not.mp hr])]
    apply Finset.sum_congr rfl
    intro r hr
    simp [w, Finset.mem_range.mp hr]
  rw [hs]
  by_cases he0 : e = 0
  · simp [he0, hL]
  · have hne : ζ ^ e ≠ 1 := by
      intro h
      exact he0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((hζ.zpow_eq_one_iff_dvd e).mp h)
        (by omega))
    have hperiod : (ζ ^ e) ^ L = 1 := by
      rw [← zpow_natCast, ← zpow_mul, hζ.zpow_eq_one_iff_dvd]
      exact dvd_mul_left _ _
    rw [geom_sum_eq hne, hperiod]
    simp [he0]

end OAI.LinearAlgebra.MatrixExponent.Fourier
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum.Separation

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper.Separation

variable {X Y Z : Type*}

def shared {M : ℕ} (A : Fin M → Tensor Coeff X Y Z) :
    Tensor Coeff X (Fin M × Y) (Fin M × Z) :=
  fun x y z => if y.1 = z.1 then A y.1 x y.2 z.2 else 0

def dotPairingX (U : Type*) [DecidableEq U] : Tensor Coeff Unit U U :=
  fun _ u v => if u = v then 1 else 0

def separated {M : ℕ} (A : Fin M → Tensor Coeff X Y Z) :
    Tensor Coeff (Fin M × (X × Unit)) (Fin M × (Y × Fin M))
      (Fin M × (Z × Fin M)) :=
  Tensor.directSum (fun h => Tensor.product (A h) (dotPairingX (Fin M)))

def phase {M : ℕ} (h g u v : Fin M) : ℤ :=
  (u : ℤ) - (v : ℤ) + 2 * ((g : ℤ) - (h : ℤ))

def copyLocal {L : ℕ} {S T : Type*} [DecidableEq S]
    (f : T → S) (a : T → Fin L → Coeff) : T → (Fin L × S) → Coeff :=
  fun t s => if s.2 = f t then a t s.1 else 0

section CopyCalculation

variable {L : ℕ} {X' Y' Z' : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem restrict_copies (T : Tensor Coeff X Y Z)
    (fx : X' → X) (fy : Y' → Y) (fz : Z' → Z)
    (a : X' → Fin L → Coeff) (b : Y' → Fin L → Coeff) (c : Z' → Fin L → Coeff) :
    Tensor.restrict (copyLocal fx a) (copyLocal fy b) (copyLocal fz c)
      (Tensor.directSum (fun _ : Fin L => T)) =
      fun x y z => (∑ r, a x r * b y r * c z r) * T (fx x) (fy y) (fz z) := by
  funext x y z
  simp [Tensor.restrict, Tensor.directSum, copyLocal, Fintype.sum_prod_type,
    ite_and, ite_mul, mul_ite, ← Finset.sum_mul]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in

theorem restrict_scaled (T : Tensor Coeff X Y Z)
    (a : X' → X → Coeff) (b : Y' → Y → Coeff) (c : Z' → Z → Coeff)
    (u : X' → Coeff) (v : Y' → Coeff) (w : Z' → Coeff) :
    Tensor.restrict (fun x i => u x * a x i)
      (fun y j => v y * b y j) (fun z k => w z * c z k) T =
      fun x y z => u x * v y * w z * Tensor.restrict a b c T x y z := by
  funext x y z
  simp only [Tensor.restrict, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

end CopyCalculation

section Projection

variable {M : ℕ}
variable [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def fourierX (ζ : Coeff) :
    (Fin M × (X × Unit)) → (Fin (5 * M) × X) → Coeff :=
  copyLocal (fun x => x.2.1)
    (fun x r => ζ ^ ((r : ℤ) * (2 * (x.1 : ℤ))))

def fourierY (ζ : Coeff) :
    (Fin M × (Y × Fin M)) → (Fin (5 * M) × (Fin M × Y)) → Coeff :=
  copyLocal (fun y => (y.1, y.2.1))
    (fun y r => ζ ^ ((r : ℤ) * ((y.2.2 : ℤ) - (y.1 : ℤ))))

def fourierZ (ζ : Coeff) (w : Fin (5 * M) → Coeff) :
    (Fin M × (Z × Fin M)) → (Fin (5 * M) × (Fin M × Z)) → Coeff :=
  copyLocal (fun z => (z.1, z.2.1))
    (fun z r => w r *
      ζ ^ ((r : ℤ) * (-(z.2.2 : ℤ) - (z.1 : ℤ))))

def projected (A : Fin M → Tensor Coeff X Y Z) :
    Tensor Coeff (Fin M × (X × Unit)) (Fin M × (Y × Fin M))
      (Fin M × (Z × Fin M)) :=
  fun x y z => if y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0
    then A y.1 x.2.1 y.2.1 z.2.1 else 0

theorem fourier_restrict (A : Fin M → Tensor Coeff X Y Z)
    (ζ : Coeff) (w : Fin (5 * M) → Coeff) (hζ : ζ ≠ 0)
    (haverage : ∀ e : ℤ, -(3 * (M : ℤ)) < e → e < 3 * (M : ℤ) →
      (∑ r : Fin (5 * M), w r * ζ ^ ((r : ℤ) * e)) = if e = 0 then 1 else 0) :
    Tensor.restrict (fourierX ζ) (fourierY ζ) (fourierZ ζ w)
      (Tensor.directSum (fun _ : Fin (5 * M) => shared A)) = projected A := by
  classical
  rw [fourierX, fourierY, fourierZ, restrict_copies]
  funext x y z
  by_cases hyz : y.1 = z.1
  · have hphase : (∑ r : Fin (5 * M),
        ζ ^ ((r : ℤ) * (2 * (x.1 : ℤ))) *
          ζ ^ ((r : ℤ) * ((y.2.2 : ℤ) - (y.1 : ℤ))) *
          (w r *
            ζ ^ ((r : ℤ) * (-(z.2.2 : ℤ) - (z.1 : ℤ))))) =
        if phase y.1 x.1 y.2.2 z.2.2 = 0 then 1 else 0 := by
      calc
        _ = ∑ r : Fin (5 * M), w r * ζ ^ ((r : ℤ) * phase y.1 x.1 y.2.2 z.2.2) := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [← hyz]
          calc
            _ = w r *
                ((ζ ^ ((r : ℤ) * (2 * (x.1 : ℤ))) *
                  ζ ^ ((r : ℤ) * ((y.2.2 : ℤ) - (y.1 : ℤ)))) *
                  ζ ^ ((r : ℤ) * (-(z.2.2 : ℤ) - (y.1 : ℤ)))) := by ring
            _ = _ := by
              rw [← zpow_add₀ hζ, ← zpow_add₀ hζ]
              congr 2
              dsimp [phase]
              ring
        _ = _ := by
          apply haverage <;> unfold phase <;> omega
    rw [hphase]
    simp [shared, projected, hyz, ite_mul]
  · simp [shared, projected, hyz]

end Projection

section Polynomial

variable {M : ℕ}

def squareDegree (h g : Fin M) : ℕ :=
  squareExponent g h

def separationPolynomial (A : Fin M → Tensor Coeff X Y Z) :
    Tensor (Polynomial Coeff) (Fin M × (X × Unit)) (Fin M × (Y × Fin M))
      (Fin M × (Z × Fin M)) :=
  fun x y z => if y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0
    then Polynomial.monomial (squareDegree y.1 x.1) (A y.1 x.2.1 y.2.1 z.2.1)
    else 0

theorem squareDegree_eq_zero_iff (h g : Fin M) : squareDegree h g = 0 ↔ g = h := by
  exact squareExponent_eq_zero_iff g h

theorem separationPolynomial_constant (A : Fin M → Tensor Coeff X Y Z) :
    (fun x y z => (separationPolynomial A x y z).coeff 0) = separated A := by
  funext x y z
  by_cases hxy : x.1 = y.1
  · by_cases hyz : y.1 = z.1
    · by_cases huv : y.2.2 = z.2.2
      · simp [separationPolynomial, separated, Tensor.directSum, Tensor.product,
          dotPairingX, phase, squareDegree, squareExponent, hxy, hyz, huv]
      · have hp : phase y.1 x.1 y.2.2 z.2.2 ≠ 0 := by
          intro hp
          have heq : (y.2.2 : ℤ) = (z.2.2 : ℤ) := by
            simpa [phase, hxy, sub_eq_zero] using hp
          exact huv (Fin.ext (by exact_mod_cast heq))
        have hsupport : ¬(y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0) :=
          fun h => hp h.2
        simp only [separationPolynomial, ite_eq_right hsupport]
        simp [separated, Tensor.directSum, Tensor.product, dotPairingX, hxy, hyz, huv]
    · have hxz : x.1 ≠ z.1 := by simpa [hxy] using hyz
      simp [separationPolynomial, separated, Tensor.directSum, hyz, hxz]
  · have hdegree : squareDegree y.1 x.1 ≠ 0 := by
      exact fun h => hxy ((squareDegree_eq_zero_iff y.1 x.1).mp h)
    by_cases hs : y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0
    · simp only [separationPolynomial, ite_eq_left hs]
      simp [separated, Tensor.directSum, hxy,
        Polynomial.coeff_monomial, hdegree]
    · simp [separationPolynomial, hs, separated, Tensor.directSum, hxy]

theorem separationPolynomial_degree (A : Fin M → Tensor Coeff X Y Z)
    (x : Fin M × (X × Unit)) (y : Fin M × (Y × Fin M))
    (z : Fin M × (Z × Fin M)) :
    (separationPolynomial A x y z).degree ≤ ((M - 1) ^ 2 : ℕ) := by
  apply Polynomial.degree_le_of_natDegree_le
  unfold separationPolynomial
  split_ifs
  · exact le_trans (Polynomial.natDegree_monomial_le _)
      (squareExponent_le x.1 y.1)
  · simp

def weightX (x : Fin M × (X × Unit)) : ℤ := (x.1 : ℤ) ^ 2

def weightY (y : Fin M × (Y × Fin M)) : ℤ :=
  (y.1 : ℤ) * (y.2.2 : ℤ) - (y.1 : ℤ) ^ 2

def weightZ (z : Fin M × (Z × Fin M)) : ℤ :=
  -(z.1 : ℤ) * (z.2.2 : ℤ)

theorem separationPolynomial_eval (A : Fin M → Tensor Coeff X Y Z)
    (t : Coeff) (ht : t ≠ 0) :
    (fun x y z => (separationPolynomial A x y z).eval t) =
      fun x y z => t ^ weightX x * t ^ weightY y * t ^ weightZ z * projected A x y z := by
  funext x y z
  by_cases hs : y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0
  · have hsum : weightX x + weightY y + weightZ z =
        ((x.1 : ℤ) - (y.1 : ℤ)) ^ 2 := by
      dsimp [weightX, weightY, weightZ]
      rw [← hs.1]
      have hp := hs.2
      dsimp [phase] at hp
      nlinarith
    have hcast : (squareDegree y.1 x.1 : ℤ) = ((x.1 : ℤ) - (y.1 : ℤ)) ^ 2 :=
      Int.toNat_of_nonneg (sq_nonneg _)
    simp only [separationPolynomial, projected, ite_eq_left hs, Polynomial.eval_monomial]
    rw [← zpow_add₀ ht, ← zpow_add₀ ht, hsum, ← hcast, zpow_natCast]
    ring
  · simp [separationPolynomial, projected, hs]

end Polynomial

section Realization

variable {M : ℕ}
variable [Fintype X] [Fintype Y] [Fintype Z]

theorem separationPolynomial_specializes (hM : 0 < M)
    (A : Fin M → Tensor Coeff X Y Z) (t : Coeff) (ht : t ≠ 0) :
    (fun x y z => (separationPolynomial A x y z).eval t) ∈
      LocalTensor.orbit (Tensor.directSum (fun _ : Fin (5 * M) => shared A)) := by
  classical
  obtain ⟨ζ, w, hζ, haverage⟩ := Fourier.exists_weights hM
  refine ⟨(fun x i => t ^ weightX x * fourierX ζ x i),
    (fun y j => t ^ weightY y * fourierY ζ y j),
    (fun z k => t ^ weightZ z * fourierZ ζ w z k), ?_⟩
  rw [restrict_scaled, fourier_restrict A ζ w hζ haverage]
  exact separationPolynomial_eval A t ht

theorem finite_charged_separation (hM : 0 < M)
    (A : Fin M → Tensor Coeff X Y Z) :
    ∃ P : Tensor (Polynomial Coeff) (Fin M × (X × Unit))
        (Fin M × (Y × Fin M)) (Fin M × (Z × Fin M)),
      (∀ x y z, (P x y z).coeff 0 = separated A x y z) ∧
      (∀ x y z, (P x y z).degree ≤ ((M - 1) ^ 2 : ℕ)) ∧
      (∀ t : Coeff, t ≠ 0 → (fun x y z => (P x y z).eval t) ∈
        LocalTensor.orbit (Tensor.directSum (fun _ : Fin (5 * M) => shared A))) := by
  refine ⟨separationPolynomial A, ?_, separationPolynomial_degree A,
    separationPolynomial_specializes hM A⟩
  intro x y z
  exact congrFun (congrFun (congrFun (separationPolynomial_constant A) x) y) z

end Realization

end OAI.LinearAlgebra.MatrixExponent.Upper.Separation
end
end

section
open OAI.LinearAlgebra.MatrixExponent

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper.Separation

section RestrictionAlgebra

variable {X Y Z U V W : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]

theorem restrict_directSum_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → Tensor Coeff X Y Z)
    (a : ι → U → X → Coeff) (b : ι → V → Y → Coeff) (c : ι → W → Z → Coeff) :
    Tensor.restrict (fun u x => a x.1 u x.2)
      (fun v y => b y.1 v y.2) (fun w z => c z.1 w z.2)
      (Tensor.directSum T) =
      fun u v w => ∑ i, Tensor.restrict (a i) (b i) (c i) (T i) u v w := by
  classical
  funext u v w
  simp [Tensor.restrict, Tensor.directSum, Fintype.sum_prod_type,
    ite_and, mul_ite]

theorem restrict_scale_first (T : Tensor Coeff X Y Z)
    (a : U → X → Coeff) (b : V → Y → Coeff) (c : W → Z → Coeff) (s : Coeff) :
    Tensor.restrict (fun u x => s * a u x) b c T =
      fun u v w => s * Tensor.restrict a b c T u v w := by
  funext u v w
  simp only [Tensor.restrict, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  ring

theorem restrict_power (T : Tensor Coeff X Y Z)
    (a : U → X → Coeff) (b : V → Y → Coeff) (c : W → Z → Coeff) (j : ℕ) :
    Tensor.restrict
      (fun u x => ∏ i, a (u i) (x i))
      (fun v y => ∏ i, b (v i) (y i))
      (fun w z => ∏ i, c (w i) (z i)) (Tensor.power T j) =
      Tensor.power (Tensor.restrict a b c T) j := by
  funext u v w
  simp only [Tensor.restrict, Tensor.power, Fintype.prod_sum,
    Finset.prod_mul_distrib]

theorem power_mem_restrictionOrbit {T : Tensor Coeff X Y Z}
    {S : Tensor Coeff U V W} (h : S ∈ LocalTensor.orbit T) (j : ℕ) :
    Tensor.power S j ∈ LocalTensor.orbit (Tensor.power T j) := by
  rcases h with ⟨a, b, c, rfl⟩
  exact ⟨(fun u x => ∏ i, a (u i) (x i)),
    (fun v y => ∏ i, b (v i) (y i)),
    (fun w z => ∏ i, c (w i) (z i)), (restrict_power T a b c j).symm⟩

end RestrictionAlgebra

section Interpolation

variable {X Y Z U V W : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]

theorem polynomial_coeff_mem_restrictionOrbit {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (T : Tensor Coeff X Y Z) (P : Tensor (Polynomial Coeff) U V W)
    (nodes : ι → Coeff) (hinj : Function.Injective nodes)
    (hnonzero : ∀ i, nodes i ≠ 0)
    (heval : ∀ t : Coeff, t ≠ 0 →
      (fun u v w => (P u v w).eval t) ∈ LocalTensor.orbit T)
    (hdegree : ∀ u v w, (P u v w).degree < Fintype.card ι) (d : ℕ) :
    (fun u v w => (P u v w).coeff d) ∈
      LocalTensor.orbit (Tensor.directSum (fun _ : ι => T)) := by
  classical
  have hex : ∀ i : ι, ∃ (a : U → X → Coeff) (b : V → Y → Coeff)
      (c : W → Z → Coeff),
      (fun u v w => (P u v w).eval (nodes i)) = Tensor.restrict a b c T := by
    intro i
    exact heval (nodes i) (hnonzero i)
  choose a b c hrestriction using hex
  let weight : ι → Coeff := fun i => (Lagrange.basis Finset.univ nodes i).coeff d
  refine ⟨(fun u x => weight x.1 * a x.1 u x.2),
    (fun v y => b y.1 v y.2), (fun w z => c z.1 w z.2), ?_⟩
  rw [restrict_directSum_sum (fun _ : ι => T) (fun i u x => weight i * a i u x) b c]
  funext u v w
  rw [Tensor.coeff_eq_sum_eval nodes hinj _ d (hdegree u v w)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [restrict_scale_first]
  have h := congrFun (congrFun (congrFun (hrestriction i) u) v) w
  dsimp [weight]
  rw [h]
  ring

theorem polynomial_power_constant (P : Tensor (Polynomial Coeff) U V W) (j : ℕ) :
    (fun u v w => (Tensor.power P j u v w).coeff 0) =
      Tensor.power (fun u v w => (P u v w).coeff 0) j := by
  funext u v w
  simp only [Tensor.power, Polynomial.coeff_zero_prod]

theorem polynomial_power_eval (P : Tensor (Polynomial Coeff) U V W) (j : ℕ) (t : Coeff) :
    (fun u v w => (Tensor.power P j u v w).eval t) =
      Tensor.power (fun u v w => (P u v w).eval t) j := by
  funext u v w
  simp only [Tensor.power, Polynomial.eval_prod]

theorem polynomial_power_degree (P : Tensor (Polynomial Coeff) U V W) (K j : ℕ)
    (hdegree : ∀ u v w, (P u v w).degree ≤ K)
    (u : Fin j → U) (v : Fin j → V) (w : Fin j → W) :
    (Tensor.power P j u v w).degree ≤ K * j := by
  apply Polynomial.degree_le_of_natDegree_le
  calc
    (Tensor.power P j u v w).natDegree ≤
        ∑ i, (P (u i) (v i) (w i)).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin j, K := by
      apply Finset.sum_le_sum
      intro i hi
      exact Polynomial.natDegree_le_of_degree_le (hdegree (u i) (v i) (w i))
    _ = K * j := by simp [Nat.mul_comm]

theorem polynomial_power_mem_restrictionOrbit
    (T : Tensor Coeff X Y Z) (D : Tensor Coeff U V W)
    (P : Tensor (Polynomial Coeff) U V W) (K : ℕ)
    (hconstant : ∀ u v w, (P u v w).coeff 0 = D u v w)
    (hdegree : ∀ u v w, (P u v w).degree ≤ K)
    (heval : ∀ t : Coeff, t ≠ 0 →
      (fun u v w => (P u v w).eval t) ∈ LocalTensor.orbit T)
    (j : ℕ) :
    Tensor.power D j ∈ LocalTensor.orbit
      (Tensor.directSum (fun _ : Fin (K * j + 1) => Tensor.power T j)) := by
  classical
  obtain ⟨nodes, hinj, hnonzero⟩ := exists_nonzero_nodes (F := Coeff) (K * j + 1)
  have hevalpower : ∀ t : Coeff, t ≠ 0 →
      (fun u v w => (Tensor.power P j u v w).eval t) ∈
        LocalTensor.orbit (Tensor.power T j) := by
    intro t ht
    rw [polynomial_power_eval]
    exact power_mem_restrictionOrbit (heval t ht) j
  have hdegreepower : ∀ u v w, (Tensor.power P j u v w).degree <
      Fintype.card (Fin (K * j + 1)) := by
    intro u v w
    simp only [Fintype.card_fin]
    exact lt_of_le_of_lt (polynomial_power_degree P K j hdegree u v w)
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self (K * j)))
  have h := polynomial_coeff_mem_restrictionOrbit (Tensor.power T j) (Tensor.power P j)
    nodes hinj hnonzero hevalpower hdegreepower 0
  have hD : (fun u v w => (P u v w).coeff 0) = D := by
    funext u v w
    exact hconstant u v w
  rw [polynomial_power_constant, hD] at h
  exact h

end Interpolation

end OAI.LinearAlgebra.MatrixExponent.Upper.Separation
end
end

section
open OAI.LinearAlgebra.MatrixExponent

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper

def polynomialTensor (a b : ℕ) :
    Tensor Coeff (Fin a) (Fin b) (Fin (a + b - 1)) :=
  fun i j k => if i.val + j.val = k.val then 1 else 0

@[simp] theorem polynomialTensor_apply (a b : ℕ)
    (i : Fin a) (j : Fin b) (k : Fin (a + b - 1)) :
    polynomialTensor a b i j k = if i.val + j.val = k.val then 1 else 0 := rfl

theorem polynomialTensor_eq_coeff (a b : ℕ)
    (i : Fin a) (j : Fin b) (k : Fin (a + b - 1)) :
    polynomialTensor a b i j k =
      ((Polynomial.X : Polynomial Coeff) ^ (i.val + j.val)).coeff k.val := by
  simp [polynomialTensor, Polynomial.coeff_X_pow, eq_comm]

theorem polynomialTensor_swap (a b : ℕ)
    (i : Fin a) (j : Fin b) (k : Fin (a + b - 1)) :
    polynomialTensor a b i j k =
      polynomialTensor b a j i (Fin.cast (by omega) k) := by
  simp [polynomialTensor, Nat.add_comm]

theorem polynomialTensor_one_left (b : ℕ)
    (i : Fin 1) (j : Fin b) (k : Fin (1 + b - 1)) :
    polynomialTensor 1 b i j k = if j.val = k.val then 1 else 0 := by
  simp [polynomialTensor]

theorem polynomialTensor_rankAtMost (a b : ℕ) :
    Tensor.RankAtMost (polynomialTensor a b) (a + b - 1) := by
  classical
  obtain ⟨nodes, hnodes, _⟩ := exists_nonzero_nodes (F := Coeff) (a + b - 1)
  refine ⟨(fun t i => nodes t ^ i.val),
    (fun t j => nodes t ^ j.val),
    (fun t k => (Lagrange.basis Finset.univ nodes t).coeff k.val), ?_⟩
  funext i j k
  have hsum : i.val + j.val < a + b - 1 := by
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hdegree : ((Polynomial.X : Polynomial Coeff) ^ (i.val + j.val)).degree <
      Fintype.card (Fin (a + b - 1)) := by
    rw [Polynomial.degree_X_pow, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr hsum
  have hcoeff := Tensor.coeff_eq_sum_eval nodes hnodes
    ((Polynomial.X : Polynomial Coeff) ^ (i.val + j.val)) k.val hdegree
  rw [polynomialTensor_eq_coeff]
  simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Tensor.rankOne, pow_add]
    using hcoeff

end OAI.LinearAlgebra.MatrixExponent.Upper
end
end

section
open OAI.LinearAlgebra.MatrixExponent

noncomputable section

open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper

variable {X Y Z : Type*}

def weightedLimit (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ) : Tensor Coeff X Y Z :=
  fun x y z => if wx x + wy y + wz z = 0 then T x y z else 0

def weightedFamily (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ)
    (t : Coeff) : Tensor Coeff X Y Z :=
  fun x y z => t ^ (wx x + wy y + wz z).toNat * T x y z

theorem weightedFamily_zero (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ)
    (h : ∀ x y z, T x y z ≠ 0 → 0 ≤ wx x + wy y + wz z) :
    weightedFamily T wx wy wz 0 = weightedLimit T wx wy wz := by
  funext x y z
  by_cases hT : T x y z = 0
  · simp [weightedFamily, weightedLimit, hT]
  · have hnonneg := h x y z hT
    by_cases hw : wx x + wy y + wz z = 0
    · simp [weightedFamily, weightedLimit, hw]
    · have hnatne : (wx x + wy y + wz z).toNat ≠ 0 := by
        intro he
        have hc := Int.toNat_of_nonneg hnonneg
        rw [he] at hc
        exact hw hc.symm
      simp [weightedFamily, weightedLimit, hw, zero_pow hnatne]

theorem restrict_diagonal [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : Tensor Coeff X Y Z) (a : X → Coeff) (b : Y → Coeff) (c : Z → Coeff) :
    Tensor.restrict (fun x' x => if x = x' then a x else 0)
      (fun y' y => if y = y' then b y else 0)
      (fun z' z => if z = z' then c z else 0) T =
      fun x y z => a x * b y * c z * T x y z := by
  classical
  funext x y z
  simp [Tensor.restrict, ite_mul, mul_ite]

theorem weightedFamily_mem_restrictionOrbit
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ)
    (h : ∀ x y z, T x y z ≠ 0 → 0 ≤ wx x + wy y + wz z)
    {t : Coeff} (ht : t ≠ 0) :
    weightedFamily T wx wy wz t ∈ LocalTensor.orbit T := by
  classical
  refine ⟨(fun x' x => if x = x' then t ^ wx x else 0),
    (fun y' y => if y = y' then t ^ wy y else 0),
    (fun z' z => if z = z' then t ^ wz z else 0), ?_⟩
  rw [restrict_diagonal]
  funext x y z
  by_cases hT : T x y z = 0
  · simp [weightedFamily, hT]
  · have hnonneg := h x y z hT
    dsimp [weightedFamily]
    rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg,
      zpow_add₀ ht, zpow_add₀ ht]

end OAI.LinearAlgebra.MatrixExponent.Upper
end
end

section
open OAI.LinearAlgebra.MatrixExponent

noncomputable section
open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper

private def delta {ι : Type*} [DecidableEq ι] (i j : ι) : Coeff :=
  if j = i then 1 else 0

def doubledPolynomialTensor (a b : ℕ) :
    Tensor Coeff (Fin (a + 1)) (Fin (b + 2) ⊕ Fin (b + 2))
      (Fin (a + b + 2) ⊕ Fin (a + b + 2))
  | i, Sum.inl j, Sum.inl k => if i.val + j.val = k.val then 1 else 0
  | _, Sum.inl _, Sum.inr _ => 0
  | _, Sum.inr _, Sum.inl _ => 0
  | i, Sum.inr j, Sum.inr k => if i.val + j.val = k.val then 1 else 0

def binaryDotTensor : Tensor Coeff Unit Bool Bool :=
  fun _ y z => if y = z then 1 else 0

def doubleIndexEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ (Fin n × Bool) where
  toFun
    | Sum.inl j => (j, false)
    | Sum.inr j => (j, true)
  invFun
    | (j, false) => Sum.inl j
    | (j, true) => Sum.inr j
  left_inv := by intro j; cases j <;> rfl
  right_inv := by rintro ⟨j, b⟩; cases b <;> rfl

def doubleOutputEquiv (a b : ℕ) :
    (Fin (a + b + 2) ⊕ Fin (a + b + 2)) ≃
      (Fin (a + 1 + (b + 2) - 1) × Bool) :=
  (doubleIndexEquiv (a + b + 2)).trans
    (Equiv.prodCongr (finCongr (by omega)) (Equiv.refl Bool))

theorem doubledPolynomialTensor_product (a b : ℕ) :
    Tensor.pullback (fun i => (i, ())) (doubleIndexEquiv (b + 2))
      (doubleOutputEquiv a b)
      (Tensor.product (polynomialTensor (a + 1) (b + 2)) binaryDotTensor) =
      doubledPolynomialTensor a b := by
  funext i y z
  cases y <;> cases z <;>
    simp [Tensor.pullback, Tensor.product, polynomialTensor, binaryDotTensor,
      doubleIndexEquiv, doubleOutputEquiv, doubledPolynomialTensor]

def determinantInputMap (b : ℕ) :
    (Fin (b + 3) ⊕ Fin (b + 1)) →
      (Fin (b + 2) ⊕ Fin (b + 2)) → Coeff
  | Sum.inl j, v =>
      if h : j.val < b + 2 then
        delta (Sum.inl ⟨j.val, h⟩) v
      else delta (Sum.inr ⟨b + 1, by omega⟩) v
  | Sum.inr j, v =>
      delta (Sum.inr ⟨j.val, by omega⟩) v -
        delta (Sum.inl ⟨j.val + 1, by omega⟩) v

def determinantOutputMap (a b : ℕ) :
    (Fin (a + b + 3) ⊕ Fin (a + b + 1)) →
      (Fin (a + b + 2) ⊕ Fin (a + b + 2)) → Coeff
  | Sum.inl k, Sum.inl j => if j.val = k.val then 1 else 0
  | Sum.inl k, Sum.inr j => if j.val + 1 = k.val then 1 else 0
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr k, Sum.inr j => if j.val = k.val then 1 else 0

def determinantAdaptedTensor (a b : ℕ) :
    Tensor Coeff (Fin (a + 1)) (Fin (b + 3) ⊕ Fin (b + 1))
      (Fin (a + b + 3) ⊕ Fin (a + b + 1))
  | i, Sum.inl j, Sum.inl k => if i.val + j.val = k.val then 1 else 0
  | i, Sum.inl j, Sum.inr k =>
      if j.val = b + 2 ∧ i.val + b + 1 = k.val then 1 else 0
  | _, Sum.inr _, Sum.inl _ => 0
  | i, Sum.inr j, Sum.inr k => if i.val + j.val = k.val then 1 else 0

private theorem doubled_left (a b : ℕ) (i : Fin (a + 1)) (j : Fin (b + 2)) :
    doubledPolynomialTensor a b i (Sum.inl j) =
      delta (Sum.inl (⟨i.val + j.val, by omega⟩ : Fin (a + b + 2))) := by
  funext z
  cases z with
  | inl k => simp [doubledPolynomialTensor, delta, Fin.ext_iff, eq_comm]
  | inr k => simp [doubledPolynomialTensor, delta]

private theorem doubled_right (a b : ℕ) (i : Fin (a + 1)) (j : Fin (b + 2)) :
    doubledPolynomialTensor a b i (Sum.inr j) =
      delta (Sum.inr (⟨i.val + j.val, by omega⟩ : Fin (a + b + 2))) := by
  funext z
  cases z with
  | inl k => simp [doubledPolynomialTensor, delta]
  | inr k => simp [doubledPolynomialTensor, delta, Fin.ext_iff, eq_comm]

private theorem restrict_single_second {X Y Z Y' Z' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : Tensor Coeff X Y Z) (B : Y' → Y → Coeff) (C : Z' → Z → Coeff)
    (x : X) (y : Y') (z : Z') (v : Y)
    (hB : B y = delta v) :
    Tensor.restrict delta B C T x y z = ∑ w, C z w * T x v w := by
  simp [Tensor.restrict, hB, delta, ite_mul, mul_ite]

private theorem restrict_difference_second {X Y Z Y' Z' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : Tensor Coeff X Y Z) (B : Y' → Y → Coeff) (C : Z' → Z → Coeff)
    (x : X) (y : Y') (z : Z') (v w : Y)
    (hB : B y = fun u => delta v u - delta w u) :
    Tensor.restrict delta B C T x y z =
      (∑ u, C z u * T x v u) - ∑ u, C z u * T x w u := by
  simp [Tensor.restrict, hB, delta, ite_mul,
    sub_mul, Finset.sum_sub_distrib]

theorem determinant_basis_change (a b : ℕ) :
    Tensor.restrict delta (determinantInputMap b) (determinantOutputMap a b)
      (doubledPolynomialTensor a b) = determinantAdaptedTensor a b := by
  funext i y z
  cases y with
  | inl j =>
      by_cases hj : j.val < b + 2
      · rw [restrict_single_second (doubledPolynomialTensor a b)
          (determinantInputMap b) (determinantOutputMap a b) i (Sum.inl j) z
          (Sum.inl ⟨j.val, hj⟩) (by funext v; simp [determinantInputMap, hj])]
        rw [doubled_left]
        simp only [delta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        cases z with
        | inl k => rfl
        | inr k => simp [determinantOutputMap, determinantAdaptedTensor,
            show j.val ≠ b + 2 by omega]
      · have hlast : j.val = b + 2 := by omega
        rw [restrict_single_second (doubledPolynomialTensor a b)
          (determinantInputMap b) (determinantOutputMap a b) i (Sum.inl j) z
          (Sum.inr ⟨b + 1, by omega⟩) (by funext v; simp [determinantInputMap, hj])]
        rw [doubled_right]
        simp only [delta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        cases z with
        | inl k =>
            simp [determinantOutputMap, determinantAdaptedTensor, hlast,
              Nat.add_assoc]
        | inr k => simp [determinantOutputMap, determinantAdaptedTensor, hlast,
            Nat.add_assoc]
  | inr j =>
      rw [restrict_difference_second _ _ _ i (Sum.inr j) z
        (Sum.inr ⟨j.val, by omega⟩) (Sum.inl ⟨j.val + 1, by omega⟩) rfl]
      rw [doubled_right, doubled_left]
      simp only [delta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      cases z with
      | inl k => simp [determinantOutputMap, determinantAdaptedTensor, Nat.add_assoc]
      | inr k => simp [determinantOutputMap, determinantAdaptedTensor]

def determinantGradedTensor (a b : ℕ) :
    Tensor Coeff (Fin (a + 1)) (Fin (b + 3) ⊕ Fin (b + 1))
      (Fin (a + b + 3) ⊕ Fin (a + b + 1))
  | i, Sum.inl j, Sum.inl k => if i.val + j.val = k.val then 1 else 0
  | _, Sum.inl _, Sum.inr _ => 0
  | _, Sum.inr _, Sum.inl _ => 0
  | i, Sum.inr j, Sum.inr k => if i.val + j.val = k.val then 1 else 0

theorem determinantGraded_quotient (a b : ℕ) (i : Fin (a + 1))
    (j : Fin (b + 3)) (k : Fin (a + 1 + (b + 3) - 1)) :
    determinantGradedTensor a b i (Sum.inl j)
      (Sum.inl (Fin.cast (by omega) k)) =
      polynomialTensor (a + 1) (b + 3) i j k := by
  rfl

theorem determinantGraded_kernel (a b : ℕ) (i : Fin (a + 1))
    (j : Fin (b + 1)) (k : Fin (a + 1 + (b + 1) - 1)) :
    determinantGradedTensor a b i (Sum.inr j)
      (Sum.inr (Fin.cast (by omega) k)) =
      polynomialTensor (a + 1) (b + 1) i j k := by
  rfl

@[simp] theorem determinantGraded_quotient_kernel (a b : ℕ) (i : Fin (a + 1))
    (j : Fin (b + 3)) (k : Fin (a + b + 1)) :
    determinantGradedTensor a b i (Sum.inl j) (Sum.inr k) = 0 := rfl

@[simp] theorem determinantGraded_kernel_quotient (a b : ℕ) (i : Fin (a + 1))
    (j : Fin (b + 1)) (k : Fin (a + b + 3)) :
    determinantGradedTensor a b i (Sum.inr j) (Sum.inl k) = 0 := rfl

def determinantInputWeight (b : ℕ) : (Fin (b + 3) ⊕ Fin (b + 1)) → ℤ
  | Sum.inl _ => 0
  | Sum.inr _ => -1

def determinantOutputWeight (a b : ℕ) :
    (Fin (a + b + 3) ⊕ Fin (a + b + 1)) → ℤ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

theorem determinant_supported_weight (a b : ℕ)
    (i : Fin (a + 1)) (y : Fin (b + 3) ⊕ Fin (b + 1))
    (z : Fin (a + b + 3) ⊕ Fin (a + b + 1))
    (h : determinantAdaptedTensor a b i y z ≠ 0) :
    0 ≤ (0 : ℤ) + determinantInputWeight b y + determinantOutputWeight a b z := by
  cases y <;> cases z <;>
    simp_all [determinantAdaptedTensor, determinantInputWeight, determinantOutputWeight]

theorem determinant_weightedLimit (a b : ℕ) :
    weightedLimit (determinantAdaptedTensor a b) (fun _ => 0)
      (determinantInputWeight b) (determinantOutputWeight a b) =
      determinantGradedTensor a b := by
  funext i y z
  cases y <;> cases z <;>
    simp [weightedLimit, determinantAdaptedTensor, determinantGradedTensor,
      determinantInputWeight, determinantOutputWeight]

end OAI.LinearAlgebra.MatrixExponent.Upper
end
end
