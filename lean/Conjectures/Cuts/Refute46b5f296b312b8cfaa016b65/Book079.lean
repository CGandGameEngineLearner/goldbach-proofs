import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book069
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book071
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book076
import Mathlib.Tactic.FinCases
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper.TagHeterogeneous

variable {X Y Z Y₀ Z₀ Y₁ Z₁ Y₂ Z₂ : Type*}

def sharedTwo (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁) :
    Tensor Coeff X (Y₀ ⊕ Y₁) (Z₀ ⊕ Z₁)
  | x, .inl y, .inl z => T x y z
  | x, .inr y, .inr z => S x y z
  | _, _, _ => 0

def padLeft (T : Tensor Coeff X Y₀ Z₀) : Tensor Coeff X (Y₀ ⊕ Y₁) (Z₀ ⊕ Z₁)
  | x, .inl y, .inl z => T x y z
  | _, _, _ => 0

def padRight (T : Tensor Coeff X Y₁ Z₁) : Tensor Coeff X (Y₀ ⊕ Y₁) (Z₀ ⊕ Z₁)
  | x, .inr y, .inr z => T x y z
  | _, _, _ => 0

section Padding

variable [Fintype X] [Fintype Y₀] [Fintype Z₀]
variable [Fintype Y₁] [Fintype Z₁]

theorem ofTensor_padLeft (T : Tensor Coeff X Y₀ Z₀) :
    TensorClass.ofTensor (padLeft (Y₁ := Y₁) (Z₁ := Z₁) T) =
      TensorClass.ofTensor T := by
  classical
  apply TensorClass.ofTensor_eq
  · have h := CoefficientTensor.Restricts.pullback
      (padLeft (Y₁ := Y₁) (Z₁ := Z₁) T) id Sum.inl Sum.inl
    exact h
  · refine ⟨(fun x i => if i = x then 1 else 0),
      (fun y j => match y with
        | .inl v => if j = v then 1 else 0
        | .inr _ => 0),
      (fun z k => match z with
        | .inl v => if k = v then 1 else 0
        | .inr _ => 0), ?_⟩
    funext x y z
    cases y <;> cases z <;>
      simp [padLeft, Tensor.restrict, ite_mul, mul_ite]

theorem ofTensor_padRight (T : Tensor Coeff X Y₁ Z₁) :
    TensorClass.ofTensor (padRight (Y₀ := Y₀) (Z₀ := Z₀) T) =
      TensorClass.ofTensor T := by
  classical
  apply TensorClass.ofTensor_eq
  · have h := CoefficientTensor.Restricts.pullback
      (padRight (Y₀ := Y₀) (Z₀ := Z₀) T) id Sum.inr Sum.inr
    exact h
  · refine ⟨(fun x i => if i = x then 1 else 0),
      (fun y j => match y with
        | .inl _ => 0
        | .inr v => if j = v then 1 else 0),
      (fun z k => match z with
        | .inl _ => 0
        | .inr v => if k = v then 1 else 0), ?_⟩
    funext x y z
    cases y <;> cases z <;>
      simp [padRight, Tensor.restrict, ite_mul, mul_ite]

end Padding

def maskedFamily {M : ℕ} (ly : Y → Fin M) (lz : Z → Fin M)
    (T : Tensor Coeff X Y Z) (h : Fin M) : Tensor Coeff X Y Z :=
  fun x y z => if ly y = h ∧ lz z = h then T x y z else 0

section Labels

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem ofTensor_shared_maskedFamily {M : ℕ}
    (ly : Y → Fin M) (lz : Z → Fin M) (T : Tensor Coeff X Y Z)
    (hcross : ∀ x y z, ly y ≠ lz z → T x y z = 0) :
    TensorClass.ofTensor (Separation.shared (maskedFamily ly lz T)) =
      TensorClass.ofTensor T := by
  classical
  apply TensorClass.ofTensor_eq
  · have hp : Tensor.pullback id (fun y => (ly y, y)) (fun z => (lz z, z))
        (Separation.shared (maskedFamily ly lz T)) = T := by
      funext x y z
      by_cases h : ly y = lz z
      · simp [Tensor.pullback, Separation.shared, maskedFamily, h]
      · simp [Tensor.pullback, Separation.shared, h, hcross x y z h]
    simpa only [hp] using
      (CoefficientTensor.Restricts.pullback (Separation.shared (maskedFamily ly lz T))
        id (fun y => (ly y, y)) (fun z => (lz z, z)))
  · refine ⟨(fun x i => if i = x then 1 else 0),
      (fun y j => if j = y.2 then if ly y.2 = y.1 then 1 else 0 else 0),
      (fun z k => if k = z.2 then if lz z.2 = z.1 then 1 else 0 else 0), ?_⟩
    funext x y z
    by_cases h : y.1 = z.1
    · simp [Tensor.restrict, Separation.shared, maskedFamily, h,
        ite_mul, mul_ite]
      split_ifs <;> simp_all
    · by_cases hy : ly y.2 = y.1
      · by_cases hz : lz z.2 = z.1
        · have hc : T x y.2 z.2 = 0 := hcross _ _ _ (by simpa [hy, hz] using h)
          simp [Tensor.restrict, Separation.shared, h, hy, hz,
            hc, ite_mul, mul_ite]
        · simp [Tensor.restrict, Separation.shared, h, hy, hz,
            mul_ite]
      · simp [Tensor.restrict, Separation.shared, h, hy,
          mul_ite]

end Labels

def twoLabel : Y₀ ⊕ Y₁ → Fin 2
  | .inl _ => 0
  | .inr _ => 1

def twoFamily (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁) :
    Fin 2 → Tensor Coeff X (Y₀ ⊕ Y₁) (Z₀ ⊕ Z₁) :=
  ![padLeft T, padRight S]

theorem twoFamily_eq_maskedFamily
    (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁) :
    twoFamily T S = maskedFamily twoLabel twoLabel (sharedTwo T S) := by
  funext h x y z
  fin_cases h <;> cases y <;> cases z <;>
    simp [twoFamily, maskedFamily, twoLabel, sharedTwo, padLeft, padRight]

theorem ofTensor_shared_twoFamily
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype Y₁] [Fintype Z₁]
    (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁) :
    TensorClass.ofTensor (Separation.shared (twoFamily T S)) =
      TensorClass.ofTensor (sharedTwo T S) := by
  rw [twoFamily_eq_maskedFamily]
  apply ofTensor_shared_maskedFamily
  intro x y z h
  cases y <;> cases z <;> simp_all [sharedTwo, twoLabel]

theorem ofTensor_twoFamily
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype Y₁] [Fintype Z₁]
    (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁) (h : Fin 2) :
    TensorClass.ofTensor (twoFamily T S h) =
      ![TensorClass.ofTensor T, TensorClass.ofTensor S] h := by
  fin_cases h <;> simp [twoFamily, ofTensor_padLeft, ofTensor_padRight]

def sharedThree (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁)
    (U : Tensor Coeff X Y₂ Z₂) :
    Tensor Coeff X (Y₀ ⊕ (Y₁ ⊕ Y₂)) (Z₀ ⊕ (Z₁ ⊕ Z₂)) :=
  sharedTwo T (sharedTwo S U)

def threeLabel : Y₀ ⊕ (Y₁ ⊕ Y₂) → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def threeFamily (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁)
    (U : Tensor Coeff X Y₂ Z₂) :
    Fin 3 → Tensor Coeff X (Y₀ ⊕ (Y₁ ⊕ Y₂)) (Z₀ ⊕ (Z₁ ⊕ Z₂)) :=
  ![padLeft T, padRight (padLeft S), padRight (padRight U)]

theorem threeFamily_eq_maskedFamily
    (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁)
    (U : Tensor Coeff X Y₂ Z₂) :
    threeFamily T S U = maskedFamily threeLabel threeLabel (sharedThree T S U) := by
  funext h x y z
  fin_cases h <;> rcases y with y | (y | y) <;> rcases z with z | (z | z) <;>
    simp [threeFamily, maskedFamily, threeLabel, sharedThree, sharedTwo, padLeft, padRight]

theorem ofTensor_shared_threeFamily
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype Y₁] [Fintype Z₁]
    [Fintype Y₂] [Fintype Z₂]
    (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁)
    (U : Tensor Coeff X Y₂ Z₂) :
    TensorClass.ofTensor (Separation.shared (threeFamily T S U)) =
      TensorClass.ofTensor (sharedThree T S U) := by
  rw [threeFamily_eq_maskedFamily]
  apply ofTensor_shared_maskedFamily
  intro x y z h
  rcases y with y | (y | y) <;> rcases z with z | (z | z) <;>
    simp_all [sharedThree, sharedTwo, threeLabel]

theorem ofTensor_threeFamily
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype Y₁] [Fintype Z₁]
    [Fintype Y₂] [Fintype Z₂]
    (T : Tensor Coeff X Y₀ Z₀) (S : Tensor Coeff X Y₁ Z₁)
    (U : Tensor Coeff X Y₂ Z₂) (h : Fin 3) :
    TensorClass.ofTensor (threeFamily T S U h) =
      ![TensorClass.ofTensor T, TensorClass.ofTensor S, TensorClass.ofTensor U] h := by
  fin_cases h <;> simp [threeFamily, ofTensor_padLeft, ofTensor_padRight]

def triplingMiddleTensor (a h : ℕ) :
    Tensor Coeff (Fin a) (Fin (a + h - 1)) (Fin h) :=
  fun x k j => polynomialTensor a h (triplingReverse x) j k

theorem triplingSectorTensor_eq_sharedThree (a h : ℕ) :
    triplingSectorTensor a h = sharedThree (polynomialTensor a h)
      (triplingMiddleTensor a h) (polynomialTensor a h) := by
  funext x y z
  rcases y with y | (y | y) <;> rcases z with z | (z | z) <;> rfl

theorem ofTensor_tripling_uniform (a h : ℕ) :
    TensorClass.ofTensor (Separation.shared
      (threeFamily (polynomialTensor a h) (triplingMiddleTensor a h)
        (polynomialTensor a h))) = TensorClass.ofTensor (triplingSectorTensor a h) := by
  rw [ofTensor_shared_threeFamily, triplingSectorTensor_eq_sharedThree]

end OAI.LinearAlgebra.MatrixExponent.Upper.TagHeterogeneous
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper

def triplingPolynomialFamily (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    Tensor (Polynomial Coeff) (Fin a) (TriplingY a h) (TriplingZ a h) :=
  Tensor.pullback id (triplingYEquiv a h ha hh) (triplingZEquiv a h ha hh)
    (weightedPolynomial (polynomialTensor a (triplingWidth a h))
      (fun _ => 0) (fun y => triplingYWeight a h y.val)
      (fun z => triplingZWeight a h z.val))

private theorem tripling_source_weights_nonneg (a h : ℕ) (ha : 1 ≤ a)
    (x : Fin a) (y : Fin (triplingWidth a h))
    (z : Fin (a + triplingWidth a h - 1))
    (hc : polynomialTensor a (triplingWidth a h) x y z ≠ 0) :
    0 ≤ (0 : ℤ) + triplingYWeight a h y.val + triplingZWeight a h z.val := by
  have hs : x.val + y.val = z.val := by
    by_contra hn
    exact hc (by simp [polynomialTensor, hn])
  simpa using tripling_weight_nonneg ha x.isLt hs

private theorem tripling_weights_toNat_le_one (a h y z : ℕ) :
    ((0 : ℤ) + triplingYWeight a h y + triplingZWeight a h z).toNat ≤ 1 := by
  unfold triplingYWeight triplingZWeight
  split_ifs <;> decide

theorem triplingPolynomialFamily_coeff_zero (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (x : Fin a) (y : TriplingY a h) (z : TriplingZ a h) :
    (triplingPolynomialFamily a h ha hh x y z).coeff 0 = triplingSectorTensor a h x y z := by
  change (weightedPolynomial (polynomialTensor a (triplingWidth a h))
      (fun _ => 0) (fun y => triplingYWeight a h y.val)
      (fun z => triplingZWeight a h z.val) x
      (triplingYEquiv a h ha hh y) (triplingZEquiv a h ha hh z)).coeff 0 = _
  rw [weightedPolynomial_coeff_zero _ _ _ _ (tripling_source_weights_nonneg a h ha)]
  exact congrFun (congrFun (congrFun (triplingGraded_sector_assembly a h ha hh) x) y) z

theorem triplingPolynomialFamily_degree_le (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (x : Fin a) (y : TriplingY a h) (z : TriplingZ a h) :
    (triplingPolynomialFamily a h ha hh x y z).degree ≤ (1 : ℕ) := by
  exact weightedPolynomial_degree_le (polynomialTensor a (triplingWidth a h))
    (fun _ => 0) (fun y => triplingYWeight a h y.val)
    (fun z => triplingZWeight a h z.val) (D := 1)
    (fun _ y z _ => tripling_weights_toNat_le_one a h y.val z.val)
    x (triplingYEquiv a h ha hh y) (triplingZEquiv a h ha hh z)

theorem triplingPolynomialFamily_eval_mem_restrictionOrbit
    (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) {t : Coeff} (ht : t ≠ 0) :
    (fun x y z => (triplingPolynomialFamily a h ha hh x y z).eval t) ∈
      LocalTensor.orbit (polynomialTensor a (triplingWidth a h)) := by
  classical
  let E : Tensor Coeff (Fin a) (Fin (triplingWidth a h))
      (Fin (a + triplingWidth a h - 1)) :=
    fun x y z => (weightedPolynomial (polynomialTensor a (triplingWidth a h))
      (fun _ => 0) (fun y => triplingYWeight a h y.val)
      (fun z => triplingZWeight a h z.val) x y z).eval t
  have hE : E ∈ LocalTensor.orbit (polynomialTensor a (triplingWidth a h)) :=
    weightedPolynomial_eval_mem_restrictionOrbit _ _ _ _
      (tripling_source_weights_nonneg a h ha) ht
  have hr := LocalTensor.restrict_mem hE
    (fun (x' x : Fin a) => if x = x' then (1 : Coeff) else 0)
    (fun (y' : TriplingY a h) (y : Fin (triplingWidth a h)) =>
      if y = triplingYEquiv a h ha hh y' then (1 : Coeff) else 0)
    (fun (z' : TriplingZ a h) (z : Fin (a + triplingWidth a h - 1)) =>
      if z = triplingZEquiv a h ha hh z' then (1 : Coeff) else 0)
  have hp : Tensor.pullback (id : Fin a → Fin a)
      (triplingYEquiv a h ha hh) (triplingZEquiv a h ha hh) E =
      (fun x y z => (triplingPolynomialFamily a h ha hh x y z).eval t) := rfl
  rw [Tensor.pullback_eq_restrict] at hp
  simp only [id_eq] at hp
  rw [hp] at hr
  exact hr

end OAI.LinearAlgebra.MatrixExponent.Upper
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper

theorem determinantAdapted_mem_restrictionOrbit (a b : ℕ) :
    determinantAdaptedTensor a b ∈ LocalTensor.orbit
      (Tensor.product (polynomialTensor (a + 1) (b + 2)) binaryDotTensor) := by
  have hd : doubledPolynomialTensor a b ∈ LocalTensor.orbit
      (Tensor.product (polynomialTensor (a + 1) (b + 2)) binaryDotTensor) := by
    rw [← doubledPolynomialTensor_product, Tensor.pullback_eq_restrict]
    exact ⟨_, _, _, rfl⟩
  have h := LocalTensor.restrict_mem hd
    (fun i' i : Fin (a + 1) => if i = i' then (1 : Coeff) else 0)
    (determinantInputMap b) (determinantOutputMap a b)
  have he : Tensor.restrict
      (fun i' i : Fin (a + 1) => if i = i' then (1 : Coeff) else 0)
      (determinantInputMap b) (determinantOutputMap a b)
      (doubledPolynomialTensor a b) = determinantAdaptedTensor a b :=
    determinant_basis_change a b
  rwa [he] at h

def determinantPolynomialFamily (a b : ℕ) :
    Tensor (Polynomial Coeff) (Fin (a + 1)) (Fin (b + 3) ⊕ Fin (b + 1))
      (Fin (a + b + 3) ⊕ Fin (a + b + 1)) :=
  weightedPolynomial (determinantAdaptedTensor a b) (fun _ => 0)
    (determinantInputWeight b) (determinantOutputWeight a b)

theorem determinantPolynomialFamily_coeff_zero (a b : ℕ) :
    (fun i y z => (determinantPolynomialFamily a b i y z).coeff 0) =
      determinantGradedTensor a b := by
  funext i y z
  rw [determinantPolynomialFamily, weightedPolynomial_coeff_zero
    (determinantAdaptedTensor a b) (fun _ => 0)
    (determinantInputWeight b) (determinantOutputWeight a b)
    (determinant_supported_weight a b)]
  exact congrFun (congrFun (congrFun (determinant_weightedLimit a b) i) y) z

theorem determinantPolynomialFamily_degree_le (a b : ℕ)
    (i : Fin (a + 1)) (y : Fin (b + 3) ⊕ Fin (b + 1))
    (z : Fin (a + b + 3) ⊕ Fin (a + b + 1)) :
    (determinantPolynomialFamily a b i y z).degree ≤ (1 : ℕ) := by
  apply weightedPolynomial_degree_le
  intro i' y' z' hc
  cases y' <;> cases z' <;>
    simp_all [determinantAdaptedTensor, determinantInputWeight, determinantOutputWeight]

theorem determinantPolynomialFamily_eval_mem_restrictionOrbit (a b : ℕ)
    {t : Coeff} (ht : t ≠ 0) :
    (fun i y z => (determinantPolynomialFamily a b i y z).eval t) ∈
      LocalTensor.orbit
        (Tensor.product (polynomialTensor (a + 1) (b + 2)) binaryDotTensor) := by
  have h := weightedPolynomial_eval_mem_restrictionOrbit
    (determinantAdaptedTensor a b) (fun _ => 0)
    (determinantInputWeight b) (determinantOutputWeight a b)
    (determinant_supported_weight a b) ht
  exact restrictionOrbit_trans (determinantAdapted_mem_restrictionOrbit a b) h

end OAI.LinearAlgebra.MatrixExponent.Upper
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)

abbrev suffixBits (_ : D.Binning a H T R θ) := (D.scheme.h - a) + 1
abbrev rowBits (V : Scheme F) := V.h + (V.k + V.e)
abbrev width := max (rowBits (D.scheme)) (rowBits (b.target))

variable (w : ℕ)
abbrev Ticket := SpanPlan.header w (b.suffixBits) (b.width)
abbrev Reply (V : Scheme F) := Format.vec V.k (.vec V.e (b.Ticket w))
abbrev Grid (V : Scheme F) (A : Format) := Format.vec V.m (.vec V.h A)
abbrev Replies (V : Scheme F) := Grid V (b.Reply w V)
abbrev Question := Format.pair (.addr D.scheme.ℓ) (.pair (.addr D.scheme.h) (.addr (b.suffixBits)))

def ordinal {N : ℕ} (V : Scheme F) (hv : rowBits V ≤ N) (s : V.Span) : B N :=
  (V.spanOrd s).castLE (Nat.pow_le_pow_right (by decide) hv)

abbrev left := ordinal (D.scheme) (le_max_left (rowBits (D.scheme)) (rowBits (b.target)))
abbrev right := ordinal (b.target) (le_max_right (rowBits (D.scheme)) (rowBits (b.target)))

def border (V : Scheme F) (l : B V.ℓ) (t : B V.k) (q : B V.e) :=
  if (V.decode l).peer t q = none then (V.decode l).width t q else 0

def putLen (w j : ℕ) : B w := if h : j < 2 ^ w then ⟨j, h⟩ else 0

def send (v : b.Question.obj) : (b.Reply w (D.scheme)).obj := fun t q =>
  (v.2.2, putLen w (border (D.scheme) v.1 t q), b.left ((0, v.2.1, t), q))

def take (v : b.Fields.obj) : (b.Reply w (b.target)).obj := fun t q =>
  let s := (v.2 t q).2.2
  (0, putLen w (border (b.target) v.1 t q), b.left (Trail.locate 0 s))

def split (t : B D.scheme.h) : B a × B (D.scheme.h - a) :=
  let j := splitCell a b.ha.le ((cellIndex _).symm t)
  (cellIndex _ j.1, cellIndex _ j.2)

omit [Field F] in
theorem position_split (t : B D.scheme.h) : D.position a b.ha.le (b.split t).1 (b.split t).2 = t := by
  simp [split, position]

omit [Field F] in
theorem split_position (i : B a) (j : B (D.scheme.h - a)) : b.split (D.position a b.ha.le i j) = (i, j) := by
  simp [split, position]

def ask (x : b.Bank.obj) : (Grid (D.scheme) b.Question).obj := fun v l =>
  let j := b.split l
  let c := (x v).2 j.1 j.2
  (c.1, l, c.2.2)

def respond (x : b.Output.obj) : (Grid (b.target) b.Fields).obj := fun v l => ((x.1 v).2 l, x.2 v l)

def line (V : Scheme F) (s : (b.Replies w V).obj) : SpanPlan.Entries V.m w (b.suffixBits) (b.width) := fun v j =>
  if h : j.val < 2 ^ rowBits V then
    let i := V.spanItem v ⟨j.val, h⟩
    s v i.1.2.1 i.1.2.2 i.2
  else (0, 0, 0)

abbrev sources (r : D.format.obj) := b.line w (D.scheme) (fun v l => b.send w (b.ask (b.bank r) v l))
abbrev targets (r : D.format.obj) := b.line w (b.target) (fun v l => b.take w (b.respond (b.result r) v l))
abbrev child := Match.rowIndex D.scheme.m (b.suffixBits)
def peer (i : B (D.scheme.m + (b.suffixBits))) := (Match.rowIndex b.target.m (b.suffixBits)).symm (i, 0)
abbrev Script := Payload.Script D.scheme.m b.target.m (b.suffixBits) w (b.width)
def script (r : D.format.obj) : (b.Script w).obj := SpanPlan.emit b.peer (b.sources w r, b.targets w r)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)

variable (w : ℕ)

abbrev Input := (b.Bank.pair b.Remote).pair b.Output
abbrev Jobs := (Grid (D.scheme) b.Question).pair (Grid (b.target) b.Fields)
abbrev Posted := (b.Replies w (D.scheme)).pair (b.Replies w (b.target))
abbrev Lines (V : Scheme F) := Format.vec V.m (SpanPlan.entries w (b.suffixBits) (b.width))
abbrev Both := (b.Lines w (D.scheme)).pair (b.Lines w (b.target))

def jobs (s : b.Input.obj) : b.Jobs.obj := (b.ask s.1.1, b.respond s.2)

private theorem jobs_net : Circuit F b.Input b.Jobs b.jobs (b.Input.width + 34 * b.Jobs.width) := by
  apply Window.Tile.project_const
  rintro (⟨i, j, h|h|h⟩ | ⟨i, j, h|h⟩)
  · exact .inl ⟨.inl (.inl (i, .inr ((b.split j).1, (b.split j).2, .inl h))), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr D.scheme.h).code j h, fun _ => rfl⟩
  · exact .inl ⟨.inl (.inl (i, .inr ((b.split j).1, (b.split j).2, .inr (.inr h)))), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl (i, .inr (j, h))), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (i, j, h)), fun _ => rfl⟩

private theorem line_net (V : Scheme F) :
    Circuit F (b.Replies w V) (b.Lines w V) (b.line w V)
      ((b.Replies w V).width + 34 * (b.Lines w V).width) := by
  apply Window.Tile.project_const
  rintro ⟨i, j, h⟩
  by_cases hj : j.val < 2 ^ rowBits V
  · let q := V.spanItem i ⟨j.val, hj⟩
    refine .inl ⟨(i, q.1.2.1, q.1.2.2, q.2, h), fun x => ?_⟩
    change (b.Ticket w).code (b.line w V x i j) h = _
    rw [line, dite_eq_left hj]
    rfl
  · refine .inr ⟨(b.Ticket w).code (0, 0, 0) h, fun x => ?_⟩
    change (b.Ticket w).code (b.line w V x i j) h = _
    rw [line, dite_eq_right hj]

def sendGate : Table F := weightTable (b.send w) (fun _ => 1)
def takeGate : Table F := weightTable (b.take w) (fun _ => 1)
def programKeys := insert (b.sendGate w) (insert (b.takeGate w) b.keys)

theorem few : (b.programKeys w).card ≤ 5 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ b.card_keys)))

def sendArity := b.Question.width + (b.Reply w (D.scheme)).width
def takeArity := b.Fields.width + (b.Reply w (b.target)).width
def programArity := 3 + b.arity + b.sendArity w + b.takeArity w

def answer (x : b.Jobs.obj) : (b.Posted w).obj :=
  (fun i j => b.send w (x.1 i j), fun i j => b.take w (x.2 i j))

def work := 2 ^ D.scheme.m * (2 ^ D.scheme.h * (1 + b.sendArity w)) + 2 ^ b.target.m * (2 ^ b.target.h * (1 + b.takeArity w))

variable {u p t : ℕ} {L : Set (Table F)}
  (ha : b.programArity w ≤ u) (hk : (b.programKeys w : Set _) ⊆ L)

include ha hk in
private theorem answers : Map F u L b.Jobs (b.Posted w) (b.answer w) (b.work w) := by
  have hs : Map F u L b.Question (b.Reply w (D.scheme)) (b.send w) (1 + b.sendArity w) := by
    rw [sendArity, ← add_assoc]
    exact Kernel.lookup (by unfold programArity sendArity at ha; omega) (hk (Finset.mem_insert_self _ _))
  have ht : Map F u L b.Fields (b.Reply w (b.target)) (b.take w) (1 + b.takeArity w) := by
    rw [takeArity, ← add_assoc]
    exact Kernel.lookup (by unfold programArity takeArity at ha; omega)
      (hk (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  exact (Map.vec _ fun _ : B D.scheme.m => Map.vec _ fun _ : B D.scheme.h => hs).par
    (Map.vec _ fun _ : B b.target.m => Map.vec _ fun _ : B b.target.h => ht)

def issueCost :=
  4 * (b.Input.width + 34 * b.Jobs.width) + b.work w +
    4 * ((b.Posted w).width + 34 * (b.Both w).width) +
    4 * SpanPlan.emitCost D.scheme.m b.target.m w (b.suffixBits) (b.width)

def programCost (p t : ℕ) :=
  20 * D.format.width + b.bankCost p t + b.cost p t +
    24 * b.Input.width + 8 * b.target.format.width + b.issueCost w

private def compile : b.Input.obj → (b.Script w).obj :=
  SpanPlan.emit b.peer ∘ (Prod.map (b.line w (D.scheme)) (b.line w (b.target)) ∘ (b.answer w ∘ b.jobs))

private theorem compile_eq (r : D.format.obj) :
    b.compile w (b.banks r, b.result r) = b.script w r := by
  simp only [compile, Function.comp_apply, answer, jobs, banks, Prod.map, script, sources, targets]

include ha hk in
private theorem compile_net (hu : 3 ≤ u) :
    Map F u L b.Input (b.Script w) (b.compile w) (b.issueCost w) := by
  have both : Circuit F (b.Posted w) (b.Both w) (Prod.map (b.line w (D.scheme)) (b.line w (b.target)))
      ((b.Posted w).width + 34 * (b.Both w).width) := by
    refine ((b.line_net w (D.scheme)).par (b.line_net w (b.target))).mono ?_
    unfold Posted Both
    simp only [Format.width_pair]
    omega
  exact (((Map.circuit hu b.jobs_net).comp (b.answers w ha hk)).comp (Map.circuit hu both)).comp
    (Map.circuit hu (SpanPlan.emit_net (w := w) (n := (b.width)) b.peer F))

private theorem pair_keep {I : Type*} {X Y Z C Q : Format}
    {x : I → X.obj} {y : I → Y.obj} {z' : I → Z.obj} {c : I → C.obj} {q : I → Q.obj}
    {f : (Y.pair (Z.pair C)).obj → Q.obj} {j k l : ℕ}
    (hu : 3 ≤ u) (hy : Assembly.Computes F u L X Y x y (fun _ => 1) j)
    (hz : Assembly.Computes F u L X (Z.pair C) x (fun i => (z' i, c i)) (fun _ => 1) k)
    (hf : Map F u L (Y.pair (Z.pair C)) Q f l) (he : ∀ i, f (y i, z' i, c i) = q i) :
    Assembly.Computes F u L X (Z.pair Q) x (fun i => (z' i, q i)) (fun _ => 1)
      (20 * X.width + j + k + 24 * (Y.pair (Z.pair C)).width + 8 * Z.width + l) := by
  let A := Y.pair (Z.pair C)
  let s i := (y i, z' i, c i)
  have pr : Circuit F A Z (fun x => x.2.1) (A.width + 2 * Z.width) :=
    Circuit.project (fun i => .inr (.inl i)) (fun _ _ => rfl)
  have keep := Computes.of_map (L := L) (x := s) (y := z') (Map.circuit hu pr) (fun _ => rfl)
  have send := Computes.of_map (x := s) (y := q) hf he
  have hh := (hy.pair hu hz).comp (keep.pair hu send)
  simp only [one_mul] at hh
  refine hh.mono ?_
  unfold A
  omega

include ha hk in
theorem programs {I : Type*} (hg : Access F u L b.tagDepth b.tagCap p)
    (hs : Access F u L b.sheetDepth b.stack.width t)
    (X : I → D.format.obj) (hr : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1) :
    Assembly.Computes F u L D.format (b.target.format.pair (b.Script w)) X
      (fun i => (b.data (X i), b.script w (X i))) (fun _ => 1) (b.programCost w p t) := by
  have hu : 3 ≤ u := by unfold programArity at ha; omega
  have hw : b.arity ≤ u := by unfold programArity at ha; omega
  have hl : (b.keys : Set _) ⊆ L := fun _ h => hk (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hb := b.banks_net hu hg hs (by unfold arity at hw; omega) (fun _ h => hl (Finset.mem_insert_of_mem h)) X hr
  have hc := b.computes hu hg hs hw hl X hr
  exact pair_keep (Z := b.target.format) (C := Trail.controls D.scheme b.target 0)
    (z' := b.data ∘ X) (c := fun i => (b.move (X i)).commands)
    hu hb hc (b.compile_net w ha hk hu) (fun i => b.compile_eq w (X i))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
open Coloring
abbrev Case.w (i : Case) := i.t + 1

theorem length : Short Case.w := payload.add (short_const 1)

theorem oldCount : Short (fun i => 2 ^ (i.D.scheme.k + i.D.scheme.e)) := stations.exp_add spans

theorem newCount : Short (fun i => 2 ^ (i.b.target.k + i.b.target.e)) := childStations.exp_add childSpans

theorem width : Short (fun i => i.b.width) := by
  refine ((height.add oldCount.of_exp).add (groupHeight.add newCount.of_exp)).mono fun i => ?_
  exact max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem widthPow : Row (fun i => 2 ^ i.b.width) := by
  refine (oldCount.blocks.add newCount.groups).mono fun i => ?_
  change 2 ^ max (i.h + _) (i.a + _) ≤ _
  rw [← pow_add, ← pow_add]
  rcases le_total (rowBits i.D.scheme) (rowBits i.b.target) with h | h
  · exact (congrArg (2^·) (max_eq_right h)).le.trans (Nat.le_add_left ..)
  · exact (congrArg (2^·) (max_eq_left h)).le.trans (Nat.le_add_right ..)

theorem ticket : Short (fun i => (i.b.Ticket i.w).width) := by
  refine (suffix.of_exp.add (length.add width)).mono fun i => ?_
  rw [Ticket, SpanPlan.header, Format.width_pair, Format.width_pair,
    Format.width_addr, Format.width_addr, Format.width_addr]

theorem question : Short (fun i => i.b.Question.width) := by
  refine (labels.add (height.add suffix.of_exp)).mono fun i => ?_
  rw [Question, Format.width_pair, Format.width_pair, Format.width_addr, Format.width_addr, Format.width_addr]

variable {V : (i : Case) → Scheme i.F}

private theorem reply (h : Short (fun i => 2 ^ ((V i).k + (V i).e))) :
    Short (fun i => (i.b.Reply i.w (V i)).width) := by
  refine (h.mul ticket).mono fun i => ?_
  rw [Reply, Format.width_vec, Format.width_vec, pow_add, mul_assoc]

theorem sendArity : Short (fun i => i.b.sendArity i.w) := question.add (reply oldCount)
theorem takeArity : Short (fun i => i.b.takeArity i.w) := fields.add (reply newCount)

theorem programArity : Short (fun i => i.b.programArity i.w) :=
  (((short_const 3).add arity).add sendArity).add takeArity

theorem input : Cost (fun i => i.b.Input.width) := pair_cost (pair_cost bank remote) output

variable {A : Case → Format}

private theorem source (h : Short (fun i => (A i).width)) :
    Cost (fun i => (Grid i.D.scheme (A i)).width) :=
  h.blocks.hosts.mono fun i => by rw [Grid, Format.width_vec, Format.width_vec]

private theorem dest (h : Short (fun i => (A i).width)) :
    Cost (fun i => (Grid i.b.target (A i)).width) :=
  h.groups.children.mono fun i => by rw [Grid, Format.width_vec, Format.width_vec]

theorem jobs : Cost (fun i => i.b.Jobs.width) := pair_cost (source question) (dest fields)

theorem posted : Cost (fun i => (i.b.Posted i.w).width) :=
  pair_cost (source (reply oldCount)) (dest (reply newCount))

theorem both : Cost (fun i => (i.b.Both i.w).width) := by
  have h : Row (fun i => (SpanPlan.entries i.w i.b.suffixBits i.b.width).width) :=
    (widthPow.mul ticket).mono fun i => by rw [SpanPlan.entries, Format.width_vec]
  exact pair_cost (h.hosts.mono fun i => by rw [Lines, Format.width_vec])
    (h.children.mono fun i => by rw [Lines, Format.width_vec])

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate

theorem work : Cost (fun i => i.b.work i.w) :=
  (Short.blocks ((short_const 1).add sendArity)).hosts.add
    (Short.groups ((short_const 1).add takeArity)).children

theorem emitCost : Cost (fun i => SpanPlan.emitCost i.m i.b.target.m i.w i.b.suffixBits i.b.width) := by
  have hp : Short (fun i => i.b.suffixBits) := suffix.of_exp
  have he : Row (fun i => 2 ^ (i.b.width + i.b.suffixBits)) :=
    (widthPow.mul suffix).mono fun i => (pow_add ..).le
  have hc := ((short_const 100).add ((((short_const 2).mul width).add hp).add length)).pow 140
  have hrow := ((he.mul hc).add (((Long.row (Short.long (length.add (suffix.mul length)))).add
    (widthPow.mul (hp.add ((short_const 3).mul length)))).scale 35))
  have haddr := (Long.row (childHosts.add hp.long)).expand suffix
  refine (((Row.hosts hrow).add (Row.children hrow)).add (haddr.scale 34)).mono fun i => ?_
  rw [SpanPlan.emit_price, add_mul, mul_assoc 34]

theorem issueCost : Cost (fun i => i.b.issueCost i.w) :=
  (((((input.add (jobs.scale 34)).scale 4).add work).add
    ((posted.add (both.scale 34)).scale 4)).add (emitCost.scale 4))

theorem programCost : Cost (fun i => i.b.programCost i.w i.tagFee i.sheetFee) :=
  (((((format.scale 20).add bankCost).add charge).add (input.scale 24)).add
    (targetFormat.scale 8)).add issueCost

theorem uniform : ∃ k : ℕ, ∀ i : Case,
    i.b.programArity i.w ≤ i.short ^ k ∧
    i.b.programCost i.w i.tagFee i.sheetFee ≤ 2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k := by
  obtain ⟨j, hj⟩ := programArity.bound
  obtain ⟨k, hk⟩ := programCost
  refine ⟨max j k, fun i => ?_⟩
  have hs : 0 < i.short := lt_of_lt_of_le (by decide) i.short_two
  have hl := hs.trans_le i.short_long
  exact ⟨(hj i).trans (Nat.pow_le_pow_right hs (le_max_left ..)), (hk i).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (le_max_right ..)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (le_max_right ..))))⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate

namespace Case
variable (i : Case)

abbrev bitBase := 1000 + i.p.W + i.t + i.t
private def lengths := i.bitBase + i.b.suffixBits + (i.t + 1) + i.b.width
private def address := i.lengths + i.m + i.b.target.m + i.p.w + i.p.w ^ i.p.power

private def setup (K : ℕ) :=
  i.b.programCost i.w i.tagFee i.sheetFee + 4 * i.b.target.format.width +
    (2 ^ i.m + 2 ^ i.b.target.m) * (2 ^ i.b.suffixBits * (i.address ^ K + 2 ^ i.b.width * i.lengths ^ K) + i.bitBase ^ K)

theorem bitBase_two : 2 ≤ i.bitBase := by unfold bitBase; omega
end Case

theorem bitBase : Short Case.bitBase :=
  (((short_const 1000).add weights).add payload).add payload

private theorem lengths : Short Case.lengths := ((bitBase.add suffix.of_exp).add length).add width

private theorem address : Long Case.address := by
  have w : Long (fun i => i.p.w) :=
    BatchDescent.Phase.Poly.of_le Case.long_two fun i => by unfold Case.long; omega
  exact (((lengths.long.add hosts).add childHosts).add w).add threshold

private theorem setup (K : ℕ) : Cost (fun i => i.setup K) := by
  have hrow := (((Long.row (address.pow K)).add (widthPow.mul (lengths.pow K))).left suffix).add
    (Long.row (bitBase.long.pow K))
  refine ((programCost.add (targetFormat.scale 4)).add
    ((Row.hosts hrow).add (Row.children hrow))).mono fun i => ?_
  rw [Case.setup, add_mul]

theorem total : ∃ k : ℕ, ∀ (i : Case) (N : ℕ),
    i.b.programArity i.w ≤ i.short ^ k ∧
    i.b.programCost i.w i.tagFee i.sheetFee + i.p.shipment i.b.target.format.width
      i.m (2 ^ i.m + N) i.t i.b.target.m (2 ^ i.b.target.m + N) i.t i.b.suffixBits i.w i.b.width ≤
    2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k + N * i.bitBase ^ k := by
  obtain ⟨K, hK⟩ := Rounds.Contraction.Prices.shipment_le
  obtain ⟨s, hs⟩ := setup K
  obtain ⟨a, ha⟩ := programArity.bound
  let k := max a (max s (K + 1))
  refine ⟨k, fun i N => ?_⟩
  have hpos : 0 < i.short := lt_of_lt_of_le (by decide) i.short_two
  have hl := hpos.trans_le i.short_long
  have hb : 0 < i.bitBase := lt_of_lt_of_le (by decide) i.bitBase_two
  refine ⟨(ha i).trans (Nat.pow_le_pow_right hpos (le_max_left ..)), ?_⟩
  have h := hK i.F i.p i.b.target.format.width
    i.m (2 ^ i.m + N) i.t i.b.target.m (2 ^ i.b.target.m + N) i.t i.b.suffixBits i.w i.b.width
  have hmix : i.setup K ≤ 2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k := by
    have he : s ≤ k := (le_max_left ..).trans (le_max_right ..)
    exact (hs i).trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl he))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos he)))
  have hbit : i.bitBase ^ K * 2 ≤ i.bitBase ^ k := calc
    _ ≤ i.bitBase ^ K * i.bitBase := Nat.mul_le_mul_left _ i.bitBase_two
    _ = i.bitBase ^ (K + 1) := (pow_succ ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hb ((le_max_right ..).trans (le_max_right ..))
  calc
    _ ≤ i.b.programCost i.w i.tagFee i.sheetFee + (4 * i.b.target.format.width +
        (2 ^ i.m + 2 ^ i.b.target.m) * 2 ^ i.b.suffixBits * (i.address ^ K + 2 ^ i.b.width * i.lengths ^ K) +
        ((2 ^ i.m + N) + (2 ^ i.b.target.m + N)) * i.bitBase ^ K) := Nat.add_le_add_left h _
    _ = i.setup K + N * (i.bitBase ^ K * 2) := by unfold Case.setup; ring
    _ ≤ _ := Nat.add_le_add hmix (Nat.mul_le_mul_left N hbit)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
variable {w : ℕ} (V : Scheme F)

theorem line_at (h : rowBits V ≤ b.width) (t : (b.Replies w V).obj) (s : V.Span) :
    b.line w V t s.1.1 (ordinal V h s) = t s.1.1 s.1.2.1 s.1.2.2 s.2 := by
  have e : (ordinal V h s).val < 2 ^ rowBits V := (V.spanOrd s).isLt
  rw [line, dite_eq_left e, show (⟨(ordinal V h s).val, e⟩ : B (rowBits V)) = V.spanOrd s from rfl, V.spanItem_spanOrd]

theorem line_cover (h : rowBits V ≤ b.width) (t : (b.Replies w V).obj) (v : B V.m) (j : B b.width)
    (hj : 0 < (b.line w V t v j).2.1.val) : ∃ s, s.1.1 = v ∧ ordinal V h s = j := by
  unfold line at hj
  split at hj
  · rename_i hi
    refine ⟨V.spanItem v ⟨j.val, hi⟩, rfl, ?_⟩
    unfold ordinal
    rw [V.spanOrd_spanItem]
    rfl
  · exact (lt_irrefl _ hj).elim

omit [Field F] in
theorem border_eq (r : V.format.obj) (s : V.Span) :
    border V ((r s.1.1).2 s.1.2.1) s.1.2.2 s.2 = V.borderLen r s := by
  simp only [border, Scheme.borderLen, Scheme.width, Scheme.pattern, Scheme.peer, Option.map_eq_none_iff]

omit [Field F] in
private theorem put_at {r : V.format.obj} {k l : ℕ} (hf : V.Fits r l k) (h : k < w) (s : V.Span) :
    (putLen w (V.borderLen r s)).val = V.borderLen r s := by
  have ht := ((V.border_le r s).trans (hf.2 _)).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
  rw [putLen, dite_eq_left ht]

variable (r : D.format.obj)

def channel (s : ((D.scheme)).Span) := (b.ask (b.bank r) s.1.1 s.1.2.1).2.2

theorem source_at (s : ((D.scheme)).Span) :
    b.sources w r s.1.1 (b.left s) = (b.channel r s, putLen w (((D.scheme)).borderLen r.1 s), b.left s) := by
  rw [sources, left, b.line_at]
  unfold send channel
  have hx : (b.ask (b.bank r) s.1.1 s.1.2.1).1 = (r.1 s.1.1).2 s.1.2.1 := by
    simp only [ask, bank, sheet, b.position_split]
  rw [hx, border_eq]
  rfl

theorem target_at (s : ((b.target)).Span) :
    b.targets w r s.1.1 (b.right s) = (0, putLen w (((b.target)).borderLen (b.data r) s),
      b.left (Trail.locate 0 (Trail.point D.scheme ((b.move r).read s)).2.2)) := by
  rw [targets, right, b.line_at]
  change (0, putLen _ (border _ _ _ _), _) = _
  rw [← border_eq]
  rfl

namespace Trial
variable {b r} {x y : Wire} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
    {L : ℝ} (t : b.Trial p L)

def shift (s : ((D.scheme)).Span) : ((b.target)).Span :=
  if h : ∃ i, ((p.pres.boundary) i).val.1 = s then ((t.order.boundary) h.choose).val.1 else ((0, 0, 0), 0)

theorem shifted (i : slots x ⊕ slots y) : t.shift ((p.pres.boundary) i).val.1 = ((t.order.boundary) i).val.1 := by
  have h : ∃ j, ((p.pres.boundary) j).val.1 = ((p.pres.boundary) i).val.1 := ⟨i, rfl⟩
  rw [shift, dite_eq_left h]
  exact t.follows.same h.choose_spec

theorem channel_eq (i : slots x ⊕ slots y) : b.channel r ((p.pres.boundary) i).val.1 = (b.child ((t.order.boundary) i).val.1.1.1).2 := by
  have hv : ((p.pres.boundary) i).val.1.1 = p.pres.vertex (portEnd P.diagram i) := by
    cases i
    · exact p.pres.end_station _
    · exact p.pres.end_station _
  rw [t.outer_span]
  change (b.ask (b.bank r) _ _).2.2 = (b.child (t.plan.addr (portEnd P.diagram i)).1).2
  rw [hv, Presents.Plan.given (ha := b.ha)]
  simp only [ask, bank, b.split_position, child, Presents.Plan.addr, Presents.Plan.cell_parts, Equiv.apply_symm_apply]
  exact t.plan.row_interval _

theorem return_order (i : slots x ⊕ slots y) :
    b.left (Trail.locate 0 (Trail.point D.scheme ((b.move r).read ((t.order.boundary) i).val.1)).2.2) =
      b.left ((p.pres.boundary) i).val.1 := by
  obtain ⟨s, he, hp⟩ := Option.map_eq_some_iff.mp (t.follows.mapped i).1
  rw [he, ← hp]
  rfl

theorem spec {V k V' k' : ℕ} (hx : D.scheme.Fits r.1 V k) (hy : b.target.Fits (b.data r) V' k')
    (hw : k < w) (hw' : k' < w) :
    SpanPlan.Spec p.pres t.order b.child t.shift (fun _ => 0) b.left (b.right ∘ t.shift)
      (b.sources w r) (b.targets w r) where
  parent s hs := by
    obtain ⟨i, rfl⟩ := (p.pres.border_pos _).mp hs
    rw [t.shifted]
    exact t.ancestor_owner i
  bits i := ⟨(t.shifted i).symm, (t.follows.mapped i).2.2.trans (Nat.zero_add _).symm⟩
  ordered _ _ _ _ _ h := h
  merged _ _ _ _ _ h := Or.inl h
  source s hs := by
    obtain ⟨i, rfl⟩ := (p.pres.border_pos _).mp hs
    rw [source_at, t.shifted]
    exact ⟨t.channel_eq i, put_at _ hx hw _, rfl⟩
  target s hs := by
    obtain ⟨i, rfl⟩ := (p.pres.border_pos _).mp hs
    rw [Function.comp_apply, t.shifted, target_at]
    refine ⟨rfl, (put_at _ hy hw' _).trans ?_, t.return_order i⟩
    rw [Scheme.len_at, Scheme.len_at]
    exact (t.follows.mapped i).2.1
  sourceCover v j hj := by
    obtain ⟨s, rfl, rfl⟩ := b.line_cover (D.scheme) (le_max_left ..) _ v j hj
    refine ⟨s, ?_, rfl, rfl⟩
    change 0 < (b.sources _ _ _ (b.left _)).2.1.val at hj
    rw [source_at] at hj
    exact hj.trans_eq (put_at _ hx hw s)
  targetCover v j hj := by
    obtain ⟨s, rfl, rfl⟩ := b.line_cover (b.target) (le_max_right ..) _ v j hj
    change 0 < (b.targets _ _ _ (b.right _)).2.1.val at hj
    rw [target_at] at hj
    obtain ⟨i, rfl⟩ := (t.order.border_pos s).mp (hj.trans_eq (put_at _ hy hw' s))
    refine ⟨((p.pres.boundary) i).val.1, (p.pres.border_pos _).mpr ⟨i, rfl⟩, ?_, ?_⟩
    · rw [t.shifted]
    · rw [Function.comp_apply, t.shifted]

end Trial
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Packing

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)
    (t : ∀ i, b.Trial (P.presents i) L) (W : Contraction.Prices F)

def groupCost :=
  b.programCost ((P.height + 1)) (W.fee b.tagDepth b.tagCap) (W.fee b.sheetDepth b.stack.width) +
    W.shipment b.target.format.width (P.template.scheme.m) P.volume P.height (b.target.m) (P.groupedVolume b) P.height
      b.suffixBits ((P.height + 1)) b.width

private theorem room (size : (P.template.scheme.m) + 5 * ((P.template.scheme.h - a)) + P.height + 4 ≤ W.w) :
    2 ^ b.suffixBits * ((max P.height P.height + 1) * (2 ^ (P.template.scheme.m) + 2 ^ (b.target.m))) < 2 ^ W.w := by
  have hm : (P.template.scheme.m) ≤ (b.target.m) := Nat.le_add_right ..
  have hq : P.height + 1 ≤ 2 ^ P.height := Nat.lt_two_pow_self
  rw [max_self]
  calc
    _ ≤ 2 ^ b.suffixBits * (2 ^ P.height * (2 ^ (b.target.m) + 2 ^ (b.target.m))) := by gcongr
    _ = 2 ^ (b.suffixBits + P.height + ((b.target.m) + 1)) := by rw [pow_add, pow_add, pow_succ]; ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by
      change ((P.template.scheme.h - a)) + 1 + P.height + ((P.template.scheme.m) + (((P.template.scheme.h - a)) + 1) + 1) < _; omega)

theorem grouped_compute (q : ℕ) (hd : P.template.scheme.d ≤ 4) (hm : 1 ≤ (P.template.scheme.m))
    (size : (P.template.scheme.m) + 5 * ((P.template.scheme.h - a)) + P.height + 4 ≤ W.w) :
    Assembly.Computes F (b.programArity ((P.height + 1))) (b.programKeys ((P.height + 1))) P.snapshot.port (P.grouped b t q).port
      (fun i : P.State × Val x × Val y => P.snapshot.encode i.1 i.2.1 i.2.2)
      (fun i => (P.grouped b t q).encode i.1 i.2.1 i.2.2) (fun _ => 1) (P.groupCost b W) := by
  have ok (i : P.State) : (P.presents i).pres.Supplies (t i).order (P.fits i) ((t i).fits (P.fits i))
      (b.script ((P.height + 1)) (P.data i)) := by
    have hx := P.fits i
    have hy := (t i).fits hx
    have hl := Nat.lt_succ_self P.height
    have h := ((t i).spec hx hy hl hl).supplies hx hy hl hl
    simp only [Template.Binning.child, Equiv.symm_apply_apply] at h
    exact h
  let u := b.programArity ((P.height + 1))
  let L : Set (Table F) := b.programKeys ((P.height + 1))
  have hu : 3 ≤ u := by unfold u Template.Binning.programArity; omega
  have hs : b.tagDepth ≤ W.w := by
    have hj := Nat.mul_le_mul_right ((P.template.scheme.h - a)) (show P.template.scheme.d + 1 ≤ 5 by omega)
    unfold Template.Binning.tagDepth
    omega
  have hc : b.sheetDepth ≤ W.w := by unfold Template.Binning.sheetDepth; omega
  have send := W.access (L := L) hu (hm.trans (Nat.le_add_right ..)) hs b.tagCap
  have take := W.access (L := L) hu (hm.trans (Nat.le_add_right ..)) hc b.stack.width
  have h := b.programs ((P.height + 1)) le_rfl (Set.Subset.rfl : L ⊆ L) send take P.data (fun i => (P.presents i).reciprocal)
  let X := P.State × Val x × Val y
  let src (i : X) := (P.snapshot.encode i.1 i.2.1 i.2.2).2
  let dst (i : X) := ((P.grouped b t q).encode i.1 i.2.1 i.2.2).2
  have move := W.ship (f := src) (g := dst) hu hm (hm.trans (Nat.le_add_right ..))
    (P.room b W size) (h.restrict (fun i : X => i.1)) (fun i v => (ok i.1).carries _ _ v)
  exact move

theorem grouped_transfer (q : ℕ) (hd : P.template.scheme.d ≤ 4) (hm : 1 ≤ (P.template.scheme.m))
    (size : (P.template.scheme.m) + 5 * ((P.template.scheme.h - a)) + P.height + 4 ≤ W.w) :
    Transforms F (b.programArity ((P.height + 1))) (b.programKeys ((P.height + 1))) P.snapshot (P.grouped b t q) (P.groupCost b W) := by
  exact Transforms.deterministic (fun i => i) (fun i => ((t i).eval q).symm)
    (P.grouped_compute b t W q hd hm size)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Packing
open Template.Binning

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ) (W : Contraction.Prices F)

private theorem core_budget {D : Template F} (b : D.Binning a H T R θ) (w p t : ℕ) :
    D.format.width + b.target.format.width + b.Flags.width + D.navCost a b.target.d ≤ b.programCost w p t := by
  have he := b.flags_bound
  change D.format.width + b.target.format.width + b.Flags.width + D.navCost a (D.childD a 5) ≤ _
  change b.Flags.width ≤ D.navCost a (D.childD a 5) at he
  unfold programCost Template.Binning.cost linkCost
  omega

private theorem payload_budget (size m V k m' V' p l n : ℕ) :
    (Fmt.payload m V k).width + (Fmt.payload m' V' k).width ≤ W.shipment size m V k m' V' k p l n := by
  refine le_trans ?_ (Nat.le_add_left (W.transferCost m V k m' V' k p) _)
  have h : 2 ≤ 500000 * ((102 + k) ^ 8 + W.W) :=
    (by decide : 2 ≤ 500000).trans (Nat.le_mul_of_pos_right _ (by positivity))
  unfold Contraction.Prices.transferCost
  rw [max_self]
  dsimp only
  calc
    _ ≤ (k + 1) * (2 * V) + (k + 1) * (2 * V') := Nat.add_le_add (Fmt.width_payload ..) (Fmt.width_payload ..)
    _ = 2 * (k + 1) * (V + V') := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h (Nat.le_self_pow (by decide) _))
      ((Nat.le_add_left _ _).trans (Nat.le_add_right ..))

theorem group_budget : P.template.format.width + b.target.format.width + b.Flags.width +
    P.template.navCost a b.target.d + (Fmt.payload P.template.scheme.m P.volume P.height).width +
    (Fmt.payload b.target.m (P.groupedVolume b) P.height).width ≤ P.groupCost b W := by
  rw [add_assoc]
  exact Nat.add_le_add (core_budget b _ _ _) (payload_budget W _ _ _ _ _ _ _ _ _)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Packing

variable {F : Type} [Field F]

private theorem with_status {I : Type*} {X Y C D E : Format}
    {x : I → X.obj} {y : I → Y.obj} {c : I → C.obj} {d : I → D.obj} {f : X.obj → E.obj}
    {w k u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (h : Assembly.Computes F u L (X.pair Y) (C.pair D) (fun i => (x i, y i)) (fun i => (c i, d i)) (fun _ => 1) w)
    (g : Circuit F X E f (200 * k))
    (hw : X.width + C.width + E.width + k + Y.width + D.width ≤ w) :
    Assembly.Computes F u L (X.pair Y) (C.pair (E.pair D)) (fun i => (x i, y i))
      (fun i => (c i, f (x i), d i)) (fun _ => 1) (1000 * w) := by
  have pr : Circuit F (X.pair Y) X Prod.fst ((X.pair Y).width + 2 * X.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  let A := (C.pair D).pair E
  let B := C.pair (E.pair D)
  have post : Circuit F A B (fun i => (i.1.1, i.2, i.1.2)) (A.width + 2 * B.width) := by
    let q : B.pins → A.pins
      | .inl i => .inl (.inl i)
      | .inr (.inl i) => .inr i
      | .inr (.inr i) => .inl (.inr i)
    refine Circuit.project q ?_
    rintro v (i|j|l) <;> rfl
  have status := Computes.of_map (L := L) (x := fun i => (x i, y i)) (y := f ∘ x)
    (Map.circuit hu (pr.comp g)) (fun _ => rfl)
  have h' := (h.pair hu status).comp
    (Computes.of_map (y := fun i => (c i, f (x i), d i)) (Map.circuit hu post) (fun _ => rfl))
  simp only [one_mul] at h'
  refine h'.mono ?_
  simp only [A, B, Format.width_pair]
  omega

variable {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)
    (t : ∀ i, b.Trial (P.presents i) L) (W : Contraction.Prices F)

abbrev maskedCost := 1000 * P.groupCost b W

theorem masked_transfer (q : ℕ) (hd : P.template.scheme.d ≤ 4) (hm : 1 ≤ P.template.scheme.m)
    (size : P.template.scheme.m + 5 * (P.template.scheme.h - a) + P.height + 4 ≤ W.w) :
    Transforms F (b.programArity (P.height + 1)) (b.programKeys (P.height + 1))
      P.snapshot (P.masked b t q) (P.maskedCost b W) := by
  have hu : 3 ≤ b.programArity (P.height + 1) := by unfold Template.Binning.programArity; omega
  let I := P.State × Val x × Val y
  have h := with_status (I := I) (x := fun i => P.data i.1)
    (y := fun i => (P.snapshot.encode i.1 i.2.1 i.2.2).2)
    (c := fun i => b.data (P.data i.1))
    (d := fun i => ((P.grouped b t q).encode i.1 i.2.1 i.2.2).2)
    hu (P.grouped_compute b t W q hd hm size) b.status_net (P.group_budget b W)
  exact Transforms.deterministic (fun i => i) (fun i => ((t i).eval q).symm) h

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly Assembly.Template
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ : ℝ}

theorem Assembly.Template.Binning.key_arity {D : Template F} (b : D.Binning a H T R θ) (w : ℕ)
    {t : Table F} (ht : t ∈ b.programKeys w) : Processor.arity t ≤ b.programArity w := by
  simp only [programKeys, keys, Finset.mem_insert] at ht
  rcases ht with rfl|rfl|rfl|ht
  · simp only [Processor.arity, sendGate, weightTable, lookup, wd_word, programArity, sendArity]; omega
  · simp only [Processor.arity, takeGate, weightTable, lookup, wd_word, programArity, takeArity]; omega
  · simp only [Processor.arity, gate, weightTable, lookup, wd_word, programArity, arity]; omega
  · have h : Processor.arity t ≤ b.tagArity := Group.arity_keys F ht
    unfold programArity arity; omega

namespace Rounds.Layer

abbrev grouping (P : Layer F x y) (b : P.template.Binning a H T R θ) (W : Contraction.Prices F)
    (hd : P.template.scheme.d ≤ 4) (hk : P.template.scheme.k = 0) : Binning.Rate.Case :=
  ⟨F, P.template, a, H, T, R, θ, b, W, P.height, hd, hk⟩

theorem grouped_bound : ∃ k : ℕ, ∀ (F : Type) [Field F] (x y : Wire) (a H T R : ℕ) (θ : ℝ)
    (P : Layer F x y) (b : P.template.Binning a H T R θ) (W : Contraction.Prices F)
    (hd : P.template.scheme.d ≤ 4) (hk : P.template.scheme.k = 0),
    P.volume = 2 ^ P.template.scheme.m + wd x + wd y →
    let i := P.grouping b W hd hk
    b.programArity (P.height + 1) ≤ i.short ^ k ∧
      P.groupCost b W ≤ 2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k + (wd x + wd y) * i.bitBase ^ k := by
  obtain ⟨k, h⟩ := Binning.Rate.total
  refine ⟨k, ?_⟩
  intro F _ x y a H T R θ P b W hd hk hv i
  unfold groupCost groupedVolume
  rw [hv, add_assoc (2 ^ P.template.scheme.m), add_assoc (2 ^ b.target.m)]
  have hj := h i (wd x + wd y)
  simp only [i, grouping] at hj
  exact hj

private theorem enlarge (n k : ℕ) (h : 2 ≤ n) : 1000 * n ^ k ≤ n ^ (k + 10) := by
  rw [pow_add, mul_comm (n ^ k)]
  exact Nat.mul_le_mul_right _ ((by decide : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left h 10))

theorem masked_bound : ∃ k : ℕ, ∀ (F : Type) [Field F] (x y : Wire) (a H T R : ℕ) (θ : ℝ)
    (P : Layer F x y) (b : P.template.Binning a H T R θ) (W : Contraction.Prices F)
    (hd : P.template.scheme.d ≤ 4) (hk : P.template.scheme.k = 0),
    P.volume = 2 ^ P.template.scheme.m + wd x + wd y →
    let i := P.grouping b W hd hk
    b.programArity (P.height + 1) ≤ i.short ^ k ∧
      P.maskedCost b W ≤ 2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k + (wd x + wd y) * i.bitBase ^ k := by
  obtain ⟨k, h⟩ := grouped_bound
  refine ⟨k + 10, ?_⟩
  intro F _ x y a H T R θ P b W hd hk hv i
  obtain ⟨ha, hc⟩ := h F x y a H T R θ P b W hd hk hv
  refine ⟨ha.trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) i.short_two) (Nat.le_add_right ..)), ?_⟩
  calc
    _ ≤ 1000 * (2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k + (wd x + wd y) * i.bitBase ^ k) :=
      Nat.mul_le_mul_left _ hc
    _ = 2 ^ i.m * (1000 * i.long ^ k) + 2 ^ (i.m + i.h) * (1000 * i.short ^ k) + (wd x + wd y) * (1000 * i.bitBase ^ k) := by ring
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (enlarge _ k i.long_two))
      (Nat.mul_le_mul_left _ (enlarge _ k i.short_two))) (Nat.mul_le_mul_left _ (enlarge _ k i.bitBase_two))

end Rounds.Layer
end OAI.LinearAlgebra.MatrixExponent
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
    {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
    (S : Sharing C a b Y) {h D T R g k : ℕ} {W : ℝ} {P : Input F a b h D T R g W}

omit [Field F] [Fintype E] [Fintype K] in
theorem push_home (f : S.Position → ℝ) (v : V) :
    push S.home f v = (∑ i, f (.inl (.inl ⟨v, i⟩))) +
      (f (.inl (.inr (.inl v))) + f (.inl (.inr (.inr v)))) +
      ((∑ i, f (.inr (.inl (v, i)))) + ∑ i, f (.inr (.inr (v, i)))) := by
  unfold push
  simp only [Fintype.sum_sum_type, home, Grid.point]
  change (∑ i : Place C, if i.1 = v then f (.inl (.inl i)) else 0) +
      ((∑ x, if x = v then f (.inl (.inr (.inl x))) else 0) +
       (∑ x, if x = v then f (.inl (.inr (.inr x))) else 0)) +
      (push Prod.fst (fun x => f (.inr (.inl x))) v + push Prod.fst (fun x => f (.inr (.inr x))) v) = _
  rw [sum_place, push_fst, push_fst]
  simp

omit [Fintype V] in
private theorem distribute {I : Type} [Fintype I] (v : V) (f : I → V) (y : I → Fin M → ℕ)
    (x : I → ℝ) (hb : ∀ i, (∑ j, (y i j : ℝ)) ≤ x i) :
    (∑ j, ((∑ i, if f i = v then y i j else 0 : ℕ) : ℝ)) ≤ push f x v := by
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  by_cases h : f i = v <;> simp [h, hb]

variable {e : E → ℕ} (p : Profile C e) (L : ℕ) (v : V)

private theorem chambers :
    (∑ j, ((((S.backdrop.emitted p L))).arity (.inr (.inl (v, j))) : ℝ)) + (∑ j, ((((S.backdrop.emitted p L))).arity (.inr (.inr (v, j))) : ℝ)) ≤
      S.backdrop.chamberLoad e v := by
  have hm (f : E → V) := distribute v f (fun i j => p.widths.seam (i, j)) (seamWidth C e)
    (fun i => Chunk.total_width r (p.1 (.inl i)))
  have ha := distribute v Sigma.fst (fun i j => p.widths.leg (.inl (i, j)))
    (fun i => proxy M r (item C i).a) (fun i => Chunk.total_width r (p.1 (.inr i)))
  have hb := distribute v Sigma.fst (fun i j => p.widths.leg (.inr (i, j)))
    (fun i => proxy M t (item C i).b) (fun i => Chunk.total_width t (p.2 i))
  have he : push Sigma.fst (legWidth C) v = push Sigma.fst (fun i => proxy M r (item C i).a) v +
      push Sigma.fst (fun i => proxy M t (item C i).b) v := by
    simp only [push, legWidth, ← sum_add_distrib, ite_add_ite, add_zero]
  simp only [S.backdrop.chamberA p L v, S.backdrop.chamberB p L v, Nat.cast_add, sum_add_distrib, Backdrop.chamberLoad, he]
  rw [add_assoc]
  exact add_le_add (add_le_add (hm _) (hm _)) (add_le_add ha hb)

theorem cell_emitted :
    push S.home (fun i => ((((S.backdrop.emitted p L))).arity i : ℝ)) v ≤ 3 * S.ordinaryLoad v +
      (∑ i, S.stationLoad ⟨v, i⟩) + S.backdrop.chamberLoad e v := by
  have ar (i : Place C) : ((((S.backdrop.emitted p L))).arity (.inl (.inl i)) : ℝ) ≤
      S.stationLoad i + (∑ k ∈ S.reads i, Y.width k : ℕ) := by
    have h := S.backdrop.station_le p L (.inl i)
    have hp : push S.backdrop.owner (legWidth C) (.inl i) = legWidth C i := by simp [push]
    rw [hp, arity_item] at h
    unfold stationLoad exteriorLoad
    push_cast at h ⊢
    linarith only [h]
  have hi := sum_le_sum (s:=univ) (fun i _ => ar ⟨v, i⟩)
  rw [sum_add_distrib] at hi
  have hg : (∑ i, ∑ k ∈ S.reads ⟨v, i⟩, Y.width k) ≤ S.ordinaryLoad v := by
    unfold ordinaryLoad
    rw [sum_place]
    exact Nat.le_add_left ..
  have hg' := (Nat.cast_le (α:=ℝ)).mpr hg
  rw [Nat.cast_sum] at hg'
  have ht := S.hubs_load p L (.inl v)
  have hu := S.hubs_load p L (.inr v)
  simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at ht hu
  rw [push_home]
  linarith only [hi, hg', ht, hu, S.chambers p L v]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
    {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
    (S : Sharing C a b Y) {h D T R g k : ℕ} {W : ℝ} {P : Input F a b h D T R g W}

variable {S} (G : S.Geo P k)

def Geo.collectorCount (v : V) := Fintype.card {i : Fin (C v).stations.length // G.frozen ⟨v, i⟩}

omit [Field F] [Fintype E] [Fintype K] in
theorem Geo.sum_collectorCount : ∑ v, G.collectorCount v = Fintype.card {i // G.frozen i} := by
  simp only [collectorCount, Fintype.card_subtype, card_eq_sum_ones, sum_filter, Fintype.sum_sigma]

namespace Geo.Raw
open SphereScale (Scales size budget q)

variable {G} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop} {ℓ L B m : ℕ}
  (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D)

include hr s ha hb hM

omit [Field F] [Fintype K] in
private theorem mobile_legs (v : V) :
    (∑ j, if G.frozen ⟨v, j⟩ then 0 else legWidth C ⟨v, j⟩) ≤ 2 * (budget g : ℝ) ^ 2 * D * T := by
  let f (i : Place C) := if G.frozen i then 0 else legWidth C i
  have hf (i : Place C) : f i ≤ legWidth C i := by
    unfold f
    split_ifs <;> first | exact legWidth_nonneg .. | rfl
  have hh := site_load hr s ha hb hM v f hf ((D : ℝ) ^ 3 * (T / (q ℓ D : ℝ))) (by positivity)
    (fun i _ => by unfold f; split_ifs with hi; positivity; exact hr.residue_le s ha hb hM i hi)
  have he : (D : ℝ) ^ 5 * ((D : ℝ) ^ 3 * (T / (q ℓ D : ℝ))) ≤ T := by
    rw [← mul_assoc, ← pow_add]
    exact (room s.Dpos (by decide)).trans
      (div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast s.Dpos)))
  have hp : 1 ≤ (budget g : ℝ) ^ 2 * D := by
    have : 1 ≤ budget g ^ 2 * D :=
      Nat.mul_pos (pow_pos (by have := SphereScale.budget_large g; omega) _) s.Dpos
    exact_mod_cast this
  change (∑ j, f ⟨v, j⟩) ≤ _
  linarith only [hh, he, mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg T)]

theorem cell_legs (v : V) :
    (∑ i, S.stationLoad ⟨v, i⟩) + S.backdrop.chamberLoad e v ≤
      (9 * (budget g : ℝ) ^ 2 + 21 * budget g * G.collectorCount v) * D * T := by
  let cost : ℝ := 21 * budget g * D * T
  have single (i : Place C) : S.stationLoad i + legWidth C i ≤
      2 * (if G.frozen i then 0 else legWidth C i) + if G.frozen i then cost else 0 := by
    unfold stationLoad
    by_cases hi : G.frozen i
    · have ht : (S.exteriorLoad i : ℝ) ≤ budget g * (D : ℝ) * T := by exact_mod_cast hr.exterior i hi
      rw [ite_eq_left hi, ite_eq_left hi]
      unfold cost
      linarith only [ht, hr.leg_le s ha hb hM i]
    · have hl j : S.left j ≠ i := fun he => hi (he ▸ G.left j)
      have hh j : S.right j ≠ i := fun he => hi (he ▸ G.right j)
      simp [hi, exteriorLoad, hl, hh, two_mul]
  have hi := sum_le_sum (s:=univ) (fun i _ => single ⟨v, i⟩)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hi
  have cnt : (∑ j, if G.frozen ⟨v, j⟩ then cost else 0) = G.collectorCount v * cost := by
    simp [collectorCount, Fintype.card_subtype, ← sum_filter]
  rw [cnt] at hi
  unfold cost at hi
  change _ + (push S.src _ v + push S.dst _ v + push Sigma.fst (legWidth C) v) ≤ _
  rw [show push Sigma.fst (legWidth C) v = ∑ i, legWidth C ⟨v, i⟩ from sum_place _ _]
  linarith only [hi, seam_load hr s ha hM v, hr.mobile_legs s ha hb hM v]

end Geo.Raw
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
open Packing Finset
open scoped Classical

variable {F V I : Type} [Field F] {a b : Wire} {d : ℕ}
    {G : Bundled F a b} {T : Trie V d} (H : Fanout G T I)

private theorem per_depth (v : G.V) (j : Fin (d + 1)) :
    (∑ t : Address d, H.route.net.arity (.inr (v, j, t))) ≤ 2 * G.arity v := by
  have side (f g : G.E → G.V) :
      (∑ t : Address d, ∑ e, if H.side (f e) (g e) j = (v, j, t) then G.width e else 0) =
        ∑ e, if f e = v then G.width e else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    by_cases he : f e = v <;> simp [Fanout.side, he]
  simp_rw [Routes.relay_arity, hits]
  rw [← mul_sum, sum_add_distrib, side, side]
  unfold Bundled.arity
  omega

theorem push_root {X : Type} [Fintype X] (f : Node X d → ℝ) (x : X) :
    push Print.root f x = f (.inl x) + ∑ j, ∑ t, f (.inr (x, j, t)) := by
  unfold push Print.root
  rw [Fintype.sum_sum_type]
  change (∑ j, if j = x then f (.inl j) else 0) + push Prod.fst (fun i => f (.inr i)) x = _
  rw [push_fst, Fintype.sum_prod_type]
  simp

theorem charge_at_root (u : ℕ) (v : G.V) :
    push Print.root (fun z => (H.route.net.arity z : ℝ) + u) v ≤
      (2 * (d + 1) + 1 : ℕ) * (G.arity v : ℝ) + (1 + (d + 1) * 2 ^ d : ℕ) * (u : ℝ) := by
  rw [push_root, Routes.old_arity]
  have hd (j : Fin (d + 1)) :
      (∑ t : Address d, ((H.route.net.arity (.inr (v, j, t)) : ℝ) + u)) ≤ 2 * G.arity v + 2 ^ d * u := by
    have hh : (∑ t : Address d, (H.route.net.arity (.inr (v, j, t)) : ℝ)) ≤ 2 * G.arity v := by
      exact_mod_cast H.per_depth v j
    rw [sum_add_distrib]
    simpa only [sum_const, card_univ, Address, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using add_le_add_left hh ((2 : ℝ) ^ d * u)
  have ht := sum_le_sum (s:=univ) (fun j _ => hd j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  push_cast at ht ⊢
  linarith only [ht]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
open Packing Finset
open scoped Classical

variable {F V I X : Type} [Field F] {a b : Wire} {c d D T u : ℕ}
    {G : Bundled F a b} {J : Trie V (c * d)} (H : Fanout G J I)

private theorem affine_sum {Y : Type} [Fintype Y] (f : Y → X) (g : Y → ℝ) (A B : ℝ) (x : X) :
    push f (fun v => A * (g v + B)) x = A * (push f g x + push f (fun _ => 1) x * B) := by
  simp only [push, sum_mul, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro v _
  by_cases h : f v = x <;> simp [h]

theorem charge_cell (hD : D = 2 ^ d) (home : G.V → X) (x : X) (M : ℝ)
    (count : push home (fun _ => 1) x ≤ (D : ℝ) ^ c)
    (mass : push home (fun t => (G.arity t : ℝ)) x ≤ M)
    (deg : ∀ v, G.degree v ≤ D ^ c) (pad : (u : ℝ) * ((D : ℝ) ^ c) ^ 3 ≤ T) :
    push (home ∘ Print.root) (fun v => ((H.pad u).route.net.arity v : ℝ) + u) x ≤
      (2 * ((c : ℝ) * d + 1) + 1) * (M + 2 * T) := by
  let B := (D : ℝ) ^ c
  let A := 2 * ((c : ℝ) * d + 1) + 1
  have b : 1 ≤ B := one_le_pow₀ (by rw [hD]; exact_mod_cast (Nat.two_pow_pos d))
  have eq : (2 : ℝ) ^ (c * d) = B := by unfold B; rw [hD, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
  have slots : 1 + ((c : ℝ) * d + 1) * B ≤ A * B := by
    unfold A
    linarith only [b, show 0 ≤ (c : ℝ) * d * B by positivity]
  have atRoot (i : G.V) :
      push Print.root (fun v => ((H.pad u).route.net.arity v : ℝ) + u) i ≤ A * ((G.arity i : ℝ) + 2 * u * B) := by
    have hb := (H.pad u).charge_at_root u i
    push_cast at hb
    rw [eq] at hb
    have ht : ((G.pad u).arity i : ℝ) ≤ G.arity i + u * B := by
      have hn := (G.arity_pad u i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left u (deg i)) _)
      unfold B
      exact_mod_cast hn
    calc
      _ ≤ A * (G.arity i + u * B) + A * B * u := hb.trans (add_le_add
        (mul_le_mul_of_nonneg_left ht (by positivity))
        (mul_le_mul_of_nonneg_right slots (by positivity)))
      _ = _ := by ring
  rw [← push_comp]
  refine (push_le_push home atRoot x).trans ?_
  rw [affine_sum]
  have cheap : (u : ℝ) * B ^ 2 ≤ T := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ b (by decide : 2 ≤ 3)) (by positivity)).trans pad
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add mass ((mul_le_mul_of_nonneg_right count (by positivity)).trans (by
    change B * (2 * u * B) ≤ _
    linarith only [cheap]))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
    {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
    (S : Sharing C a b Y) {h D T R g k : ℕ} {W : ℝ} {P : Input F a b h D T R g W}

variable {S} (G : S.Geo P k)

omit [Field F] [Fintype E] [Fintype K] in
include G in
theorem Geo.home_count (hd : 4 ≤ D) (v : V) :
    push S.home (fun _ => 1) v ≤ (D : ℝ) ^ radius k := by
  rw [push_home]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin]
  have hc : (C v).stations.length + (1 + 1) + (M + M) ≤ 6 * D ^ k := by
    have := G.count v
    have := G.chunks
    have := pow_pos (show 0 < D by omega) k
    omega
  have hh : 6 * D ^ k ≤ D ^ radius k := (Nat.mul_le_mul (by decide : 6 ≤ 64)
    (Nat.le_self_pow (by decide : 3 ≠ 0) _)).trans (Geo.polynomial hd k)
  exact_mod_cast hc.trans hh

namespace Geo.Raw
open SphereScale (Scales budget)
variable {G} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop} {ℓ L B m d u : ℕ}
    (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
    (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D) (hk : k = allocation g ℓ)
    (hD : D = 2 ^ d) (hd : 4 ≤ D) (p : Profile C e) (v : V)

include hr s ha hb hM hk in
private theorem before_routing :
    push S.home (fun i => ((((S.backdrop.emitted p L))).arity i : ℝ)) v + 2 * T ≤ ((radius k) : ℝ) * (1 + G.collectorCount v) * D * T := by
  have ordinary : (S.ordinaryLoad v : ℝ) ≤ T :=
    (hr.ordinary_small s v).trans (div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast s.Dpos)))
  have leg := hr.cell_legs s ha hb hM v
  have total := S.cell_emitted p L v
  let f := (G.collectorCount v : ℝ)
  have coef : 5 + 9 * (budget g : ℝ) ^ 2 + 21 * budget g * f ≤ ((radius k) : ℝ) * (1 + f) := by
    simp only [hk, radius, allocation, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hcoef := mul_le_mul_of_nonneg_right coef (show 0 ≤ (D : ℝ) * T by positivity)
  have hscale : (T : ℝ) ≤ D * T := le_mul_of_one_le_left (by positivity) (by exact_mod_cast s.Dpos)
  unfold f at hcoef
  linarith only [hcoef, hscale, leg, total, ordinary]

include hr s ha hb hM hk in
theorem routed_cell (hu : u * D ^ (Fanout.exponent (radius k) ℓ) ≤ T) :
    push (S.home ∘ Print.root) (fun i => ((((G.layout hD hd p L)).pad u).route.net.arity i : ℝ) + u) v ≤
      ((Fanout.exponent (radius k) ℓ) : ℝ) * (1 + G.collectorCount v) * D * T * (1 + (d : ℝ)) ^ 2 := by
  have deg := (G.caps hD hd (hr.budgets s ha hb hM hk.ge d) p L).degree
  have hp := (Fanout.padding_budget hd le_rfl hu).1
  have hs := ((G.layout hD hd p L)).charge_cell hD S.home v _ (G.home_count hd v) le_rfl deg hp
  refine hs.trans ?_
  have coef : (2 * (((radius k) : ℝ) * d + 1) + 1) * (radius k) ≤ ((Fanout.exponent (radius k) ℓ) : ℝ) * (1 + (d : ℝ)) ^ 2 := by
    simp only [Fanout.exponent, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    apply sub_nonneg.mp
    ring_nf
    positivity
  calc
    _ ≤ (2 * (((radius k) : ℝ) * d + 1) + 1) * (((radius k) : ℝ) * (1 + G.collectorCount v) * D * T) :=
      mul_le_mul_of_nonneg_left (hr.before_routing s ha hb hM hk p v) (by positivity)
    _ = ((2 * (((radius k) : ℝ) * d + 1) + 1) * (radius k)) * ((1 + G.collectorCount v) * D * T) := by ring
    _ ≤ (((Fanout.exponent (radius k) ℓ) : ℝ) * (1 + (d : ℝ)) ^ 2) * ((1 + G.collectorCount v) * D * T) :=
      mul_le_mul_of_nonneg_right coef (by positivity)
    _ = _ := by ring

end Geo.Raw
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

open Packing
variable {σ b c : ℕ} {thin : Layout.Place s.scene.cell → Prop} {selector : Key P.Occupied s.hidden → Prop}

omit [Finite K] in
theorem cell_charge (hh : G.Raw σ j b c s.scene.level thin selector) (sc : SphereScale.Scales g σ D T j b c)
    (ha : M * r = c * b) (hb : M * t = c) (hM : M = SphereScale.chunks σ D) (hk : k = Sharing.allocation g σ)
    (hu : u * D ^ (Input.terminalExponent g σ) ≤ T) (v : P.Occupied) :
    push (((Key.share s Q)).home ∘ Print.root) (B.term p).charge v ≤
      (Input.terminalExponent g σ : ℝ) * (1 + G.collectorCount v) * D * T * (1 + (n : ℝ)) ^ 2 := by
  subst k
  exact hh.routed_cell sc ha hb hM rfl U.dyadic U.large p v hu

omit [Finite K] in
theorem collectorCount_eq (v : P.Occupied) :
    G.collectorCount v = Fintype.card {i : (B.term p).freeze.Fixed // ((Key.share s Q)).home (Print.root i.val) = v} := by
  let C := {i : Fin (s.scene.cell v).stations.length // G.frozen ⟨v, i⟩}
  let I := {i : (B.term p).freeze.Fixed // ((Key.share s Q)).home (Print.root i.val) = v}
  let f : C → I := fun i =>
    ⟨⟨.inl (.inl (.inl ⟨v, i.val⟩)), (G.fixed_item U.dyadic U.large p j _).mpr i.property⟩, rfl⟩
  refine Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro a b he
    have e := congrArg (fun x : I => x.val.val) he
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj e)))).2)
  · rintro ⟨⟨i|r, hi⟩, hv⟩
    · rcases i with ((⟨a, z⟩|s|s)|s|s)
      · change a = v at hv
        subst a
        exact ⟨⟨z, (G.fixed_item U.dyadic U.large p j _).mp hi⟩, rfl⟩
      all_goals exact False.elim hi
    · exact False.elim hi

end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj}
    {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)

private theorem exterior_sum (v : G.V) :
    Packing.exterior G id v = ∑ s : B S.e,
      if S.peer r (p.vertex v, s) = none then S.width r (p.vertex v, s) else 0 := by
  let f (e : G.End) := if G.station e = v ∧ S.peer r (p.toSeating.ends e).1 = none then 1 else 0
  have hin (e : G.E) : S.peer r (p.toSeating.ends (.inl (.inr e))).1 ≠ none := by
    rw [(p.internal e).1]; simp
  have hout (e : G.E) : S.peer r (p.toSeating.ends (.inr (.inr e))).1 ≠ none := by
    rw [(p.proper _ _ (p.internal e).1).1]; simp
  have h : ∑ e, f e = Packing.exterior G id v := by
    simp only [Diagram.End, Fintype.sum_sum_type, f, p.input, p.output, hin, hout, and_true,
      and_false, ↓reduceIte, sum_const_zero, add_zero]
    simp only [Diagram.station, Packing.exterior, Fintype.card_subtype, card_filter, id_eq]
    rfl
  rw [← h, ← G.portEquiv.sum_comp, Fintype.sum_sigma, Fintype.sum_eq_single v]
  · let c (t : S.LocalPin r (p.vertex v)) := if S.peer r (p.vertex v, t.1) = none then 1 else 0
    have hc (t : G.Port v) : f (G.portEquiv ⟨v, t⟩) = c (p.pin v t) := by
      simp only [f, G.station_port, true_and, p.toSeating.ends_at]
      rfl
    simp only [hc]
    rw [(p.pin v).sum_comp c, Fintype.sum_sigma]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : S.peer r (p.vertex v, s) = none <;> simp [c, h]
  · intro u hu
    exact sum_eq_zero fun t _ => by simp [f, G.station_port, hu]

theorem arity_links (u : ℕ) (v : G.V)
    (uniform : ∀ i : S.Span, (S.peer r i).isSome → S.width r i = u) :
    (univ.filter fun s : B S.e => (S.peer r (p.vertex v, s)).isSome).card * u +
      Packing.exterior G id v = G.arity v := by
  have h : G.arity v = ∑ s : B S.e, S.width r (p.vertex v, s) := by
    simpa only [Diagram.arity, Diagram.Port, Fintype.card_sum, card_slots, Fintype.card_sigma,
      Fintype.card_fin] using Fintype.card_congr (p.pin v)
  rw [h, p.exterior_sum, ← Nat.nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  cases he : S.peer r (p.vertex v, s) with
  | none => simp
  | some q => simp [uniform _ (by rw [he]; rfl)]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo
open Finset Rounds
open SphereScale (Scales size chunks)
open scoped Classical

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k σ L B m u n : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} (sc : Scales g σ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks σ D)

private theorem squares (x y z : ℝ) : (4 * x + 4 * y + 4 * z) ^ 2 ≤ 48 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

include sc in
private theorem rate (x y : ℕ) :
    (m : ℝ) * B * x + m * y ≤ T / ((L : ℝ) * size σ D) * (L * x + y) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr sc.pos
  have hs : (0 : ℝ) < size σ D := Nat.cast_pos.mpr sc.apos
  have hl : (L : ℝ) ≤ B := by exact_mod_cast (sc.block ▸ Nat.le_mul_of_pos_right L (pow_pos sc.qpos 4))
  have ht : (m : ℝ) * B * size σ D ≤ T := by exact_mod_cast sc.lower
  calc
    _ ≤ ((m : ℝ) * B / L) * (L * x + y) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL]
      linarith only [mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ m * y by positivity)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_div_iff₀ hL (mul_pos hL hs)]
      linarith only [mul_le_mul_of_nonneg_right ht hL.le]

private theorem margin (D c σ u T : ℕ) (hd : 4 ≤ D)
    (hs : u * D ^ (Fanout.exponent c σ) ≤ T) : (u : ℝ) * ((D : ℝ) ^ c + 1) ≤ T / (D : ℝ) ^ 2 := by
  have hh : c + 3 ≤ Fanout.exponent c σ := by
    have h := Nat.le_self_pow (by decide : 2 ≠ 0) (c + σ + 1)
    unfold Fanout.exponent; omega
  have ht : u * D ^ (c + 3) ≤ T := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hh)).trans hs
  have hp : (1 : ℝ) ≤ (D : ℝ) ^ c := one_le_pow₀ (by exact_mod_cast (show 1 ≤ D by omega))
  refine (le_div_iff₀ (by positivity)).mpr (le_trans ?_ (show (u : ℝ) * D ^ (c + 3) ≤ T by exact_mod_cast ht))
  have hd' : (2 : ℝ) ≤ D := by exact_mod_cast (show 2 ≤ D by omega)
  have he : (D : ℝ) ^ c + 1 ≤ (D : ℝ) ^ c * D := by
    linarith only [hp, mul_le_mul_of_nonneg_left hd' (zero_le_one.trans hp)]
  rw [show c + 3 = (c + 1) + 2 by omega, pow_add, pow_succ (D : ℝ) c, ← mul_assoc]
  gcongr

include sc ha hb hM in
theorem internal_square (hD : D = 2 ^ n) (hd : 4 ≤ D) (hbud : G.Budgets n σ e) (p : Profile C e)
    (hs : u * D ^ (Fanout.exponent (radius k) σ) ≤ T) (i : Place C) {x : ℝ} (hx : 0 ≤ x)
    (he : x + S.exteriorLoad i ≤ (((S.backdrop.emitted p L).pad u).arity (.inl (.inl i)) : ℝ) + u) :
    x ^ 2 ≤ 48 * (T / ((L : ℝ) * size σ D) * (energyAt C L i : ℝ) + ((T : ℝ) / D ^ 2) ^ 2) := by
  let E := S.backdrop.emitted p L
  let j : E.V := .inl (.inl i)
  have hp : (E.pad u).arity j ≤ E.arity j + u * D ^ (radius k) :=
    (E.arity_pad u j).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ((G.caps hD hd hbud p L).degree j)) _)
  have ht : ((E.pad u).arity j : ℝ) + u ≤ E.arity j + T / (D : ℝ) ^ 2 := by
    have he' : ((E.pad u).arity j : ℝ) ≤ E.arity j + u * (D : ℝ) ^ (radius k) := by exact_mod_cast hp
    linarith only [he', margin D _ _ _ _ hd hs]
  have ho : (S.ordinaryLoad i.1 : ℝ) ≤ T / (D : ℝ) ^ 2 := (hbud.ordinary _).trans (by
    gcongr
    · exact_mod_cast (show 1 ≤ D by omega)
    · omega)
  have hc : (M : ℝ) ≤ T / (D : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right _ (hM ▸ sc.smallM)).trans sc.smallR
  have hload : (E.arity j : ℝ) ≤ S.exteriorLoad i + legWidth C i + S.ordinaryLoad i.1 := S.item_load p L i
  rw [Raw.leg_eq ha hb] at hload
  let A := Real.sqrt ((m : ℝ) * B * (item C i).a)
  let B' := Real.sqrt ((m : ℝ) * (item C i).b)
  have hi : x ≤ 4 * A + 4 * B' + 4 * (T / (D : ℝ) ^ 2) := by
    change x + S.exteriorLoad i ≤ ((E.pad u).arity j : ℝ) + u at he
    unfold A B'; linarith only [he, ht, hload, hc, ho]
  refine ((pow_le_pow_left₀ hx hi 2).trans (squares ..)).trans ?_
  unfold A B' energyAt
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (rate sc _ _) _) (by norm_num)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Ledger
open Finset Surface
open scoped Classical

variable {V : Type} [Fintype V] {I : V → Type} [∀ v, Fintype (I v)]

theorem fiber {A : Type} [AddCommMonoid A] (frozen : Sigma I → Prop)
    [DecidablePred frozen] (f : {i // frozen i} → A) (v : V) :
    (∑ i, if i.val.1 = v then f i else 0) =
      ∑ j : {j : I v // frozen ⟨v, j⟩}, f ⟨⟨v, j.val⟩, j.property⟩ := by
  let eq : (Σ v, {j : I v // frozen ⟨v, j⟩}) ≃ {i // frozen i} := {
    toFun := fun t => ⟨⟨t.1, t.2.val⟩, t.2.property⟩
    invFun := fun t => ⟨t.val.1, ⟨t.val.2, t.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← eq.sum_comp, Fintype.sum_sigma, sum_eq_single v]
  · exact sum_congr rfl fun _ _ => ite_eq_left rfl
  · intro i _ hi
    exact sum_eq_zero fun _ _ => ite_eq_right hi
  · simp

variable {F Z E X : Type} {r t : ℕ} (s : Stage F r t Z V E X) (j : ℕ)
    (frozen : Layout.Place s.scene.cell → Prop)

omit [Fintype V] in
theorem collected (v : V) (hf : ∀ i, frozen i → (Layout.item s.scene.cell i).label.role = .collector) :
    (∑ i : {i : Fin (s.scene.cell v).stations.length // frozen ⟨v, i⟩},
      energyOf j (Layout.item s.scene.cell ⟨v, i.val⟩)) ≤ s.tally j Role.collected v := by
  let f (a : s.St) := a.label.role.collected (energyOf j a)
  have he : s.tally j Role.collected v = ∑ i, f ((s.scene.cell v).stations.get i) := by
    rw [← List.sum_ofFn]
    change _ = (List.ofFn (f ∘ (s.scene.cell v).stations.get)).sum
    rw [← List.map_ofFn, List.ofFn_get]
    rfl
  rw [he]
  let t := univ.filter (fun i => frozen ⟨v, i⟩)
  refine le_trans ?_ (sum_le_sum_of_subset (subset_univ t))
  rw [sum_subtype t (fun _ => mem_filter_univ _) (fun i => f ((s.scene.cell v).stations.get i))]
  apply sum_le_sum
  intro i _
  change _ ≤ (Layout.item s.scene.cell ⟨v, i.val⟩).label.role.collected _
  rw [hf _ i.property]; rfl

theorem charges {A : Type} [Fintype A] (f E : A → ℝ) (T D L x : ℝ)
    (hT : 0 ≤ T) (hD : 0 < D) (hL : 0 < L) (hx : 0 ≤ x)
    (hc : (Fintype.card A : ℝ) ≤ D ^ 5) (he : ∑ i, E i ≤ x)
    (h : ∀ i, (f i) ^ 2 ≤ 48 * (T / L * E i + (T / D ^ 2) ^ 2)) :
    ∑ i, (f i) ^ 2 ≤ 128 * (T * x / L + D * T ^ 2) := by
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hh
  calc
    _ ≤ _ := hh
    _ ≤ 48 * (T / L * x + D ^ 5 * (T / D ^ 2) ^ 2) := by gcongr
    _ = 48 * (T * x / L + D * T ^ 2) := by field_simp
    _ ≤ _ := by gcongr; norm_num

end OAI.LinearAlgebra.MatrixExponent.Sphere.Ledger
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Ledger
open Finset Rounds Surface
open scoped Classical

variable {F Z V E X : Type} [Fintype V] {r t : ℕ}

theorem sq_cell (s : Stage F r t Z V E X) (j : ℕ) (fixed : Layout.Place s.scene.cell → Prop)
    (f : {i // fixed i} → ℝ) (v : V) {σ D T : ℕ}
    (hcard : Fintype.card {i : Fin (s.scene.cell v).stations.length // fixed ⟨v, i⟩} ≤ D ^ 5)
    (hf : ∀ i, fixed i → (Layout.item s.scene.cell i).label.role = .collector)
    (hD : 0 < D) (hL : 0 < (j : ℝ) * SphereScale.size σ D)
    (hsq : ∀ i, (f i) ^ 2 ≤ 48 * ((T : ℝ) / ((j : ℝ) * SphereScale.size σ D) *
      energyOf j (Layout.item s.scene.cell i.val) + ((T : ℝ) / D ^ 2) ^ 2)) :
    (∑ i, if i.val.1 = v then (f i) ^ 2 else 0) ≤
      128 * ((T : ℝ) * s.tally j Role.collected v / ((j : ℝ) * SphereScale.size σ D) + D * (T : ℝ) ^ 2) := by
  let I := {i : Fin (s.scene.cell v).stations.length // fixed ⟨v, i⟩}
  let x (i : I) : {j // fixed j} := ⟨⟨v, i.val⟩, i.property⟩
  let e (i : I) := energyOf j (Layout.item s.scene.cell (x i).val)
  have he : (∑ i, e i) ≤ s.tally j Role.collected v := collected s j fixed v hf
  refine (fiber fixed (fun i => (f i) ^ 2) v).le.trans ?_
  exact charges (f ∘ x) (fun i => (e i : ℝ)) _ _ _ _ (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr hD) hL (Nat.cast_nonneg _) (by exact_mod_cast hcard)
    (by exact_mod_cast he) (fun i => hsq (x i))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Ledger
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

omit [Finite K] in
theorem child_frozen (i : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n))) : Children.frozen U.slot (U.slot (B.child p i)) ↔
    (B.term p).freeze.frozen i := by
  rw [Children.frozen_slot]
  refine (Children.fixed_iff U.dyadic U.large G ((G.layout U.dyadic U.large p j).place i).1).trans ?_
  cases i <;> rfl

theorem sum_child (live : Coloring.B m → Coloring.B h → Coloring.B U.childBits → Bool)
    (hl : ∀ i : U.template.scheme.Vtx, live (U.split i.1).1 i.2.1 (U.split i.1).2 = true ↔
      i ∈ Set.range (B.vertex p))
    (v : P.Occupied) {α : Type*} [AddCommMonoid α] (f : Coloring.B U.childBits → α) :
    (∑ i, if live (a.coord v).1 (a.coord v).2 i then f i else 0) =
      ∑ j : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n)), if ((Key.share s Q)).home (root j) = v then f (U.slot (B.child p j)) else 0 := by
  let loc (i : Coloring.B U.childBits) : U.template.scheme.Vtx :=
    (U.split.symm ((a.coord v).1, i), (a.coord v).2, 0)
  have lv (i) : live (a.coord v).1 (a.coord v).2 i = true ↔ loc i ∈ Set.range (B.vertex p) := by
    simpa only [loc, Equiv.apply_symm_apply] using hl (loc i)
  have spot (j : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n))) (hj : ((Key.share s Q)).home (root j) = v) : B.vertex p j = loc (U.slot (B.child p j)) := by
    obtain ⟨h₁, h₂⟩ := B.address p j
    rw [hj] at h₁ h₂
    exact Prod.ext (U.split.eq_symm_apply.mpr h₁) (Prod.ext h₂ (Fin.eq_zero _))
  symm
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => U.slot (B.child p j)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lv _).mpr ⟨j, spot j (Finset.mem_filter.mp hj).2⟩⟩
  · intro i hi j hj e
    apply (B.vertex p).injective
    rw [spot i (Finset.mem_filter.mp hi).2, spot j (Finset.mem_filter.mp hj).2, e]
  · intro i hi
    obtain ⟨j, hj⟩ := (lv _).mp (Finset.mem_filter.mp hi).2
    obtain ⟨h₁, h₂⟩ := B.address p j
    rw [hj] at h₁ h₂
    simp only [loc, Equiv.apply_symm_apply, Prod.mk.injEq] at h₁
    have hv := a.coord.injective (Prod.ext h₁.1.symm h₂.symm)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, h₁.2.symm⟩

end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

open Finset

def frozenPlaces : {i // G.frozen i} ≃ ((B.term p)).freeze.Fixed :=
  (G.frozenEquiv U.dyadic U.large p j).trans
    ((((G.layout U.dyadic U.large p j)).pad u).fixedEquiv (G.exposed U.dyadic U.large p j))

omit [Finite K] in
theorem home_frozen (i : {i // G.frozen i}) :
    ((Key.share s Q)).home (root (B.frozenPlaces p i).val) = i.val.1 := rfl

omit [Finite K] in
theorem charge_frozen (i : {i // G.frozen i}) :
    ((B.term p)).charge (B.frozenPlaces p i).val = (((((Key.share s Q)).backdrop.emitted p j).pad u).arity (.inl (.inl i.val)) : ℝ) + u :=
  (((G.layout U.dyadic U.large p j)).pad u).old_charge (G.exposed U.dyadic U.large p j) ((((Key.share s Q)).backdrop.emitted p j).divisible_pad u U.pos) _

omit [Finite K] in
theorem exterior_frozen (i : {i // G.frozen i}) :
    Packing.exterior ((B.term p)).diagram id (B.frozenPlaces p i).val = ((Key.share s Q)).exteriorLoad i.val := by
  let D := (((G.layout U.dyadic U.large p j)).routed (B.rules.script p j) u).drawing
  have eq (q : slots x ⊕ slots y) :
      Packing.portEnd ((B.term p)).diagram q = .inl (.inl (.inl (Sum.elim ((Key.share s Q)).left ((Key.share s Q)).right q))) := by
    change Packing.portEnd D.diagram q = _
    rw [D.exterior]
    cases q <;> rfl
  have he (q : slots x ⊕ slots y) :
      Packing.portEnd ((B.term p)).diagram q = (B.frozenPlaces p i).val ↔ Sum.elim ((Key.share s Q)).left ((Key.share s Q)).right q = i.val := by
    rw [eq]
    change Sum.inl (Sum.inl (Sum.inl _)) = Sum.inl (Sum.inl (Sum.inl _)) ↔ _
    simp only [Sum.inl.injEq]
  unfold Packing.exterior Sharing.exteriorLoad
  simp only [Fintype.card_eq_nat_card]
  exact congrArg₂ (· + ·) (Nat.card_congr (Equiv.subtypeEquivRight (fun a => he (.inl a))))
    (Nat.card_congr (Equiv.subtypeEquivRight (fun b => he (.inr b))))

private theorem arity_cover {F : Type} {x y : Wire} (G : Diagram F x y) (v : G.V) :
    (Packing.exterior G id v : ℝ) ≤ G.arity v := by
  have h := Packing.site_arity G id v
  have hh : Packing.push id (fun i => (G.arity i : ℝ)) v = G.arity v := by simp [Packing.push]
  rw [hh] at h
  exact h.symm ▸ le_add_of_nonneg_right (Nat.cast_nonneg _)

def internalCharge (i : ((B.term p)).diagram.V) := ((B.term p)).charge i - (Packing.exterior ((B.term p)).diagram id i : ℝ)

omit [Finite K] in
theorem internal_nonneg (i : ((B.term p)).diagram.V) : 0 ≤ B.internalCharge p i :=
  sub_nonneg.mpr ((arity_cover _ i).trans (((B.term p)).cover i))

omit [Finite K] in
theorem square_place {σ b l : ℕ} (hbud : G.Budgets n σ s.scene.level)
    (sc : SphereScale.Scales g σ D T j b l) (ha : M * r = l * b) (hb : M * t = l) (hM : M = SphereScale.chunks σ D)
    (hs : u * D ^ (Layout.Fanout.exponent (Sharing.radius k) σ) ≤ T) (i : {i // G.frozen i}) :
    (B.internalCharge p (B.frozenPlaces p i).val) ^ 2 ≤
      48 * (T / ((j : ℝ) * SphereScale.size σ D) * (energyOf j (Layout.item s.scene.cell i.val) : ℝ) + ((T : ℝ) / D ^ 2) ^ 2) := by
  refine Sharing.Geo.internal_square sc ha hb hM U.dyadic U.large hbud p hs i.val (B.internal_nonneg p _) ?_
  rw [internalCharge, charge_frozen, exterior_frozen, sub_add_cancel]

end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

open Finset

omit [Finite K] in
theorem cell_square {σ b l : ℕ} {thin : Layout.Place s.scene.cell → Prop} {selector : _ → Prop}
    (hr : G.Raw σ j b l s.scene.level thin selector) (sc : SphereScale.Scales g σ D T j b l)
    (ha : M * r = l * b) (hb : M * t = l) (hM : M = SphereScale.chunks σ D) (hk : Sharing.allocation g σ ≤ k)
    (hu : u * D ^ (Layout.Fanout.exponent (Sharing.radius k) σ) ≤ T)
    (hf : ∀ i, G.frozen i → (Layout.item s.scene.cell i).label.role = .collector ∧ ¬thin i)
    (v : P.Occupied) :
    (∑ i : ((B.term p)).freeze.Fixed, if ((Key.share s Q)).home (root i.val) = v then (B.internalCharge p i.val) ^ 2 else 0) ≤
      128 * ((T : ℝ) * s.tally j Role.collected v / ((j : ℝ) * SphereScale.size σ D) + D * (T : ℝ) ^ 2) := by
  let Z := {i // G.frozen i}
  let I := {i : Fin (s.scene.cell v).stations.length // G.frozen ⟨v, i⟩}
  let f := fun i : Z => B.internalCharge p (B.frozenPlaces p i).val
  have hcard : Fintype.card I ≤ D ^ 5 :=
    (Fintype.card_subtype_mono _ _ fun i hi => (hf ⟨v, i⟩ hi).2).trans (hr.heavy v)
  have hbud := hr.budgets sc ha hb hM hk n
  have hsq (i : Z) := B.square_place p hbud sc ha hb hM hu i
  have hc := Sphere.Ledger.sq_cell s j G.frozen f v hcard (fun i hi => (hf i hi).1) sc.Dpos
    (mul_pos (Nat.cast_pos.mpr sc.pos) (Nat.cast_pos.mpr sc.apos)) hsq
  refine le_trans ?_ hc
  rw [← (B.frozenPlaces p).sum_comp]
  exact sum_le_sum fun i _ => by
    rw [home_frozen]
    split_ifs <;> rfl

end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

open Finset

variable {l : ℕ} (A : Coloring.B m → Coloring.B h → Geometry.Blueprint U.childBits
    (Children.degree d U.childBits) U.spanBits l)

abbrev view (U : Printer F K N m d h ℓ M r t q D k n u j z)
    (A : Coloring.B m → Coloring.B h → Geometry.Blueprint U.childBits
      (Children.degree d U.childBits) U.spanBits l)
    (i : U.template.scheme.Vtx) := A (U.split i.1).1 i.2.1 (U.split i.1).2

structure Displayed : Prop where
  live : ∀ i, (view U A i).live = true ↔ i ∈ Set.range (B.vertex p)
  peer : ∀ i, (view U A i).peer = (U.template.scheme.pattern (B.record p).1 i).peer 0

namespace Displayed
variable {B p A} (ok : B.Displayed p A)
    (hw : ∀ i, Diagram.padWidth u (((Key.share s Q).backdrop.emitted p j).width i) / u ≤ U.cap)

include ok in
theorem count_links (i : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n))) : (view U A (B.vertex p i)).links =
    (univ.filter fun r : Coloring.B ((U.template.scheme)).e => (((U.template.scheme)).peer (Prod.fst (B.record p)) (B.vertex p i, r)).isSome).card := by
  have h : (B.vertex p i).2.2 = 0 := Fin.eq_zero _
  unfold Geometry.Outline.links
  rw [ok.peer]
  simp only [Scheme.peer, Option.isSome_map, h]
  rfl

include ok hw in
theorem toll (i : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n))) :
    ((view U A (B.vertex p i)).toll : ℝ) * u = B.internalCharge p i := by
  have h := (B.frame p hw).presentation.arity_links u i ((B.frame p hw).uniform)
  have hb : (view U A (B.vertex p i)).links * u + Packing.exterior ((B.term p)).diagram id i = ((B.term p)).diagram.arity i := by
    rw [ok.count_links i]
    exact h
  have e := congrArg (fun j : ℕ => (j : ℝ)) hb
  rw [Nat.cast_add, Nat.cast_mul] at e
  have hl := (ok.live _).mpr ⟨i, rfl⟩
  rw [Geometry.Outline.toll, ite_eq_left hl, internalCharge, B.charge, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  linarith only [e]

theorem view_at (i : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n))) :
    view U A (B.vertex p i) =
      A (a.coord (((Key.share s Q)).home (root i))).1 (a.coord (((Key.share s Q)).home (root i))).2 (U.slot (B.child p i)) := by
  have h := B.address p i
  unfold view
  rw [h.1, h.2]

end Displayed
end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

variable {l : ℕ} (A : Coloring.B m → Coloring.B h → Geometry.Blueprint U.childBits
    (Children.degree d U.childBits) U.spanBits l)

namespace Displayed
variable {B p A} (ok : B.Displayed p A)
    (hw : ∀ i, Diagram.padWidth u (((Key.share s Q).backdrop.emitted p j).width i) / u ≤ U.cap)
include ok hw

private theorem toll_charge (v : P.Occupied) (i : Coloring.B U.childBits) :
    (A (a.coord v).1 (a.coord v).2 i).toll = 0 ∨ ∃ w : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n)), U.slot (B.child p w) = i ∧
      ((A (a.coord v).1 (a.coord v).2 i).toll : ℝ) * u ≤ ((B.term p)).charge w := by
  let y : U.template.scheme.Vtx := (U.split.symm ((a.coord v).1, i), (a.coord v).2, 0)
  have e : view U A y = A (a.coord v).1 (a.coord v).2 i := by
    simp only [view, y, Equiv.apply_symm_apply]
  by_cases h : (view U A y).live
  · obtain ⟨w, ew⟩ := (ok.live _).mp h
    have he := (B.address p w).1
    rw [ew] at he
    simp only [y, Equiv.apply_symm_apply, Prod.mk.injEq] at he
    refine Or.inr ⟨w, he.2.symm, ?_⟩
    rw [← e, ← ew, ok.toll hw]
    exact sub_le_self _ (Nat.cast_nonneg _)
  · left
    rw [← e, Geometry.Outline.toll, ite_eq_right h]

variable {C σ : ℕ} (hc : Concentrated P (B.term p) C n σ)
include hc

theorem large (v : P.Occupied) (i : Coloring.B U.childBits)
    (hi : decide (Children.frozen U.slot i) = true) :
    (A (a.coord v).1 (a.coord v).2 i).toll * u ≤ C * D * T := by
  rcases ok.toll_charge hw v i with h | ⟨w, he, h⟩
  · simp [h]
  have hf : ((B.term p)).freeze.frozen w := (B.child_frozen p w).mp (he.symm ▸ of_decide_eq_true hi)
  exact_mod_cast h.trans (hc.frozenMax ⟨w, hf⟩)

theorem small (v : P.Occupied) (i : Coloring.B U.childBits)
    (hi : decide (Children.frozen U.slot i) = false) :
    (A (a.coord v).1 (a.coord v).2 i).toll * u * D ^ σ ≤ T := by
  rcases ok.toll_charge hw v i with h | ⟨w, he, h⟩
  · simp [h]
  have hf : ¬ ((B.term p)).freeze.frozen w := by
    rw [← B.child_frozen p w, he]
    exact of_decide_eq_false hi
  have hm := mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg (α := ℝ) D) σ)
  exact_mod_cast hm.trans (hc.coreMax ⟨w, hf⟩)

end Displayed
end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

open Finset

variable {l : ℕ} (A : Coloring.B m → Coloring.B h → Geometry.Blueprint U.childBits
    (Children.degree d U.childBits) U.spanBits l)
namespace Displayed
variable {B p A} (ok : B.Displayed p A)
    (hw : ∀ i, Diagram.padWidth u (((Key.share s Q).backdrop.emitted p j).width i) / u ≤ U.cap)

private theorem restrict_sum {I α : Type} [Fintype I] [AddCommMonoid α]
    (A B : I → Prop) [DecidablePred A] [DecidablePred B] (f : I → α) :
    (∑ i, if A i then if B i then f i else 0 else 0) =
      ∑ i : {i // B i}, if A i.val then f i.val else 0 := by
  rw [← sum_subtype (univ.filter B) (fun _ => mem_filter_univ _) (fun i => if A i then f i else 0), sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : B i <;> simp [h]

include ok in
private theorem sum_fixed (v : P.Occupied) {α : Type} [AddCommMonoid α] (f : Coloring.B U.childBits → α) :
    (∑ i, if (((fun v => A (Prod.fst (a.coord v)) (Prod.snd (a.coord v)))) v i).live = true ∧ ((fun i => decide (Children.frozen U.slot i))) i = true then f i else 0) =
      ∑ i : ((B.term p)).freeze.Fixed, if ((Layout.Sharing.home (Key.share s Q) ∘ Print.root)) i.val = v then f (((fun i => U.slot (B.child p i))) i.val) else 0 := by
  simp only [ite_and]
  have h := B.sum_child p (fun i j c => (A i j c).live) ok.live v (fun i => if ((fun i => decide (Children.frozen U.slot i))) i then f i else 0)
  refine h.trans ?_
  refine Eq.trans ?_ (restrict_sum (fun i => ((Layout.Sharing.home (Key.share s Q) ∘ Print.root)) i = v) ((B.term p)).freeze.frozen (fun i => f (((fun i => U.slot (B.child p i))) i)))
  apply sum_congr rfl
  intro i _
  simp only [decide_eq_true_eq, B.child_frozen, Function.comp_apply]

include ok in
theorem count (v : P.Occupied) : (((fun v => A (Prod.fst (a.coord v)) (Prod.snd (a.coord v)))) v).count ((fun i => decide (Children.frozen U.slot i))) = G.collectorCount v := by
  rw [B.collectorCount_eq p, Geometry.Blueprint.count, Fintype.card_subtype, card_filter, card_filter]
  exact ok.sum_fixed v (fun _ => 1)

include ok hw in
theorem square (v : P.Occupied) :
    ((((fun v => A (Prod.fst (a.coord v)) (Prod.snd (a.coord v)))) v).square ((fun i => decide (Children.frozen U.slot i))) : ℝ) * (u : ℝ) ^ 2 =
      ∑ i : ((B.term p)).freeze.Fixed, if ((Layout.Sharing.home (Key.share s Q) ∘ Print.root)) i.val = v then (B.internalCharge p i.val) ^ 2 else 0 := by
  let f (i : Coloring.B U.childBits) := (((((fun v => A (Prod.fst (a.coord v)) (Prod.snd (a.coord v)))) v i).toll : ℝ) * u) ^ 2
  have h := ok.sum_fixed v f
  refine Eq.trans ?_ (h.trans ?_)
  · rw [Geometry.Blueprint.square, Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases hl : (((fun v => A (Prod.fst (a.coord v)) (Prod.snd (a.coord v)))) v i).live = true
    · simp only [hl, true_and, Nat.cast_ite, Nat.cast_zero, Nat.cast_pow, ite_mul, zero_mul, f, mul_pow]
    · simp [hl, Geometry.Outline.toll]
  · apply sum_congr rfl
    intro i _
    split
    · rename_i hi
      have he := ok.toll hw i.val
      rw [view_at] at he
      change ((Key.share s Q)).home (root i.val) = v at hi
      rw [hi] at he
      exact congrArg (·^2) he
    · rfl

include ok hw in
theorem mobile (v : P.Occupied) :
    ((((fun v => A (Prod.fst (a.coord v)) (Prod.snd (a.coord v)))) v).mobile ((fun i => decide (Children.frozen U.slot i))) : ℝ) * u ≤ Packing.push ((Layout.Sharing.home (Key.share s Q) ∘ Print.root)) ((B.term p)).charge v := by
  let f (i : Coloring.B U.childBits) := ((((fun v => A (Prod.fst (a.coord v)) (Prod.snd (a.coord v)))) v i).toll : ℝ) * u
  have h := B.sum_child p (fun i j c => (A i j c).live) ok.live v f
  refine le_trans ?_ (h.le.trans ?_)
  · rw [Geometry.Blueprint.mobile, Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro i _
    by_cases hl : (((fun v => A (Prod.fst (a.coord v)) (Prod.snd (a.coord v)))) v i).live = true
    · simp only [hl, ite_true, f]
      gcongr
      split <;> simp
    · simp [hl, Geometry.Outline.toll]
  · unfold Packing.push
    apply sum_le_sum
    intro i _
    by_cases hi : ((Key.share s Q)).home (root i) = v
    · simp only [Function.comp_apply, hi, ite_true]
      have he := ok.toll hw i
      rw [view_at, hi] at he
      exact he.le.trans (sub_le_self _ (Nat.cast_nonneg _))
    · simp only [Function.comp_apply, ite_eq_right hi, le_refl]

end Displayed
end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

open Finset

variable {l : ℕ} (A : Coloring.B m → Coloring.B h → Geometry.Blueprint U.childBits
    (Children.degree d U.childBits) U.spanBits l)
namespace Displayed
variable {B p A} (ok : B.Displayed p A)
    (hw : ∀ i, Diagram.padWidth u (((Key.share s Q).backdrop.emitted p j).width i) / u ≤ U.cap)

include ok hw in
theorem quota {σ b c ν : ℕ} {thin : Layout.Place s.scene.cell → Prop} {selector : Key P.Occupied s.hidden → Prop}
    (hr : G.Raw σ j b c s.scene.level thin selector) (sc : SphereScale.Scales g σ D T j b c)
    (ha : M * r = c * b) (hb : M * t = c) (hM : M = SphereScale.chunks σ D) (hk : k = Sharing.allocation g σ)
    (hu : u * D ^ (Input.terminalExponent g σ) ≤ T)
    (hf : ∀ i, G.frozen i → (Layout.item s.scene.cell i).label.role = .collector ∧ ¬thin i)
    (v : P.Occupied) (credits : Geometry.Credits g σ D ν)
    (ht : D ^ 5 * G.collectorCount v ≤ credits.time (Fin.last ν))
    (he : Geometry.clip ν (j * SphereScale.energy σ D (c * b)) (s.tally j Role.collected v) ≤
      credits.power (Fin.last ν)) :
    Geometry.Quota (Input.terminalExponent g σ) n (T / u) ((fun i => decide (Children.frozen U.slot i))) (((fun v => A (Prod.fst (a.coord v)) (Prod.snd (a.coord v)))) v) credits := by
  have hu' : u * D ^ (Layout.Fanout.exponent (Sharing.radius k) σ) ≤ T := by rw [hk]; exact hu
  have hbud := hr.budgets sc ha hb hM hk.ge n
  have hc : Concentrated P (B.term p) (Input.terminalExponent g σ) n σ :=
    B.concentrated p (G.concentrated U.dyadic U.large hbud p j U.pos (by rw [hk]; rfl) hu)
  have hlow : u ≤ T := (Nat.le_mul_of_pos_right u (pow_pos sc.Dpos _)).trans hu
  refine Geometry.Quota.make sc ((fun i => decide (Children.frozen U.slot i))) (((fun v => A (Prod.fst (a.coord v)) (Prod.snd (a.coord v)))) v) credits U.pos hlow he ?_ ?_ ?_
    (ok.large hw hc v) (ok.small hw hc v)
  · rw [ok.count v]; exact ht
  · exact (ok.square hw v).le.trans (B.cell_square p hr sc ha hb hM hk.ge hu' hf v)
  · rw [ok.count v]
    have h := (ok.mobile hw v).trans (B.cell_charge p hr sc ha hb hM hk hu v)
    exact_mod_cast h

end Displayed
end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end
end
