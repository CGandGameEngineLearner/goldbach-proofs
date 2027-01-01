import Conjectures.Liuxiv.FunctionFieldRectangularAverage
import Conjectures.Liuxiv.ProductPeriodAverage

/-!
# Exchanging a rectangular constant term and a vector average

Liu 2612.0205v1, p. 63, Type A. The vector variable needs rational
invariance only at points of the rectangle. This distinction is
important for a Fourier coefficient with an intervening block matrix.
We peel off the last column of the rectangle. Each step uses joint
local constancy and the two rational invariances on that column.
-/

noncomputable section
namespace Liuxiv.FunctionFieldRectangularExchange
open Matrix GeneralLinearLastColumn GeneralLinearRectangularRadical
open FunctionFieldVectorFourier FunctionFieldColumnTransform
open FunctionFieldRectangularAverage UnipotentPeriodAverage UnipotentGroupExtension

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (J : Means k F)
    (hJ : ∀ d, Normalized (points h d) (J d)) (r n m : ℕ)

include hJ in
theorem vector_exchange (u : Vec k F n → Vec k F m → ℂ)
    (hl : IsLocallyConstant (fun p : Vec k F n × Vec k F m => u p.1 p.2))
    (ha : ∀ a ∈ points h n, ∀ x y, u (a*x) y = u x y)
    (hb : ∀ b ∈ points h m, ∀ x y, u x (b*y) = u x y) :
    J n (fun x => J m (u x)) = J m (fun y => J n (fun x => u x y)) := by
  have := FunctionFieldVectorFourier.quotient_compact h n
  have := FunctionFieldVectorFourier.quotient_compact h m
  exact ProductPeriodAverage.fubini _ _ (pi_exhaustion _ (adele_exhaustion h))
    (pi_exhaustion _ (adele_exhaustion h)) _ _ (hJ n) (hJ m) u hl ha hb

include hJ in
theorem average_over_head (u : Vec k F n → ℂ) (hu : Smooth (points h n) u) :
    J n (fun x => J n (fun y => u (x * head r y))) = J n u := by
  rw [vector_exchange h J hJ n n (fun x y => u (x * head r y))]
  · have he (y : Vec k F n) : J n (fun x => u (x * head r y)) = J n u :=
      (hJ n).shift _ hu _
    simp_rw [he]
    exact (hJ n).const _
  · exact hu.1.comp_continuous
      (continuous_fst.mul ((head_continuous r).comp continuous_snd))
  · intro a ha x y
    rw [mul_assoc,hu.2 a ha]
  intro b hb x y
  rw [map_mul,mul_left_comm,hu.2 _ (head_rational h r n b hb)]

def vertical (u : G k F n → Vec k F m → ℂ) : Prop :=
  ∀ x, fixed h r n (fun g => u g x)

def horizontal (u : G k F n → Vec k F m → ℂ) : Prop :=
  ∀ g, inside r g → ∀ b ∈ points h m, ∀ x, u g (b*x) = u g x

abbrev Joint (u : G k F n → Vec k F m → ℂ) :=
  IsLocallyConstant (fun p : G k F n × Vec k F m => u p.1 p.2)

omit [Algebra (RatFunc k) F] in
theorem section_lc (u : G k F n → Vec k F m → ℂ) (hl : Joint n m u) (x : Vec k F m) :
    IsLocallyConstant (fun g => u g x) :=
  hl.comp_continuous (continuous_id.prodMk continuous_const)

omit [Algebra (RatFunc k) F] in
theorem fiber_lc (u : G k F n → Vec k F m → ℂ) (hl : Joint n m u) (g : G k F n) :
    IsLocallyConstant (u g) :=
  hl.comp_continuous (continuous_const.prodMk continuous_id)

section Column
variable (u : G k F (n+1) → Vec k F m → ℂ) (hl : Joint (n+1) m u)
  (ha : vertical h r (n+1) m u) (hb : horizontal h r (n+1) m u) (hr : r ≤ n)

def nextRow (g : G k F n) (x : Vec k F m) :=
  step J r n (fun t => u t x) g

include ha in
theorem next_vertical : vertical h r n m (nextRow J r n m u) :=
  fun x => step_fixed h J r n _ (ha x)

include hb hr in
theorem next_horizontal : horizontal h r n m (nextRow J r n m u) := by
  intro g hg b hb' x
  apply congrArg (J n)
  funext y
  exact hb _ (inside_mul r _ _ (inside_insert r y hr) (inside_grow r g hg)) b hb' x

include ha hl hr in
theorem next_lc : Joint n m (nextRow J r n m u) := by
  let v := fun (p : G k F n × Vec k F m) => strip r n (fun t => u t p.2) p.1
  refine (family_lc h n v ?_ ?_).comp (J n)
  · exact hl.comp_continuous
      (((insert_continuous.comp ((head_continuous r).comp continuous_snd)).mul
        (grow_continuous.comp (continuous_fst.fst))).prodMk continuous_fst.snd)
  intro p
  exact (strip_smooth h r n _ (ha p.2) (section_lc _ _ _ hl p.2) hr p.1).2

include hJ ha hl hb hr in
theorem one_exchange (g : G k F n) (hg : inside r g) :
    step J r n (fun a => J m (u a)) g = J m (nextRow J r n m u g) := by
  apply vector_exchange h J hJ n m (fun y => u (insertCol (head r y) * grow g))
  · exact hl.comp_continuous
      (((insert_continuous.comp ((head_continuous r).comp continuous_fst)).mul
        continuous_const).prodMk continuous_snd)
  · intro a hA x y
    exact (strip_smooth h r n _ (ha y) (section_lc _ _ _ hl y) hr g).2 a hA x
  intro b hB x y
  exact hb _ (inside_mul r _ _ (inside_insert r x hr) (inside_grow r g hg)) b hB y

end Column

variable (u : G k F n → Vec k F m → ℂ) (hl : Joint n m u)
    (ha : vertical h r n m u) (hb : horizontal h r n m u)

include hJ hl ha hb in
theorem exchange :
    rect J r n (fun g => J m (u g)) = J m (fun z => rect J r n (fun g => u g z)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hr : r ≤ n
    · rw [rect_succ J r n hr]
      simp_rw [rect_succ J r n hr]
      refine Eq.trans ?_ (ih _ (next_lc h J r n m u hl ha hr)
        (next_vertical h J r n m u ha) (next_horizontal h J r n m u hb hr))
      exact rect_congr _ _ _ _ _ (one_exchange h J hJ r n m u hl ha hb hr)
    have he : n+1 ≤ r := by omega
    simp_rw [rect_le J r _ he]

include hl ha in
theorem rect_family : IsLocallyConstant (fun z => rect J r n (fun g => u g z)) := by
  induction n with
  | zero => exact fiber_lc _ _ u hl 1
  | succ n ih =>
    by_cases hr : r ≤ n
    · simp_rw [rect_succ J r n hr]
      exact ih _ (next_lc h J r n m u hl ha hr) (next_vertical h J r n m u ha)
    simp_rw [rect_le J r _ (show n+1 ≤ r from by omega)]
    exact fiber_lc _ _ _ hl 1

include hl ha hb in
theorem rect_smooth : Smooth (points h m) (fun z => rect J r n (fun g => u g z)) :=
  ⟨rect_family h J r n m u hl ha, fun b hb' z =>
    rect_congr J r n _ _ (fun g hg => hb g hg b hb' z)⟩

include hJ hl ha hb in
theorem exchange_zero (hz : ∀ z, rect J r n (fun g => u g z) = 0) :
    rect J r n (fun g => J m (u g)) = 0 := by
  rw [exchange h J hJ r n m u hl ha hb]
  simp_rw [hz]
  exact (hJ m).const _

include hJ hl ha hb in
theorem exchange_shift (z : Vec k F m) :
    rect J r n (fun g => J m (fun x => u g (x*z))) = J m (fun x => rect J r n (fun g => u g x)) := by
  refine Eq.trans ?_ (exchange h J hJ r n m u hl ha hb)
  apply rect_congr
  intro g hg
  exact (hJ m).shift _ ⟨fiber_lc n m u hl g,hb g hg⟩ z

end Liuxiv.FunctionFieldRectangularExchange
