import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPGenerators
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPTensor
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPTheta
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPCharges
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Oriented
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Horizontal

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.RowPresentation
section
-- Adapted from DswStepPerturbedSawinSum/Transitions by @xiao-qiu-qiu 10423e4295.


/- RankLift -/
section
open GammaDwork GammaProg.RH.Toric Finset GpFruit.Silent.Tate
open GpFruit.Rank.Tate (Ball Travel Presentation extend wordWeight)
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Lift

variable {p : ℕ} [Fact p.Prime] {E K J Y : Type}

def factor (E : Type) (π : Equiv.Perm J) (q : ℂ_[p]) (a : J → ℂ_[p]) (j : J) :
    Operator p E J :=
  q • mulVar (π j) + a j • ContinuousLinearMap.id _ _

lemma factor_apply (π : Equiv.Perm J) (q : ℂ_[p]) (a : J → ℂ_[p]) (j : J)
    (x : Coeffs p E J) :
    factor E π q a j x = q • mulVar (π j) x + a j • x := rfl

def Paid (ρ : ℝ) (w : E → ℕ) (x : Coeffs p E J) : Prop :=
  ∀ z, ‖x z‖ ≤ ρ ^ wordWeight w z

lemma paid_norm {ρ : ℝ} {w : E → ℕ} {x : Coeffs p E J} (h : Paid ρ w x)
    (hr : 0 ≤ ρ) (hu : ρ ≤ 1) : ‖x‖ ≤ 1 := by
  apply (WeightedC0.norm_le_iff zero_le_one).mpr
  intro z
  rw [PosReal.one_val,mul_one]
  exact (h z).trans (pow_le_one₀ hr hu)

lemma factor_paid {ρ : ℝ} (hr : 0 ≤ ρ) {w : E → ℕ}
    (π : Equiv.Perm J) {q : ℂ_[p]} (hq : ‖q‖ ≤ ρ)
    {a : J → ℂ_[p]} (ha : ∀ j, ‖a j‖ ≤ 1) (j : J)
    {x : Coeffs p E J} (hx : Paid ρ w x) : Paid ρ w (factor E π q a j x) := by
  rintro ⟨e,v⟩
  rw [factor_apply, WeightedC0.add_apply, WeightedC0.smul_apply, WeightedC0.smul_apply]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  apply max_le
  · rw [mulVar, shift_coeff]
    split
    · rename_i hj
      have he : (v - Finsupp.single (π j) 1).degree + 1 = v.degree := by
        have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hj)
        rwa [map_add,Finsupp.degree_single] at h
      rw [norm_mul]
      apply le_trans (mul_le_mul hq (hx _) (norm_nonneg _) hr)
      change ρ * ρ ^ (w e + (v - Finsupp.single (π j) 1).degree) ≤ ρ ^ (w e + v.degree)
      rw [← pow_succ',add_assoc,he]
    · rw [mul_zero,norm_zero]
      exact pow_nonneg hr _
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha j)).trans (hx _)

/- Extend prescribed generator images by the affine word action. The
input has infinitely many parameter coefficients. The output is an
actual continuous map on the same space used in the trace comparison. -/
theorem of_constants {ρ : ℝ} (hr : 0 ≤ ρ) (w : E → ℕ)
    (π : Equiv.Perm J) {q : ℂ_[p]} (hq : ‖q‖ ≤ ρ) {a : J → ℂ_[p]}
    (ha : ∀ j, ‖a j‖ ≤ 1) {T : Operator p E J} (ht : Semilinear T π q a)
    (h0 : ∀ e, Paid ρ w (T (basis p e 0))) : Travel ρ (wordWeight w) T := by
  rintro ⟨e,v⟩
  change Paid ρ w (T (basis p e v))
  induction v using steps with
  | hz => exact h0 e
  | hs v j ih =>
    rw [← shift_basis]
    change Paid ρ w (T (mulVar j (basis p e v)))
    rw [ht j]
    exact factor_paid hr π hq ha j ih

theorem assemble [Fintype E] [Fintype J] {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (w : E → ℕ) (π : Equiv.Perm J) {q : ℂ_[p]} (hq : ‖q‖ ≤ ρ) {a : J → ℂ_[p]}
    (ha : ∀ j, ‖a j‖ ≤ 1) (f : E → Coeffs p E J) (hf : ∀ e, Paid ρ w (f e)) :
    ∃ T : Operator p E J, (∀ e, T (basis p e 0) = f e) ∧
      Semilinear T π q a ∧ Travel ρ (wordWeight w) T := by
  let T := branch π (hq.trans hu) ha f
  have ht : Semilinear T π q a := branch_semilinear _ _ _ _
  have he (e : E) : T (basis p e 0) = f e := by simp [T,branch_constant]
  exact ⟨T,he,ht,of_constants hr w π hq ha ht (fun e => by rw [he]; exact hf e)⟩

/-- Free presentation with original column parameters on both chain groups. -/
structure Parametric (p : ℕ) [Fact p.Prime] (E K J Y : Type) extends
    Presentation (padicValSubring p) (E × (J →₀ ℕ)) Y (K × (J →₀ ℕ)) where
  offset : E → ℕ
  degrees : source = wordWeight offset
  col : J → Ball p Y →L[ℂ_[p]] Ball p Y
  aug_var : ∀ j x, GpFruit.Rank.Tate.extend aug (mulVar j x) = col j (GpFruit.Rank.Tate.extend aug x)
  bd_var : ∀ j x, GpFruit.Rank.Tate.extend bd (mulVar j x) = mulVar j (GpFruit.Rank.Tate.extend bd x)

variable (C D : Parametric p E K J Y)

def Covers (F : Ball p Y →L[ℂ_[p]] Ball p Y) : Prop :=
  ∀ x, GpFruit.Rank.Tate.extend D.aug (GpFruit.Rank.Tate.extend D.split.back (F (GpFruit.Rank.Tate.extend C.aug x))) = F (GpFruit.Rank.Tate.extend C.aug x)

def Compatible (π : Equiv.Perm J) (q : ℂ_[p]) (a : J → ℂ_[p])
    (F : Ball p Y →L[ℂ_[p]] Ball p Y) : Prop :=
  ∀ j x, F (GpFruit.Rank.Tate.extend C.aug (mulVar j x)) =
    q • D.col (π j) (F (GpFruit.Rank.Tate.extend C.aug x)) + a j • F (GpFruit.Rank.Tate.extend C.aug x)

theorem propagate (π : Equiv.Perm J) (q : ℂ_[p]) (a : J → ℂ_[p])
    (F : Ball p Y →L[ℂ_[p]] Ball p Y) (hs : Compatible C D π q a F)
    (T : Operator p E J) (ht : Semilinear T π q a)
    (h0 : ∀ e, GpFruit.Rank.Tate.extend D.aug (T (basis p e 0)) = F (GpFruit.Rank.Tate.extend C.aug (basis p e 0))) :
    ∀ x, GpFruit.Rank.Tate.extend D.aug (T x) = F (GpFruit.Rank.Tate.extend C.aug x) := by
  have he : (GpFruit.Rank.Tate.extend D.aug).comp T = F.comp (GpFruit.Rank.Tate.extend C.aug) := by
    apply ext_basis
    intro e v
    change GpFruit.Rank.Tate.extend D.aug (T (basis p e v)) = F (GpFruit.Rank.Tate.extend C.aug (basis p e v))
    induction v using steps with
    | hz => exact h0 e
    | hs v j ih =>
      rw [← shift_basis]
      change GpFruit.Rank.Tate.extend D.aug (T (mulVar j (basis p e v))) =
        F (GpFruit.Rank.Tate.extend C.aug (mulVar j (basis p e v)))
      rw [ht j, hs j, map_add, map_smul, map_smul, D.aug_var, ih]
  exact fun x => DFunLike.congr_fun he x

structure Lifting (π : Equiv.Perm J) (q : ℂ_[p]) (a : J → ℂ_[p]) (ρ : ℝ)
    (F : Ball p Y →L[ℂ_[p]] Ball p Y) where
  base : Operator p E J
  upper : Operator p K J
  base_var : Semilinear base π q a
  upper_var : Semilinear upper π q a
  square : ∀ x, GpFruit.Rank.Tate.extend D.aug (base x) = F (GpFruit.Rank.Tate.extend C.aug x)
  chain : ∀ x, GpFruit.Rank.Tate.extend D.bd (upper x) = base (GpFruit.Rank.Tate.extend C.bd x)
  base_cost : Travel ρ D.source base
  upper_cost : Travel ρ D.rel upper

theorem lift [Fintype E] [Fintype J] {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (π : Equiv.Perm J) {q : ℂ_[p]} (hq : ‖q‖ ≤ ρ)
    {a : J → ℂ_[p]} (ha : ∀ j, ‖a j‖ ≤ 1)
    (F : Ball p Y →L[ℂ_[p]] Ball p Y)
    (hf : Travel ρ D.target F) (hc : Covers C D F) (hs : Compatible C D π q a F) :
    Nonempty (Lifting C D π q a ρ F) := by
  let f (e : E) := GpFruit.Rank.Tate.extend D.split.back (F (GpFruit.Rank.Tate.extend C.aug (basis p e 0)))
  have hb := (hf.pre hr _ (Tate.norm_extend C.aug)).post hr hu D.split.back_low.lower
  rw [D.degrees] at hb
  obtain ⟨T,ht,hts,htb⟩ := assemble hr hu D.offset π hq ha f (fun e => hb (e,0))
  have h0 (e : E) : GpFruit.Rank.Tate.extend D.aug (T (basis p e 0)) = F (GpFruit.Rank.Tate.extend C.aug (basis p e 0)) := by
    rw [ht]
    exact hc _
  have he := propagate C D π q a F hs T hts h0
  let U := (GpFruit.Rank.Tate.extend D.split.retract).comp (T.comp (GpFruit.Rank.Tate.extend C.bd))
  have hd (x : Coeffs p K J) : GpFruit.Rank.Tate.extend D.bd (U x) = T (GpFruit.Rank.Tate.extend C.bd x) := by
    have hz := DFunLike.congr_fun C.completed_zero x
    change GpFruit.Rank.Tate.extend C.aug (GpFruit.Rank.Tate.extend C.bd x) = 0 at hz
    have hv := DFunLike.congr_fun D.completed_sum (T (GpFruit.Rank.Tate.extend C.bd x))
    change GpFruit.Rank.Tate.extend D.bd (U x) + GpFruit.Rank.Tate.extend D.split.back (GpFruit.Rank.Tate.extend D.aug (T (GpFruit.Rank.Tate.extend C.bd x))) =
      T (GpFruit.Rank.Tate.extend C.bd x) at hv
    rwa [he,hz,map_zero,map_zero,add_zero] at hv
  rw [← D.degrees] at htb
  refine ⟨⟨T,U,hts,?_,he,hd,htb,?_⟩⟩
  · intro j x
    apply D.completed_inj
    rw [hd, C.bd_var, hts j, map_add, map_smul, map_smul, D.bd_var, hd]
  · exact (htb.pre hr _ (Tate.norm_extend C.bd)).post hr hu D.split.retract_low.lower

/- Identification of the polynomial translations with the parameter
shifts in the continuous trace comparison. -/
theorem translation (j : J) :
    GpFruit.Rank.Tate.extend (Tate.translate (padicValSubring p) j) =
      (mulVar j : Operator p E J) := by
  apply ext_basis
  intro e m
  rw [mulVar, shift_basis]
  change GpFruit.Rank.Tate.extend (Tate.translate (padicValSubring p) j) (Tate.basis p (e,m)) =
    Tate.basis p (e,m + Line.inc j)
  rw [Tate.extend_basis]
  change Tate.includeFinite (Tate.translate (padicValSubring p) j
    (Tate.unitVec _ (e,m))) = _
  rw [Tate.translate_unit]
  exact Tate.include_single _

variable {B : Type} [Fintype B]

def positive (a : B → padicValSubring p) (ha : Line.Nodes a)
    (U : Finset B) (t : ℕ) (hb : 1 ≤ Fintype.card B) (ht : t ≤ Fintype.card B+1)
    (hp : 1 ≤ t) (he : U.card = t-1) :
    Parametric p (Line.Generator U t) Empty (Option B) (Line.Index B) where
  toPresentation := Line.freePresentation a 1 ha U t hb ht hp he
  offset := Line.generatorShift U t
  degrees := rfl
  col j := GpFruit.Rank.Tate.extend (Line.column a 1 j)
  aug_var j v := by
    have hh := congrArg (fun A => GpFruit.Rank.Tate.extend A) (Line.free_param a 1 U t j)
    simp only [Tate.extend_comp, translation] at hh
    exact DFunLike.congr_fun hh v
  bd_var j v := by
    change GpFruit.Rank.Tate.extend (0 : Tate.Lattice p (Empty × Line.Mon B) →ₗ[padicValSubring p]
      Tate.Lattice p (Line.Source U t)) _ = mulVar j (GpFruit.Rank.Tate.extend (0 : Tate.Lattice p
      (Empty × Line.Mon B) →ₗ[padicValSubring p] Tate.Lattice p (Line.Source U t)) v)
    rw [Tate.extend_zero, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, map_zero]

def zeroLayer (a : B → padicValSubring p) (ha : Line.Nodes a)
    (hb : 1 ≤ Fintype.card B) :
    Parametric p (Option B) Unit (Option B) (Line.Index B) where
  toPresentation := Line.columnPresentation a 1 ha hb
  offset _ := 0
  degrees := by
    funext i
    change i.2.degree = 0 + i.2.degree
    rw [zero_add]
  col j := GpFruit.Rank.Tate.extend (Line.column a 1 j)
  aug_var j v := by
    have hh := congrArg (fun A => GpFruit.Rank.Tate.extend A) (Line.col_param a 1 j)
    simp only [Tate.extend_comp, translation] at hh
    exact DFunLike.congr_fun hh v
  bd_var j v := by
    have hh := congrArg (fun A => GpFruit.Rank.Tate.extend A) (Line.diagonal_param (padicValSubring p) j)
    simp only [Tate.extend_comp, translation] at hh
    exact DFunLike.congr_fun hh v

def Live (x : Ball p Y) : Prop := ∀ j, ¬C.valid j → x j = 0

lemma live_image (x : Coeffs p E J) : Live C (GpFruit.Rank.Tate.extend C.aug x) := by
  intro j hj
  apply norm_le_zero_iff.mp
  apply Tate.output_bound (GpFruit.Rank.Tate.extend C.aug) x j le_rfl
  intro i
  have hh := C.aug_mem (Tate.unit_mem (i := i) le_rfl)
  have hz (n : ℕ) (u : Tate.Lattice p Y)
      (hu : u ∈ Tate.validSlice (padicValSubring p) C.target C.valid n) : u j = 0 := by
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k,hk,_,rfl⟩ := hy
      have hn : j ≠ k := by rintro rfl; exact hj hk
      exact Finsupp.single_eq_of_ne hn
    | zero => rfl
    | add x y _ _ hx hy => rw [Finsupp.add_apply,hx,hy,add_zero]
    | smul c y _ hy => rw [Finsupp.smul_apply,hy,smul_zero]
  rw [Tate.extend_matrix]
  change ‖x i‖ * ‖(C.aug (Tate.unitVec _ i) j : ℂ_[p])‖ ≤ 0
  rw [hz _ _ hh]
  change ‖x i‖ * ‖(0 : ℂ_[p])‖ ≤ 0
  rw [norm_zero,mul_zero]

lemma live_fixed (x : Ball p Y) (hx : Live C x) :
    GpFruit.Rank.Tate.extend C.aug (GpFruit.Rank.Tate.extend C.split.back x) = x := by
  let T := (GpFruit.Rank.Tate.extend C.aug).comp (GpFruit.Rank.Tate.extend C.split.back)
  have he (i : Y) (hi : C.valid i) : T (Tate.basis p i) = Tate.basis p i := by
    rw [show T = GpFruit.Rank.Tate.extend (C.aug.comp C.split.back) from (Tate.extend_comp _ _).symm,
      Tate.extend_basis, LinearMap.comp_apply]
    change Tate.includeFinite (C.aug (C.split.back (Tate.unitVec _ i))) = _
    rw [C.split.section_valid i hi]
    exact Tate.include_single _
  have ht := (hasSum_points x).map T T.continuous
  have hu : T ∘ (fun i => x i • pt _ i) = fun i => x i • pt _ i := by
    funext i
    change T (x i • Tate.basis p i) = x i • Tate.basis p i
    by_cases hi : C.valid i
    · rw [map_smul, he i hi]
    · rw [hx i hi,zero_smul,map_zero]
  rw [hu] at ht
  exact ht.unique (hasSum_points x)

theorem lift_live [Fintype E] [Fintype J] {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (π : Equiv.Perm J) {q : ℂ_[p]} (hq : ‖q‖ ≤ ρ)
    {a : J → ℂ_[p]} (ha : ∀ j, ‖a j‖ ≤ 1)
    (F : Ball p Y →L[ℂ_[p]] Ball p Y)
    (hf : Travel ρ D.target F) (hv : ∀ x, Live C x → Live D (F x))
    (hs : ∀ j x, Live C x →
      F (C.col j x) = q • D.col (π j) (F x) + a j • F x) :
    Nonempty (Lifting C D π q a ρ F) := by
  apply lift C D hr hu π hq ha F hf
  · exact fun x => live_fixed D _ (hv _ (live_image C x))
  · intro j x
    rw [C.aug_var]
    exact hs _ _ (live_image C x)

/- The total affine substitution of a pair is computed on the input
variable. Its constant term uses the permutation of the first step. -/
section
variable {C D} {H : Parametric p E K J Y} {π σ : Equiv.Perm J}
  {q r : ℂ_[p]} {a b : J → ℂ_[p]} {ρ : ℝ}
  {F G : Ball p Y →L[ℂ_[p]] Ball p Y}

lemma combined {T V : Operator p E J} (ht : Semilinear T π q a)
    (hv : Semilinear V σ r b) :
    Semilinear (V.comp T) (π.trans σ) (q*r) (fun j => q*b (π j)+a j) := by
  intro j x
  simp only [ContinuousLinearMap.comp_apply, ht j, map_add, map_smul, hv (π j),
    Equiv.trans_apply, smul_add, smul_smul, add_smul, add_assoc]

lemma travel_norm {I Z : Type} {h : Z → ℕ}
    {V : Ball p I →L[ℂ_[p]] Ball p Z}
    (hv : Travel ρ h V) (hr : 0 ≤ ρ) (hu : ρ ≤ 1) : ‖V‖ ≤ 1 := by
  apply V.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  apply (WeightedC0.norm_le_iff (norm_nonneg x)).mpr
  intro j
  rw [PosReal.one_val, mul_one]
  apply Tate.output_bound V x j (norm_nonneg x)
  intro i
  exact (mul_le_of_le_one_right (norm_nonneg _) ((hv i j).trans
    (pow_le_one₀ hr hu))).trans (Tate.term_norm x i)

def Lifting.comp (N : Lifting D H σ r b ρ G) (M : Lifting C D π q a ρ F)
    (hr : 0 ≤ ρ) (hu : ρ ≤ 1) :
    Lifting C H (π.trans σ) (q*r) (fun j => q*b (π j)+a j) ρ (G.comp F) where
  base := N.base.comp M.base
  upper := N.upper.comp M.upper
  base_var := combined M.base_var N.base_var
  upper_var := combined M.upper_var N.upper_var
  square x := by
    rw [ContinuousLinearMap.comp_apply,N.square,M.square,ContinuousLinearMap.comp_apply]
  chain x := by
    rw [ContinuousLinearMap.comp_apply,N.chain,M.chain,ContinuousLinearMap.comp_apply]
  base_cost := N.base_cost.pre hr _ (travel_norm M.base_cost hr hu)
  upper_cost := N.upper_cost.pre hr _ (travel_norm M.upper_cost hr hu)

/- The choice of lifts can change the free maps. A homotopy with the
same output estimate is forced by injectivity of the boundary. -/
theorem homotopy (M N : Lifting C D π q a ρ F) (hr : 0 ≤ ρ) (hu : ρ ≤ 1) :
    ∃ L : Coeffs p E J →L[ℂ_[p]] Coeffs p K J,
      (∀ x, GpFruit.Rank.Tate.extend D.bd (L x) = M.base x - N.base x) ∧
      (∀ x, L (GpFruit.Rank.Tate.extend C.bd x) = M.upper x - N.upper x) ∧
      (∀ j x, L (mulVar j x) = q • mulVar (π j) (L x) + a j • L x) ∧
      Travel ρ D.rel L := by
  let L := (GpFruit.Rank.Tate.extend D.split.retract).comp (M.base - N.base)
  have h (x : Coeffs p E J) : GpFruit.Rank.Tate.extend D.bd (L x) = M.base x - N.base x := by
    have he := DFunLike.congr_fun D.completed_sum (M.base x - N.base x)
    change GpFruit.Rank.Tate.extend D.bd (L x) + GpFruit.Rank.Tate.extend D.split.back (GpFruit.Rank.Tate.extend D.aug (M.base x - N.base x)) =
      M.base x - N.base x at he
    rwa [map_sub (GpFruit.Rank.Tate.extend D.aug), M.square, N.square, sub_self, map_zero, add_zero] at he
  refine ⟨L,h,?_,?_,?_⟩
  · intro x
    apply D.completed_inj
    rw [h, map_sub, M.chain, N.chain]
  · intro j x
    apply D.completed_inj
    rw [h, M.base_var j, N.base_var j, map_add, map_smul, map_smul, D.bd_var, h, map_sub,
      smul_sub, smul_sub]
    abel
  · have ht : Travel ρ D.source (M.base - N.base) := by
      intro i j
      rw [ContinuousLinearMap.sub_apply, WeightedC0.sub_apply, sub_eq_add_neg]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [norm_neg]
      exact max_le (M.base_cost i j) (N.base_cost i j)
    exact ht.post hr hu D.split.retract_low.lower

end

end GpFruit.Rank.Lift
end
end

/- RankPeriod -/
section
open GammaDwork GammaProg.RH GammaProg.RH.Toric Finset
open GpFruit.Rank.Tate (Ball Travel extend)
open GpFruit.Silent.Tate
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Lift

variable {p : ℕ} [Fact p.Prime] {B : Type} [Fintype B]

theorem step_rate (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ ≤ Raw.Canonical.rate p := by
  rw [teich_norm_p,Raw.Canonical.rate]

def Supported (t : ℕ) (x : Ball p (Line.Index B)) : Prop :=
  ∀ i, ¬Line.usable t i → x i = 0

abbrev RowOp (p : ℕ) [Fact p.Prime] (B : Type) :=
  Ball p (Line.Index B) →L[ℂ_[p]] Ball p (Line.Index B)

structure Step (a b : B → padicValSubring p) (t : ℕ)
    (digit : Option B → ℕ) (U : RowOp p B) : Prop where
  cost : Travel (Raw.Canonical.rate p) Line.indexWeight U
  live : ∀ x, Supported t x → Supported t (U x)
  col : ∀ j x, Supported t x →
    U (GpFruit.Rank.Tate.extend (Line.column a 1 j) x) =
      (p : ℂ_[p]) • GpFruit.Rank.Tate.extend (Line.column b 1 j) (U x) + (digit j : ℂ_[p]) • U x

variable {a b : B → padicValSubring p} {t : ℕ} {digit : Option B → ℕ} {U : RowOp p B}

theorem Step.free (s : Step a b t digit U) (ha : Line.Nodes a) (hb : Line.Nodes b)
    (E : Finset B) (hc : 1 ≤ Fintype.card B) (ht : t ≤ Fintype.card B+1)
    (hp : 1 ≤ t) (he : E.card = t-1) :
    Nonempty (Lifting (positive a ha E t hc ht hp he) (positive b hb E t hc ht hp he)
      (Equiv.refl _) p (fun j => (digit j : ℂ_[p])) (Raw.Canonical.rate p) U) :=
  lift_live _ _ (Raw.Canonical.rate_pos p).le (Raw.Canonical.rate_lt_one p).le (Equiv.refl _) (step_rate p)
    (a := fun j => (digit j : ℂ_[p]))
    (fun j => IsUltrametricDist.norm_natCast_le_one _ (digit j)) U s.cost s.live s.col

theorem Step.zero (s : Step a b 0 digit U) (ha : Line.Nodes a) (hb : Line.Nodes b)
    (hc : 1 ≤ Fintype.card B) :
    Nonempty (Lifting (zeroLayer a ha hc) (zeroLayer b hb hc)
      (Equiv.refl _) p (fun j => (digit j : ℂ_[p])) (Raw.Canonical.rate p) U) :=
  lift_live _ _ (Raw.Canonical.rate_pos p).le (Raw.Canonical.rate_lt_one p).le (Equiv.refl _) (step_rate p)
    (a := fun j => (digit j : ℂ_[p]))
    (fun j => IsUltrametricDist.norm_natCast_le_one _ (digit j)) U s.cost s.live s.col

section
variable {E K J Y : Type} {C : Parametric p E K J Y}
  {π : Equiv.Perm J} {q : ℂ_[p]} {c : J → ℂ_[p]} {ρ : ℝ}
  {F : Ball p Y →L[ℂ_[p]] Ball p Y}

abbrev asBlock {I : Type} (V : Ball p I →L[ℂ_[p]] Ball p I)
    (h : IsNuclear V) : Nuclear.Block p := ⟨I,fun _ => PosReal.one,V,h⟩

/- The return map on the ambient row space may be extended away from
its legal indices. This construction computes the trace on the image
of the augmentation, independently of that extension. -/
def returnMap (M : Lifting C C π q c ρ F) : Ball p Y →L[ℂ_[p]] Ball p Y :=
  (GpFruit.Rank.Tate.extend C.aug).comp (M.base.comp (GpFruit.Rank.Tate.extend C.split.back))

lemma return_apply (M : Lifting C C π q c ρ F) (x : Ball p Y) :
    returnMap M x = F (GpFruit.Rank.Tate.extend C.aug (GpFruit.Rank.Tate.extend C.split.back x)) :=
  M.square _

lemma return_on_live (M : Lifting C C π q c ρ F) {x : Ball p Y} (hx : Live C x) :
    returnMap M x = F x := by
  rw [return_apply, live_fixed C x hx]

theorem Lifting.upper_nuclear (M : Lifting C C π q c ρ F) (hn : IsNuclear M.base) :
    IsNuclear M.upper := by
  have h : (GpFruit.Rank.Tate.extend C.split.retract).comp (M.base.comp (GpFruit.Rank.Tate.extend C.bd)) = M.upper := by
    apply ContinuousLinearMap.ext
    intro x
    change GpFruit.Rank.Tate.extend C.split.retract (M.base (GpFruit.Rank.Tate.extend C.bd x)) = M.upper x
    rw [← M.chain]
    exact DFunLike.congr_fun C.completed_left (M.upper x)
  rw [← h]
  exact (hn.comp_right _).comp_left _

def Lifting.resolution (M : Lifting C C π q c ρ F) (hn : IsNuclear M.base) :
    Nuclear.Resolution (asBlock M.upper (M.upper_nuclear hn)) (asBlock M.base hn)
      (asBlock (returnMap M) ((hn.comp_right _).comp_left _)) where
  inc := GpFruit.Rank.Tate.extend C.bd
  ret := GpFruit.Rank.Tate.extend C.split.retract
  aug := GpFruit.Rank.Tate.extend C.aug
  back := GpFruit.Rank.Tate.extend C.split.back
  split x := DFunLike.congr_fun C.completed_sum x
  left x := DFunLike.congr_fun C.completed_left x
  zero x := DFunLike.congr_fun C.completed_zero x
  lower x := (M.chain x).symm
  upper x := by
    change GpFruit.Rank.Tate.extend C.aug (M.base x) = returnMap M (GpFruit.Rank.Tate.extend C.aug x)
    rw [return_on_live M (live_image C x), M.square]
  supported x := live_fixed C _ (live_image C (M.base (GpFruit.Rank.Tate.extend C.split.back x)))

theorem Lifting.power_trace (M : Lifting C C π q c ρ F) (hn : IsNuclear M.base)
    {n : ℕ} (h : 1 ≤ n) :
    nuclearTrace (M.base^n) - nuclearTrace (M.upper^n) = nuclearTrace (returnMap M ^ n) :=
  (M.resolution hn).alternating h

theorem Lifting.trace_on_rows [Fintype E] [Fintype J]
    (M : Lifting C C π q c ρ F) (hq : ‖q‖ < 1) (hc : ∀ j, ‖c j‖ ≤ 1)
    (hn : IsNuclear F) (hv : ∀ x, Live C (F x)) {n : ℕ} (h : 1 ≤ n) :
    nuclearTrace (M.base^n) - nuclearTrace (M.upper^n) = nuclearTrace (F^n) := by
  have hb := (trace_formula M.base_var hq hc).1
  let R : Nuclear.Resolution (asBlock M.upper (M.upper_nuclear hb)) (asBlock M.base hb)
      (asBlock F hn) :=
    { inc := GpFruit.Rank.Tate.extend C.bd
      ret := GpFruit.Rank.Tate.extend C.split.retract
      aug := GpFruit.Rank.Tate.extend C.aug
      back := GpFruit.Rank.Tate.extend C.split.back
      split := fun x => DFunLike.congr_fun C.completed_sum x
      left := fun x => DFunLike.congr_fun C.completed_left x
      zero := fun x => DFunLike.congr_fun C.completed_zero x
      lower := fun x => (M.chain x).symm
      upper := M.square
      supported := fun x => live_fixed C _ (hv x) }
  exact R.alternating h

end
end GpFruit.Rank.Lift
end
end

/- RankMulti -/
section
open GammaDwork Finset GpFruit.Silent.Tate
open GpFruit.Rank.Tate (Ball Travel wordWeight)
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Multi

variable {p : ℕ} [Fact p.Prime] {A J K E : Type}

lemma full_degree [Fintype J] (n : J →₀ ℕ) : n.degree = ∑ j, n j := by
  exact Finsupp.sum_fintype n (fun _ k => k) (by simp)

variable [Fintype A] [Fintype J] (σ : Equiv.Perm A)

lemma sum_degree (n : (A × J) →₀ ℕ) :
    (∑ i, (rowExp σ n i).degree) = n.degree := by
  simp_rw [full_degree]
  rw [Fintype.sum_prod_type]
  exact Equiv.sum_comp σ (fun i => ∑ j, n (i,j))

lemma exp_add (v : (A × J) →₀ ℕ) (i : A) (j : J) :
    rowExp σ (v + Line.inc (σ i,j)) i = rowExp σ v i + Line.inc j := by
  ext k
  simp [rowExp, Line.inc, Finsupp.single_apply]

lemma exp_add_other (v : (A × J) →₀ ℕ) (i : A) (j : J) {l : A} (hl : l ≠ i) :
    rowExp σ (v + Line.inc (σ i,j)) l = rowExp σ v l := by
  ext k
  simp [rowExp, Line.inc, hl]

lemma exp_sub (v : (A × J) →₀ ℕ) (i : A) (j : J) :
    rowExp σ (v - Line.inc (σ i,j)) i = rowExp σ v i - Line.inc j := by
  ext k
  simp [rowExp, Line.inc, Finsupp.tsub_apply, Finsupp.single_apply]

lemma exp_sub_other (v : (A × J) →₀ ℕ) (i : A) (j : J) {l : A} (hl : l ≠ i) :
    rowExp σ (v - Line.inc (σ i,j)) l = rowExp σ v l := by
  ext k
  simp [rowExp, Line.inc, Finsupp.tsub_apply, hl]

lemma exp_le (v : (A × J) →₀ ℕ) (i : A) (j : J) :
    Line.inc (σ i,j) ≤ v ↔ Line.inc j ≤ rowExp σ v i := by
  rw [Line.inc, Line.inc, Finsupp.single_le_iff, Finsupp.single_le_iff]
  rfl

variable {B : A → Type} [∀ i, Fintype (B i)]

def totalShift (e : ∀ i, B i → ℕ) (x : ∀ i, B i) := ∑ i, e i (x i)

theorem product_paid {ρ : ℝ} (hr : 0 ≤ ρ) (e : ∀ i, B i → ℕ)
    (x : ∀ i, Coeffs p (B (σ i)) J) (hx : ∀ i, Lift.Paid ρ (e (σ i)) (x i)) :
    Lift.Paid ρ (totalShift e) (rowProduct (B := B) σ x) := by
  rintro ⟨f,n⟩
  change ‖∏ i, x i (f (σ i),rowExp σ n i)‖ ≤ ρ ^ ((∑ i, e i (f i)) + n.degree)
  rw [norm_prod]
  calc
    _ ≤ ∏ i, ρ ^ (e (σ i) (f (σ i)) + (rowExp σ n i).degree) :=
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hx i (f (σ i),rowExp σ n i))
    _ = _ := by
      rw [prod_pow_eq_pow_sum, sum_add_distrib, sum_degree,
        Equiv.sum_comp σ (fun i => e i (f i))]

omit [Fintype A] [Fintype J] in
theorem rename_paid {ρ : ℝ} (hr : 0 ≤ ρ) (e : E → ℕ) (f : J → K)
    {x : Coeffs p E J} (hx : Lift.Paid ρ e x) :
    Lift.Paid ρ e (rename f x) := by
  rintro ⟨g,n⟩
  apply Tate.output_bound _ _ _ (pow_nonneg hr _)
  rintro ⟨g',v⟩
  change ‖x (g',v)‖ * ‖rename f (basis p g' v) (g,n)‖ ≤ _
  rw [rename_basis,basis_apply]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rw [norm_one,mul_one,wordWeight,Finsupp.degree_mapDomain]
    exact hx (g,v)
  · rw [norm_zero,mul_zero]
    exact pow_nonneg hr _

theorem product_step (x y : ∀ i, Coeffs p (B (σ i)) J)
    (i : A) (j : J) (q c : ℂ_[p])
    (hi : y i = q • mulVar j (x i) + c • x i)
    (ho : ∀ l, l ≠ i → y l = x l) :
    rowProduct (B := B) σ y =
      q • mulVar (σ i,j) (rowProduct (B := B) σ x) + c • rowProduct (B := B) σ x := by
  apply WeightedC0.ext
  rintro ⟨f,n⟩
  let value (u : ∀ i, Coeffs p (B (σ i)) J) (m : (A × J) →₀ ℕ) (k : A) :=
    u k (f (σ k),rowExp σ m k)
  let rest := ∏ k ∈ univ.erase i, value x n k
  have hx (m : (A × J) →₀ ℕ) :
      rowProduct (B := B) σ x (f,m) = value x m i * ∏ k ∈ univ.erase i, value x m k :=
    (mul_prod_erase univ (value x m) (mem_univ i)).symm
  have hy : rowProduct (B := B) σ y (f,n) = value y n i * rest := by
    change (∏ k, value y n k) = _
    rw [← mul_prod_erase univ (value y n) (mem_univ i)]
    congr 1
    apply prod_congr rfl
    intro k hk
    unfold value
    rw [ho k (mem_erase.mp hk).1]
  have hrest : (∏ k ∈ univ.erase i, value x (n-Line.inc (σ i,j)) k) = rest := by
    apply prod_congr rfl
    intro k hk
    unfold value
    rw [exp_sub_other σ n i j (mem_erase.mp hk).1]
  have hc : value y n i = q * (if Line.inc j ≤ rowExp σ n i then
        x i (f (σ i),rowExp σ n i - Line.inc j) else 0) + c * value x n i := by
    unfold value
    rw [hi,WeightedC0.add_apply,WeightedC0.smul_apply,WeightedC0.smul_apply,mulVar,shift_coeff]
    rfl
  rw [hy, hc, WeightedC0.add_apply, WeightedC0.smul_apply, WeightedC0.smul_apply,
    mulVar, shift_coeff, hx n]
  change _ = q * (if Line.inc (σ i,j) ≤ n then
      rowProduct (B := B) σ x (f,n-Line.inc (σ i,j)) else 0) + c * (value x n i * rest)
  simp only [exp_le]
  rw [hx,hrest]
  have he : value x (n-Line.inc (σ i,j)) i =
      x i (f (σ i),rowExp σ n i - Line.inc j) := by
    unfold value
    rw [exp_sub]
  rw [he]
  split <;> ring

abbrev Family (p : ℕ) [Fact p.Prime] (B : A → Type) (J : Type) (σ : Equiv.Perm A) :=
  ∀ i, Coeffs p (B i) J →L[ℂ_[p]] Coeffs p (B (σ i)) J

def Seeds (T : Family p B J σ) (i : A) (e : B i) := T i (basis p e 0)

variable (τ : Equiv.Perm J) {q : ℂ_[p]} {a : J → ℂ_[p]}

def RowMaps (T : Family p B J σ) (q : ℂ_[p]) (a : J → ℂ_[p]) : Prop :=
  ∀ i j x, T i (mulVar j x) = q • mulVar (τ j) (T i x) + a j • T i x

/- The branch constructed from the constant columns really is the
completed tensor action, on every monomial with independent parameters. -/
theorem product_basis (T : Family p B J σ) (hs : RowMaps σ τ T q a)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (e : ∀ i, B i) (v : (A × J) →₀ ℕ) :
    branch (Equiv.prodCongr σ τ) hq (a := a ∘ Prod.snd) (fun j => ha j.2)
      (productColumns σ (Seeds σ T)) (basis p e v) =
    rowProduct (B := B) σ (fun i => T i (basis p (e i) (rowExp (Equiv.refl A) v i))) := by
  let U := branch (Equiv.prodCongr σ τ) hq (a := a ∘ Prod.snd) (fun j => ha j.2)
    (productColumns σ (Seeds σ T))
  have hu : Semilinear U (Equiv.prodCongr σ τ) q (a ∘ Prod.snd) :=
    branch_semilinear _ _ _ _
  induction v using steps with
  | hz =>
    rw [branch_constant]
    have he (i : A) : rowExp (Equiv.refl A) (0 : (A × J) →₀ ℕ) i = 0 := by
      ext k
      simp [rowExp]
    simp only [he]
    rfl
  | hs v j ih =>
    obtain ⟨i,j⟩ := j
    rw [← shift_basis]
    change U (mulVar (i,j) (basis p e v)) =
      rowProduct (B := B) σ (fun k => T k (basis p (e k)
        (rowExp (Equiv.refl A) (v+Line.inc (i,j)) k)))
    rw [hu]
    change U (basis p e v) = _ at ih
    rw [ih]
    symm
    apply product_step σ _ _ i (τ j) q (a j)
    · rw [show rowExp (Equiv.refl A) (v+Line.inc (i,j)) i =
          rowExp (Equiv.refl A) v i + Line.inc j from exp_add (Equiv.refl A) v i j]
      exact (congrArg (T i) (shift_basis (Line.inc j) (e i) _).symm).trans (hs i j _)
    · intro k hk
      rw [show rowExp (Equiv.refl A) (v+Line.inc (i,j)) k =
          rowExp (Equiv.refl A) v k from exp_add_other (Equiv.refl A) v i j hk]

theorem both_cost {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (hq : ‖q‖ ≤ ρ) (ha : ∀ j, ‖a j‖ ≤ 1)
    (e : ∀ i, B i → ℕ) (T : Family p B J σ)
    (ht : ∀ i, Travel ρ (wordWeight (e (σ i))) (T i)) :
    let G := productColumns σ (Seeds σ T)
    Travel ρ (wordWeight (totalShift e))
      (branch (Equiv.prodCongr σ τ) (hq.trans hu) (a := a ∘ Prod.snd) (fun k => ha k.2) G) ∧
    Travel ρ (wordWeight (totalShift e))
      (branch τ (hq.trans hu) ha (fun f => GpFruit.Silent.Tate.diagonal (G f))) := by
  intro G
  have hg (f : ∀ i, B i) : Lift.Paid ρ (totalShift e) (G f) :=
    product_paid σ hr e _ fun i => ht i (f i,0)
  constructor
  · apply Lift.of_constants hr _ (Equiv.prodCongr σ τ) hq (a := a ∘ Prod.snd)
      (fun j => ha j.2) (branch_semilinear _ _ _ _)
    intro f
    rw [branch_constant]
    exact hg f
  · apply Lift.of_constants hr _ τ hq ha (branch_semilinear _ _ _ _)
    intro f
    rw [branch_constant]
    exact rename_paid hr _ Prod.snd (hg f)

end GpFruit.Rank.Multi
end
end


end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Calibration
section
/- A small perturbation of a parametrized presentation. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical

open Rank.Lift
open Silent.Tate (Coeffs mulVar shift_basis steps)
variable {p : ℕ} [Fact p.Prime] {E K J Y : Type} [Fintype J]
variable {C : Parametric p E K J Y} {Z : J → Op p Y}

abbrev aug (C : Parametric p E K J Y) := Rank.Tate.extend C.aug
abbrev bd (C : Parametric p E K J Y) := Rank.Tate.extend C.bd
abbrev back (C : Parametric p E K J Y) := Rank.Tate.extend C.split.back
abbrev varPt (p : ℕ) [Fact p.Prime] (e : E) (v : J →₀ ℕ) := Silent.Tate.basis p e v

lemma tilt_aug (C : Parametric p E K J Y) : Tilt C.source C.target 0 (aug C) :=
  Tilt.lower C.filtered_aug.lower

lemma tilt_back (C : Parametric p E K J Y) : Tilt C.target C.source 0 (back C) :=
  Tilt.lower C.split.back_low.lower

lemma norm_aug (C : Parametric p E K J Y) (e : E) (v : J →₀ ℕ) :
    ‖aug C (varPt p e v)‖ ≤ 1 := by
  simpa only [varPt,Silent.Tate.basis_norm,mul_one] using
    ((aug C).le_opNorm (varPt p e v)).trans (mul_le_of_le_one_left
      (norm_nonneg _) (Rank.Tate.norm_extend C.aug))

lemma source_add (C : Parametric p E K J Y) (e : E) (v : J →₀ ℕ) (j : J) :
    C.source (e,v+Finsupp.single j 1) = C.source (e,v)+1 := by
  rw [C.degrees]
  simp [Rank.Tate.wordWeight,Finsupp.degree_single,Nat.add_assoc]

structure Fields (C : Parametric p E K J Y) (Z : J → Op p Y) : Prop where
  commute : ∀ j k, Commute (Z j) (Z k)
  tilt : ∀ j, Tilt C.target C.target 1 (Z j)
  live : ∀ j x, Live C (Z j x)
  near : ∀ j x, Live C x → ‖x‖ ≤ 1 → ‖Z j x - C.col j x‖ ≤ rate p

structure Seeds (C : Parametric p E K J Y) where
  value : E → Space p Y
  live : ∀ e, Live C (value e)
  paid : ∀ e y, ‖value e y‖ ≤ rate p ^ (C.target y - C.source (e,0))
  near : ∀ e, ‖value e - aug C (varPt p e 0)‖ ≤ rate p

def initialSeeds (C : Parametric p E K J Y) : Seeds C where
  value e := aug C (varPt p e 0)
  live _ := live_image C _
  paid e y := tilt_aug C (e,0) y
  near e := by rw [sub_self,norm_zero]; exact (rate_pos p).le

namespace Fields
variable (s : Fields C Z) (r : Seeds C)

def stack (Z : J → Op p Y) (v : J →₀ ℕ) (x : Space p Y) : List J → Space p Y
  | [] => x
  | j::js => (Z j ^ v j) (stack Z v x js)

include s in
lemma stack_inc (v : J →₀ ℕ) (x : Space p Y) (j : J) (u : List J) (hu : u.Nodup) :
    stack Z (v+Finsupp.single j 1) x u =
      if j ∈ u then Z j (stack Z v x u) else stack Z v x u := by
  induction u with
  | nil => simp [stack]
  | cons i u ih =>
    rw [List.nodup_cons] at hu
    rw [stack,ih hu.2,stack]
    simp only [List.mem_cons]
    by_cases hij : i = j
    · subst i
      simp only [Finsupp.add_apply,Finsupp.single_eq_same,ite_eq_right hu.1,ite_true,true_or,
        pow_succ',ContinuousLinearMap.mul_apply]
    have he : (v+Finsupp.single j 1 : J →₀ ℕ) i = v i := by simp [Finsupp.single_eq_of_ne hij]
    simp only [he,or_iff_right (Ne.symm hij)]
    split
    · exact DFunLike.congr_fun ((s.commute i j).pow_left (v i)).eq _
    rfl

def point (Z : J → Op p Y) (r : Seeds C) (e : E) (v : J →₀ ℕ) :=
  stack Z v (r.value e) univ.toList

lemma point_zero (Z : J → Op p Y) (r : Seeds C) (e : E) : point Z r e 0 = r.value e := by
  unfold point
  induction (univ : Finset J).toList with
  | nil => rfl
  | cons i u ih => simp only [stack,Finsupp.zero_apply,pow_zero,one_apply_eq_self,ih]

include s in
lemma point_inc (e : E) (v : J →₀ ℕ) (j : J) :
    point Z r e (v+Finsupp.single j 1) = Z j (point Z r e v) := by
  unfold point
  rw [s.stack_inc _ _ _ _ (nodup_toList _),ite_eq_left (by simp)]

include s in
lemma point_live (e : E) (v : J →₀ ℕ) : Live C (point Z r e v) := by
  induction v using steps with
  | hz => rw [point_zero]; exact r.live e
  | hs v j _ => rw [s.point_inc];exact s.live _ _

include s in
lemma point_pay (e : E) (v : J →₀ ℕ) (y : Y) :
    ‖point Z r e v y‖ ≤ rate p ^ (C.target y - C.source (e,v)) := by
  induction v using steps generalizing y with
  | hz => rw [point_zero]; exact r.paid _ _
  | hs v j ih =>
    rw [s.point_inc,source_add]
    apply Rank.Tate.output_bound _ _ _ (pow_nonneg (rate_pos p).le _)
    intro z
    refine (mul_le_mul (ih z) (s.tilt j z y) (norm_nonneg _) (pow_nonneg (rate_pos p).le _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)

include s in
lemma point_norm (e : E) (v : J →₀ ℕ) : ‖point Z r e v‖ ≤ 1 := by
  apply (WeightedC0.norm_le_iff zero_le_one).mpr
  intro y
  simp only [PosReal.one_val,mul_one]
  exact (s.point_pay r e v y).trans (pow_le_one₀ (rate_pos p).le (rate_lt_one p).le)


include s in
lemma point_near (e : E) (v : J →₀ ℕ) :
    ‖point Z r e v - aug C (varPt p e v)‖ ≤ rate p := by
  induction v using steps with
  | hz => rw [point_zero]; exact r.near e
  | hs v j ih =>
    have he : aug C (varPt p e (v+Finsupp.single j 1)) = C.col j (aug C (varPt p e v)) := by
      unfold varPt
      rw [← shift_basis]
      exact C.aug_var _ _
    rw [s.point_inc,he,← sub_add_sub_cancel _ (Z j (aug C (varPt p e v)))]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ (s.near j _ (live_image C _) (norm_aug C e v)))
    rw [← map_sub]
    exact ((Z j).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (s.tilt j).norm).trans ih)

def read : Hom p (E × (J →₀ ℕ)) Y :=
  WeightedC0.mkCLM (fun i => point Z r i.1 i.2) 1 zero_le_one
    (fun i => by simpa only [PosReal.one_val,mul_one] using s.point_norm r i.1 i.2)

lemma read_pt (e : E) (v : J →₀ ℕ) : s.read r (varPt p e v) = point Z r e v :=
  mk_points _ _ _ _

lemma read_zero (e : E) : s.read r (varPt p e 0) = r.value e := by rw [read_pt,point_zero]

lemma read_mul (j : J) (x : Coeffs p E J) :
    s.read r (mulVar j x) = Z j (s.read r x) := by
  have he : (s.read r).comp (mulVar j) = (Z j).comp (s.read r) := by
    apply Silent.Tate.ext_basis
    intro e v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,mulVar,shift_basis]
    change s.read r (varPt p e _) = Z j (s.read r (varPt p e v))
    rw [read_pt,read_pt,s.point_inc]
  exact DFunLike.congr_fun he x

lemma read_tilt : Tilt C.source C.target 0 (s.read r) := by
  rintro ⟨e,v⟩ y
  change ‖s.read r (varPt p e v) y‖ ≤ _
  rw [s.read_pt]
  exact s.point_pay r e v y

lemma read_near : Near (s.read r) (aug C) := by
  apply op_bound_basis _ (rate_pos p).le
  rintro ⟨e,v⟩
  change ‖s.read r (varPt p e v) - aug C (varPt p e v)‖ ≤ _
  rw [read_pt]
  exact s.point_near r e v

lemma read_live (x : Coeffs p E J) : Live C (s.read r x) := by
  intro y hy
  apply norm_le_zero_iff.mp
  apply Rank.Tate.output_bound _ _ _ le_rfl
  rintro ⟨e,v⟩
  have he : s.read r (varPt p e v) y = 0 := by
    rw [read_pt]; exact s.point_live r e v y hy
  change _ * ‖s.read r (varPt p e v) y‖ ≤ _
  rw [he,norm_zero,mul_zero]

def Resolves : Prop := ∀ k, s.read r (bd C (varPt p k 0)) = 0

lemma kernel (hr : s.Resolves r) (x : Coeffs p K J) : s.read r (bd C x) = 0 := by
  have he : (s.read r).comp (bd C) = 0 := by
    apply Silent.Tate.ext_basis
    intro k v
    change s.read r (bd C (varPt p k v)) = 0
    induction v using steps with
    | hz => exact hr k
    | hs v j ih =>
      have hv : bd C (varPt p k (v+Finsupp.single j 1)) = mulVar j (bd C (varPt p k v)) := by
        unfold varPt
        rw [← shift_basis]
        exact C.bd_var _ _
      rw [hv,read_mul,ih,map_zero]
  exact DFunLike.congr_fun he x

def calibrate : Op p Y := 1 + (s.read r - aug C).comp (back C)

lemma cal_tilt : Tilt C.target C.target 0 (s.calibrate r) :=
  (Tilt.one _ _).add (((s.read_tilt r).sub (tilt_aug C)).after (tilt_back C))

lemma cal_near : Near (s.calibrate r) 1 := by
  rw [Near,calibrate,add_sub_cancel_left]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (tilt_back C).norm).trans (s.read_near r))

lemma cal_iff (x : Space p Y) : Live C (s.calibrate r x) ↔ Live C x := by
  have he (y : Y) (hy : ¬C.valid y) : s.calibrate r x y = x y := by
    rw [calibrate,ContinuousLinearMap.add_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply,WeightedC0.add_apply,WeightedC0.sub_apply,s.read_live r _ y hy,
      show aug C (back C x) y = 0 from live_image C _ _ hy,sub_zero,add_zero]
  exact ⟨fun h y hy => (he y hy).symm.trans (h y hy),fun h y hy => (he y hy).trans (h y hy)⟩

lemma cal_aug (hr : s.Resolves r) (x : Coeffs p E J) :
    s.calibrate r (aug C x) = s.read r x := by
  have hh : bd C (Rank.Tate.extend C.split.retract x) + back C (aug C x) = x :=
    DFunLike.congr_fun C.completed_sum x
  have he := congrArg (s.read r) hh
  rw [map_add,kernel s r hr,zero_add] at he
  have ha : aug C (back C (aug C x)) = aug C x := DFunLike.congr_fun C.completed_fixed x
  rw [calibrate,ContinuousLinearMap.add_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply,ha,he]
  abel

lemma cal_col (hr : s.Resolves r) (j : J) (x : Space p Y) (hx : Live C x) :
    s.calibrate r (C.col j x) = Z j (s.calibrate r x) := by
  have he : aug C (back C x) = x := live_fixed C x hx
  have hv : C.col j (aug C (back C x)) = aug C (mulVar j (back C x)) := (C.aug_var _ _).symm
  rw [← he,hv,cal_aug s r hr,cal_aug s r hr,read_mul]

end Fields


structure Calibration (g : Y → ℕ) (P : Y → Prop) (W Z : J → Op p Y) where
  f : Op p Y
  u : Op p Y
  fu : f*u = 1
  uf : u*f = 1
  tf : Tilt g g 0 f
  tu : Tilt g g 0 u
  near : Near f 1
  legal : ∀ x, Cut.Live P (f x) ↔ Cut.Live P x
  col : ∀ j x, Cut.Live P x → f (W j x) = Z j (f x)

lemma Fields.solution (s : Fields C Z) (r : Seeds C) (hr : s.Resolves r) :
    Nonempty (Calibration C.target C.valid C.col Z) := by
  obtain ⟨u,hu,h₁,h₂⟩ := (s.cal_tilt r).inverse (s.cal_near r)
  exact ⟨⟨s.calibrate r,u,h₁,h₂,s.cal_tilt r,hu,s.cal_near r,s.cal_iff r,s.cal_col r hr⟩⟩

namespace Calibration

variable {g : Y → ℕ} {P : Y → Prop} {W : J → Op p Y}
variable (T : Calibration g P W Z)

lemma fu_apply (x : Space p Y) : T.f (T.u x) = x := by
  rw [← ContinuousLinearMap.mul_apply,T.fu,one_apply_eq_self]

lemma uf_apply (x : Space p Y) : T.u (T.f x) = x := by
  rw [← ContinuousLinearMap.mul_apply,T.uf,one_apply_eq_self]

lemma live {x : Space p Y} (hx : Cut.Live P x) : Cut.Live P (T.f x) := (T.legal _).mpr hx

lemma live_u {x : Space p Y} (hx : Cut.Live P x) : Cut.Live P (T.u x) :=
  (T.legal _).mp (by rwa [fu_apply])

lemma reverse (j : J) {x : Space p Y} (hx : Cut.Live P x) :
    T.u (Z j x) = W j (T.u x) := by
  have he := T.col j (T.u x) (T.live_u hx)
  rw [fu_apply] at he
  rw [← he,uf_apply]

lemma near_u : Near T.u 1 := by
  have he : T.u - 1 = -(T.f-1)*T.u := by rw [neg_mul,sub_mul,T.fu,one_mul,neg_sub]
  rw [Near,he,neg_mul,norm_neg]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) T.tu.norm).trans T.near)

end Calibration

namespace Switch
open Fiber.Row
open Rank.Line (usable indexWeight Nodes)
open Float (rawSpace quotient Chart)
variable {B : Type} [Fintype B] [DecidableEq B]
variable {c : Coeff B (Bar p)} {F : Rank.Chart.Frame B (padicValSubring p)}
variable (S : Switch c) (C : Chart F c)

abbrev Coord (t : ℕ) :=
  Calibration indexWeight (usable t) (fun j => Rank.Tate.extend (Rank.Line.column F.a 1 j))
    (S.column C t)

def fields {t : ℕ} (P : Parametric p E K (Option B) (Rank.Line.Index B))
    (ht : P.target = indexWeight) (hv : P.valid = usable t)
    (hc : ∀ j, P.col j = Rank.Tate.extend (Rank.Line.column F.a 1 j)) :
    Fields P (S.column C t) where
  commute := S.column_comm C t
  tilt j := by rw [ht];exact S.column_tilt C t j
  live j x := by unfold Live;rw [hv]; exact S.column_live C t j x
  near j x hx hn := by
    unfold Live at hx
    rw [hv] at hx
    rw [hc]
    exact S.column_apply_near C j hx hn

lemma coord_free (hn : Nodes F.a) (V : Finset B) (t : ℕ) (hb : 1 ≤ Fintype.card B)
    (ht : t ≤ Fintype.card B+1) (hp : 1 ≤ t) (he : V.card = t-1) :
    Nonempty (S.Coord C t) := by
  let P := positive F.a hn V t hb ht hp he
  let s := S.fields C (t:=t) P rfl rfl (fun _ => rfl)
  exact s.solution (initialSeeds P) (fun k => k.elim)

def zeroFields (hn : Nodes F.a) (hb : 1 ≤ Fintype.card B) :
    Fields (zeroLayer F.a hn hb) (S.column C 0) :=
  S.fields C _ rfl rfl (fun _ => rfl)

lemma coord_zero (hn : Nodes F.a) (hb : 1 ≤ Fintype.card B)
    (r : Seeds (zeroLayer F.a hn hb)) (hr : (∑ j, S.column C 0 j (r.value j)) = 0) :
    Nonempty (S.Coord C 0) := by
  let s := S.zeroFields C hn hb
  refine s.solution r ?_
  intro k
  cases k
  have he : bd (zeroLayer F.a hn hb) (varPt p () 0) =
      ∑ j : Option B, mulVar j (varPt p j 0) := by
    change Rank.Tate.extend (Rank.Line.diagonal B (padicValSubring p))
      (Rank.Tate.basis p ((),0)) = _
    rw [Rank.Tate.extend_basis]
    change Rank.Tate.includeFinite (Rank.Line.diagonal B (padicValSubring p)
      (Rank.Tate.unitVec _ ((),0))) = _
    rw [Rank.Line.diagonal_unit,Cut.include_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [varPt,mulVar,shift_basis]
    exact Rank.Tate.include_single _
  rw [he,map_sum]
  simpa only [s.read_mul,s.read_zero] using hr
end Switch
end GpFruit.Raw.Canonical


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Cofactors
section
/- The relation at level zero, obtained by alternating the row factors. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric Equiv
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical
open Cut

variable {p t n : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {M : Finset B} {i l : B} {j k : J}
variable {c : B → Option J → Bar p}

def strand (c : B → Option J → Bar p) (i : B) (j : J) (n : ℕ) : Op p (Index B J) :=
  (jump p n * teichLift p (c i (some j)) ^ p^n) • along p (hop i (some j) (p^n-1))

lemma strand_jump (c : B → Option J → Bar p) (i : B) (j : J) (n : ℕ) :
    along p (shift i none) * strand c i j n = jumpMap c i (some j) n := by
  apply eq_points
  intro x
  have he : shift i none (hop i (some j) (p^n-1) x) = slide (p^n) i (some j) x := by
    have hp := pow_pos (Fact.out : p.Prime).pos n
    ext u
    · by_cases hu : u = i <;> simp [shift,hop,raiseX,slide,hu] <;> omega
    by_cases hu : u = j <;> simp [shift,hop,raiseX,slide,hu] <;> omega
  simp only [ContinuousLinearMap.mul_apply,strand,jumpMap,ContinuousLinearMap.smul_apply,
    along_basis,map_smul,along_slide,he]

lemma strand_summable (c : B → Option J → Bar p) (i : B) (j : J) :
    Summable (strand c i j) :=
  (summable_nat_add_iff 1).mp (pulseMap_summable c i (some j))

lemma strand_zero (c : B → Option J → Bar p) (i : B) (j : J) :
    strand c i j 0 = teichLift p (c i (some j)) • along p (raiseX (some j)) := by
  have he : (hop i (some j) 0 : Index B J → Index B J) = raiseX (some j) := by
    funext x; rw [hop,slide_zero]
  rw [strand,pow_zero,pow_one,jump_zero,one_mul,Nat.sub_self,he]

def strandSum (c : B → Option J → Bar p) (i : B) (j : J) : Op p (Index B J) :=
  ∑' n, strand c i j n

lemma strandSum_near (c : B → Option J → Bar p) (i : B) (j : J) :
    Near (strandSum c i j) (strand c i j 0) := by
  rw [Near,strandSum,(strand_summable c i j).tsum_eq_zero_add,add_sub_cancel_left]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (rate_pos p).le
  exact fun r => (pulseMap_norm c i (some j) r).trans
    (pow_le_of_le_one (rate_pos p).le (rate_lt_one p).le (Nat.succ_ne_zero _))

lemma strandSum_flux (c : B → Option J → Bar p) (i : B) (j : J) :
    along p (shift i none) * strandSum c i j = flux c i (some j) := by
  rw [strandSum,← (strand_summable c i j).tsum_mul_left]
  exact tsum_congr (strand_jump c i j)

lemma strandSum_comm (c : B → Option J → Bar p) (i l : B) (j k : J) :
    Commute (strandSum c i j) (strandSum c l k) := by
  apply Commute.tsum_left
  intro n
  apply Commute.tsum_right
  intro m
  unfold strand
  apply Commute.smul_left
  apply Commute.smul_right
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,along_basis]
  exact congrArg (basis p) (hop_comm _ _ _ _ _ _ _)

lemma strandSum_deg (h : j ≠ k) :
    Commute (xdeg p B j) (strandSum c i k) := by
  apply Commute.tsum_right
  intro n
  apply Commute.smul_right
  apply eq_points
  intro x
  have he : (hop i (some k) (p^n-1) x).2 j = x.2 j := by simp [hop,raiseX,slide,h]
  simp only [xdeg,ContinuousLinearMap.mul_apply,along_basis,diagonal_basis,he,map_smul]

lemma strandSum_tilt (c : B → Option J → Bar p) (i : B) (j : J) (M : Finset B) :
    Tilt (height M) (height M) 0 (strandSum c i j) := by
  refine Tilt.tsum _ (strand_summable c i j) fun n => ?_
  refine tilt_monomial (hop i (some j) (p^n-1))
    (fun _ => jump p n * teichLift p (c i (some j)) ^ p^n) ?_ ?_
  · intro x
    rw [strand,ContinuousLinearMap.smul_apply,along_basis]
  intro x
  rw [norm_mul,norm_pow]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (norm_teichLift_le_one _))).trans ((jump_bound p n).trans ?_)
  rw [height,height,mass_hop]
  exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)

lemma strandSum_live (c : B → Option J → Bar p) (i : B) (j : J)
    {x : Space p (Index B J)} (hx : Live (valid (t+1) M) x) :
    Live (valid t M) (strandSum c i j x) := by
  refine maps_live ?_ x hx
  intro z hz y hy
  let L := (WeightedC0.coordCLM y).comp
    (ContinuousLinearMap.apply ℂ_[p] (Space p (Index B J)) (basis p z))
  change L (∑' r, strand c i j r) = 0
  rw [L.map_tsum (strand_summable c i j)]
  refine (tsum_congr (g:=fun _ : ℕ => (0:ℂ_[p])) ?_).trans tsum_zero
  intro r
  change strand c i j r (basis p z) y = 0
  have hh : valid t M (hop i (some j) (p^r-1) z) :=
    (valid_slide hz i (some j) _).raised (some j)
  rw [strand,ContinuousLinearMap.smul_apply,along_basis,WeightedC0.smul_apply,
    show basis p _ y = 0 from live_basis p hh y hy,mul_zero]


namespace Alternating
variable [DecidableEq B]
variable {c : B → Option (Option B) → Bar p}
variable (π : Perm (Option B))

def rows (c : B → Option (Option B) → Bar p) (π : Perm (Option B)) : List B → Op p (Index B (Option B))
  | [] => 1
  | l::u => strandSum c l (π (some l)) * rows c π u

lemma rows_deg (c : B → Option (Option B) → Bar p) (u : List B) :
    Commute (xdeg p B (π none)) (rows c π u) := by
  induction u with
  | nil => rw [rows]; exact Commute.one_right _
  | cons l u ih =>
    rw [rows]
    exact (strandSum_deg (π.injective.ne (by simp))).mul_right ih

lemma rows_tilt (c : B → Option (Option B) → Bar p) (u : List B) :
    Tilt (height ∅) (height ∅) 0 (rows c π u) := by
  induction u with
  | nil => rw [rows]; exact Tilt.one _ _
  | cons l u ih =>
    rw [rows]
    exact (strandSum_tilt _ _ _ _).mul ih

lemma rows_live (c : B → Option (Option B) → Bar p) (u : List B)
    {x : Space p (Index B (Option B))} (hx : Live (valid (t+u.length) ∅) x) :
    Live (valid t ∅) (rows c π u x) := by
  induction u generalizing t with
  | nil => rw [rows,one_apply_eq_self];exact hx
  | cons l u ih =>
    rw [rows,ContinuousLinearMap.mul_apply]
    apply strandSum_live
    apply ih
    rwa [List.length_cons,← Nat.add_assoc,Nat.add_right_comm] at hx

def flip (π : Perm (Option B)) (i : B) := π * swap none (some i)

lemma untouched (i l : B) (h : l ≠ i) : flip π i (some l) = π (some l) := by
  simp [flip,swap_apply_def,h]

lemma rows_skip (c : B → Option (Option B) → Bar p) (i : B) (u : List B) (hi : i ∉ u) :
    rows c (flip π i) u = rows c π u := by
  induction u with
  | nil => rfl
  | cons l u ih =>
    simp only [List.mem_cons,not_or] at hi
    rw [rows,rows,untouched π i l (Ne.symm hi.1),ih hi.2]

lemma rows_exchange (c : B → Option (Option B) → Bar p) (i : B) (u : List B)
    (hu : u.Nodup) (hi : i ∈ u) :
    strandSum c i (flip π i none) * rows c (flip π i) u =
    strandSum c i (π none) * rows c π u := by
  induction u with
  | nil => simp at hi
  | cons l u ih =>
    rw [List.nodup_cons] at hu
    rw [rows,rows]
    by_cases h : l = i
    · subst l
      rw [rows_skip π c i u hu.1]
      simp only [flip,Perm.mul_apply,swap_apply_left,swap_apply_right]
      rw [← mul_assoc,← mul_assoc,(strandSum_comm c i i _ _).eq]
    rw [untouched π i l h,← mul_assoc,← mul_assoc,(strandSum_comm c i l _ _).eq,
      (strandSum_comm c i l (π none) _).eq,mul_assoc,mul_assoc,
      ih hu.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm h))]

lemma flux_exchange (c : B → Option (Option B) → Bar p) (i : B) :
    flux c i (some (flip π i none)) * rows c (flip π i) univ.toList =
    flux c i (some (π none)) * rows c π univ.toList := by
  rw [← strandSum_flux,← strandSum_flux,mul_assoc,mul_assoc,
    rows_exchange π c i _ (nodup_toList _) (by simp)]

def parity (p : ℕ) [Fact p.Prime] (π : Perm (Option B)) : ℂ_[p] :=
  ((Perm.sign π : ℤ) : ℂ_[p])

lemma parity_norm (p : ℕ) [Fact p.Prime] : ‖parity p π‖ ≤ 1 :=
  IsUltrametricDist.norm_intCast_le_one _ _

lemma parity_flip (p : ℕ) [Fact p.Prime] (i : B) :
    parity p (flip π i) = -parity p π := by
  simp [parity,flip,Perm.sign_swap (show none ≠ some i by simp)]

lemma alternating_zero (c : B → Option (Option B) → Bar p) (i : B)
    (x : Space p (Index B (Option B))) :
    ∑ σ : Perm (Option B), parity p σ •
      flux c i (some (σ none)) (rows c σ univ.toList x) = 0 := by
  apply sum_ninvolution (fun σ => flip σ i)
  · intro σ
    have he := DFunLike.congr_fun (flux_exchange σ c i) x
    simp only [ContinuousLinearMap.mul_apply] at he
    rw [parity_flip,he,neg_smul,add_neg_cancel]
  · intro σ _ h
    have he := DFunLike.congr_fun h none
    simp [flip] at he
  · exact fun _ => mem_univ _
  intro σ
  simp [flip,mul_assoc]

lemma sum_dx (c : B → Option (Option B) → Bar p) {x : Space p (Index B (Option B))}
    (hx : ∀ j, xdeg p B j x = 0) :
    ∑ σ : Perm (Option B), parity p σ • Dx c (σ none) (rows c σ univ.toList x) = 0 := by
  have he (σ : Perm (Option B)) :
      Dx c (σ none) (rows c σ univ.toList x) =
      ∑ i, flux c i (some (σ none)) (rows c σ univ.toList x) := by
    have hg := DFunLike.congr_fun (rows_deg σ c univ.toList).eq x
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hx,map_zero] at hg
    rw [Dx,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply]
    exact (congrArg (· + _) hg).trans (zero_add _)
  simp only [he,Finset.smul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => alternating_zero c i x


open Fiber.Row
open Rank.Line (usable indexWeight)
open Float (Chart rawSpace quotient)
variable {F : Rank.Chart.Frame B (padicValSubring p)}
variable (S : Switch c) (C : Chart F c)

lemma base_live (B : Type) [Fintype B] : usable (Fintype.card B) ((0,0) : Rank.Line.Index B) := by
  simp [usable]

def start : rawSpace p B := Float.incl C (Fintype.card B) (basis p (0,0))

lemma valid_start : Live (valid (Fintype.card B) ∅) (start C) := Float.included C _ _

lemma norm_start : ‖start C‖ ≤ 1 := by
  refine ((Float.incl C _).le_opNorm _).trans (mul_le_one₀ (Switch.incl_tilt C _).norm
    (norm_nonneg _) ?_)
  exact (Rank.Tate.basis_norm _).le

lemma start_deg (j : Option B) : xdeg p B j (start C) = 0 := by
  have h : Live (fun x : Key B => x.2 j = 0) (start C) := by
    intro x hx
    have hl := Float.lift_unit C _ _ (base_live B)
    have he : ¬ (valid (Fintype.card B) ∅ x ∧ height ∅ x ≤ indexWeight ((0,0) : Rank.Line.Index B)) := by
      rintro ⟨ha,hb⟩
      have hf := ha.2
      have hm : x.2 j ≤ degX x := single_le_sum (f:=x.2) (fun _ _ => Nat.zero_le _) (mem_univ _)
      simp only [height,card_empty,indexWeight,map_zero] at hb
      exact hx (by omega)
    change Float.incl C _ (Rank.Tate.basis p (0,0)) x = 0
    rw [Float.incl,ContinuousLinearMap.comp_apply,(live_basis p (base_live B)).fixed,
      Rank.Tate.extend_basis,Rank.Tate.include_apply]
    exact congrArg (fun a : padicValSubring p => (a : ℂ_[p])) (piece_zero hl _ he)
  refine on_live (F:=xdeg p B j) (G:=0) ?_ _ h
  intro x hx
  rw [show Rank.Tate.basis p x = basis p x from rfl,xdeg,diagonal_basis,
    show x.2 j = 0 from hx,Nat.cast_zero,zero_smul,ContinuousLinearMap.zero_apply]

def face (π : Perm (Option B)) : quotient p B :=
  S.project C 0 (rows c π univ.toList (start C))

lemma face_live : Live (usable 0) (face S C π) := S.projected C _ _

lemma face_paid (y : Rank.Line.Index B) : ‖face S C π y‖ ≤ rate p ^ indexWeight y := by
  have he := (S.project_tilt C 0).after ((rows_tilt π c univ.toList).after
    (Switch.incl_tilt C (Fintype.card B)))
  have hh := he (0,0) y
  simp only [indexWeight,map_zero,zero_add,Nat.sub_zero] at hh
  exact hh

lemma row_valid :
    Live (valid 0 ∅) (rows c π univ.toList (start C)) := by
  apply rows_live
  simpa using valid_start C

lemma face_dx :
    ∑ π : Perm (Option B), parity p π • S.column C 0 (π none) (face S C π) = 0 := by
  have he := congrArg (S.project C 0) (sum_dx c (start_deg C))
  rw [map_sum,map_zero] at he
  refine Eq.trans (sum_congr rfl fun σ _ => ?_) he
  rw [map_smul,face,S.column_apply C (row_valid σ C)]

def signed (j : Option B) : quotient p B :=
  ∑ σ : Perm B, let π := Perm.decomposeOption.symm (j,σ)
                parity p π • face S C π

lemma signed_dx : ∑ j, S.column C 0 j (signed S C j) = 0 := by
  have he := face_dx S C
  rw [← Equiv.sum_comp Perm.decomposeOption.symm,Fintype.sum_prod_type] at he
  refine Eq.trans (sum_congr rfl fun j _ => ?_) he
  rw [signed,map_sum]
  refine sum_congr rfl fun σ _ => ?_
  have h : Perm.decomposeOption.symm (j,σ) none = j := by simp
  simp only [h,map_smul]

lemma signed_live (j : Option B) : Live (usable 0) (signed S C j) := by
  intro y hy
  rw [signed,WeightedC0.sum_apply]
  apply sum_eq_zero
  intro σ _
  simp only [WeightedC0.smul_apply,face_live _ _ _ y hy,mul_zero]

lemma signed_paid (j : Option B) (y : Rank.Line.Index B) :
    ‖signed S C j y‖ ≤ rate p ^ indexWeight y := by
  rw [signed,WeightedC0.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (rate_pos p).le _)
    fun σ _ => ?_
  rw [WeightedC0.smul_apply,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (parity_norm _ p)).trans (face_paid _ _ _ _)


def heads (c : Coeff B (Bar p)) (π : Perm (Option B)) : List B → Op p (Key B)
  | [] => 1
  | i::u => strand c i (π (some i)) 0 * heads c π u

lemma strand_zero_norm (c : Coeff B (Bar p)) (i : B) (j : Option B) : ‖strand c i j 0‖ ≤ 1 := by
  rw [strand_zero,norm_smul]
  exact mul_le_one₀ (norm_teichLift_le_one _) (norm_nonneg _) (along_le _ _)

lemma rows_near (c : Coeff B (Bar p)) (u : List B) : Near (rows c π u) (heads c π u) := by
  induction u with
  | nil => exact Near.refl _
  | cons i u ih =>
    rw [rows,heads]
    exact (strandSum_near c i _).comp ih (strand_zero_norm _ _ _) (rows_tilt _ _ _).norm

lemma face_near :
    ‖face S C π - Float.proj C 0 (heads c π univ.toList (start C))‖ ≤ rate p :=
  by
    have hn := (S.project_near C 0).comp (rows_near π c univ.toList) (Switch.proj_tilt C 0).norm
      (rows_tilt π c univ.toList).norm
    exact hn.apply (norm_start C)

lemma heads_live (c : Coeff B (Bar p)) (u : List B)
    {x : rawSpace p B} (hx : Live (valid (t+u.length) ∅) x) :
    Live (valid t ∅) (heads c π u x) := by
  induction u generalizing t with
  | nil => rw [heads,one_apply_eq_self];exact hx
  | cons l u ih =>
    rw [heads,ContinuousLinearMap.mul_apply,strand_zero,ContinuousLinearMap.smul_apply]
    intro y hy
    rw [WeightedC0.smul_apply]
    refine mul_eq_zero_of_right _ (Float.times_live (t:=t) _ _ (ih ?_) y hy)
    rwa [List.length_cons,← Nat.add_assoc,Nat.add_right_comm] at hx

section
open Polynomial
open Rank.Line (pack pack_term atom operator_atom timesX down)
variable {R : Type} [CommRing R]

def poly (a : B → R) : Option B → R[X]
  | none => Polynomial.X
  | some i => Polynomial.X - Polynomial.C (a i)

def scale (G : Rank.Chart.Frame B R) : Option B → R
  | none => 1
  | some i => G.s i

lemma line_pack (G : Rank.Chart.Frame B R) (j : Option B) (P : R[X]) :
    lineMult G (some j) (pack 0 P) = scale G j • pack 0 (poly G.a j * P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    rw [map_add,map_add,ih,jh,mul_add,map_add,smul_add]
  | monomial k r =>
    cases j with
    | none =>
      rw [pack_term,map_smul,lineMult,timesX,operator_atom,scale,poly,X_mul_monomial,pack_term,one_smul]
    | some j =>
      rw [pack_term,map_smul,lineMult,LinearMap.smul_apply,LinearMap.sub_apply,
        LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,down,timesX,operator_atom,
        operator_atom,scale,poly,sub_mul,X_mul_monomial,← Polynomial.smul_eq_C_mul,map_sub,map_smul,
        pack_term,pack_term,Finsupp.zero_apply,Nat.cast_zero,mul_zero,neg_zero,zero_smul,zero_add]
      module

lemma pack_one (B : Type) (R : Type) [CommRing R] :
    pack (0:B →₀ ℕ) (1:R[X]) = Rank.Line.atom R 0 0 := by
  simpa only [monomial_zero_left,C_1,one_smul] using pack_term (0:B →₀ ℕ) 0 (1:R)

def units (F : Rank.Chart.Frame B (padicValSubring p)) (c : Coeff B (Bar p))
    (i : B) (j : Option B) : padicValSubring p := Float.liftCoeff c i (some j) * scale F j

lemma head_formula (u : List B) (hu : u.Nodup) (ht : t + u.length = Fintype.card B) :
    Float.proj C t (heads c π u (start C)) =
    Rank.Tate.includeFinite ((∏ i ∈ u.toFinset, units F c i (π (some i))) •
      pack 0 (∏ i ∈ u.toFinset, poly F.a (π (some i)))) := by
  induction u generalizing t with
  | nil =>
    simp only [List.length_nil,add_zero] at ht
    subst t
    rw [heads,one_apply_eq_self,start, show basis p ((0,0) : Rank.Line.Index B) = Rank.Tate.basis p (0,0) from rfl,Float.project_included C _ (live_basis _ (base_live B)),
      List.toFinset_nil,prod_empty,prod_empty,one_smul,pack_one]
    exact (Rank.Tate.include_single _).symm
  | cons i u ih =>
    rw [List.nodup_cons] at hu
    have ht' : t+1+u.length = Fintype.card B := by simp only [List.length_cons] at ht;omega
    have hv : Live (valid (t+1) ∅) (heads c π u (start C)) :=
      heads_live π c u (by rw [ht'];exact valid_start C)
    have hi : i ∉ u.toFinset := by simpa using hu.1
    rw [heads,ContinuousLinearMap.mul_apply,strand_zero,ContinuousLinearMap.smul_apply,map_smul,
      Float.project_times C hv,ih hu.2 ht',Rank.Tate.extend_apply,map_smul,line_pack,
      List.toFinset_cons,prod_insert hi,prod_insert hi,Rank.Tate.include_smul,
      Rank.Tate.include_smul,Rank.Tate.include_smul]
    simp only [units,Subring.coe_mul,Float.liftCoeff,smul_smul]
    congr 1
    ring
end


def full (F : Rank.Chart.Frame B (padicValSubring p)) : Matrix B B (padicValSubring p) :=
  Matrix.of fun i k => F.P k i

def dual (F : Rank.Chart.Frame B (padicValSubring p)) : Matrix B B (padicValSubring p) :=
  Matrix.of fun i k => F.Q k i

lemma dual_full (F : Rank.Chart.Frame B (padicValSubring p)) :
    (dual F).det * (full F).det = 1 := by
  have he : dual F * full F = 1 := by
    ext i k
    simp only [Matrix.mul_apply,dual,full,Matrix.of_apply,Matrix.one_apply]
    simp_rw [mul_comm (F.Q _ i)]
    rw [F.pq]
    by_cases h : i = k <;> simp [h,Ne.symm,eq_comm]
  rw [← Matrix.det_mul,he,Matrix.det_one]

def coeffMatrix (F : Rank.Chart.Frame B (padicValSubring p)) (c : Coeff B (Bar p)) (j : Option B) :
    Matrix B B (padicValSubring p) :=
  Matrix.of fun i k => units F c k (swap none j (some i))

lemma units_pivot (h : matchesFrame F (Float.liftCoeff c)) (k i : B) :
    units F c k (some i) = F.P k i := by
  rw [units,scale,← h.1 k i,mul_assoc,Units.inv_mul,mul_one]

lemma units_last (h : matchesFrame F (Float.liftCoeff c)) (k : B) :
    units F c k none = -(∑ i, F.P k i) := by
  rw [units,scale,← h.2.1 k,mul_one]

lemma matrix_none (h : matchesFrame F (Float.liftCoeff c)) : coeffMatrix F c none = full F := by
  ext i k
  simp only [coeffMatrix,Matrix.of_apply,swap_self,Equiv.refl_apply,units_pivot h,full]

lemma matrix_pivot (h : matchesFrame F (Float.liftCoeff c)) (j : B) :
    coeffMatrix F c (some j) =
    (full F).updateRow j (∑ k, (-1:padicValSubring p) • full F k) := by
  ext i k
  by_cases hi : i = j
  · subst i
    rw [Matrix.updateRow_self,coeffMatrix,Matrix.of_apply,swap_apply_right,units_last h]
    simp [Finset.sum_apply,full]
  rw [Matrix.updateRow_ne hi,coeffMatrix,Matrix.of_apply,
    swap_apply_of_ne_of_ne (by simp) (by simpa using hi),units_pivot h]
  rfl

lemma matrix_pivot_det (h : matchesFrame F (Float.liftCoeff c)) (j : B) :
    (coeffMatrix F c (some j)).det = -(full F).det := by
  rw [matrix_pivot h,Matrix.det_updateRow_sum _ _ (fun _ => (-1:padicValSubring p)),
    neg_one_smul]

lemma reindex (j : Option B) (σ : Perm B) (i : B) :
    Perm.decomposeOption.symm (j,σ) (some i) = swap none j (some (σ i)) := rfl

lemma poly_prod (j : Option B) (σ : Perm B) (F : Rank.Chart.Frame B (padicValSubring p)) :
    ∏ i, poly F.a (Perm.decomposeOption.symm (j,σ) (some i)) = Rank.Line.coordinate F.a j := by
  simp only [reindex]
  rw [Equiv.prod_comp σ (fun i => poly F.a (swap none j (some i)))]
  cases j with
  | none => simp [Rank.Line.coordinate,Rank.Line.root,poly]
  | some j =>
    rw [← mul_prod_erase _ _ (mem_univ j),swap_apply_right,Rank.Line.coordinate,Rank.Line.minor,poly]
    apply congrArg (_ * ·)
    refine prod_congr (by ext; simp) ?_
    intro i hi
    have hn : i ≠ j := by simpa using hi
    rw [swap_apply_of_ne_of_ne (by simp) (by simpa using hn),poly]

lemma parity_decomp (p : ℕ) [Fact p.Prime] (j : Option B) (σ : Perm B) :
    parity p (Perm.decomposeOption.symm (j,σ)) =
    parity p (swap none j) * ((Perm.sign σ : ℤ) : ℂ_[p]) := by
  change parity p (swap none j * σ.optionCongr) = _
  simp [parity,optionCongr_sign]
  split <;> simp

lemma det_coefficient (h : matchesFrame F (Float.liftCoeff c)) (j : Option B) :
    (∑ σ : Perm B, parity p (Perm.decomposeOption.symm (j,σ)) *
      ((∏ i, units F c i (Perm.decomposeOption.symm (j,σ) (some i)) : padicValSubring p) : ℂ_[p])) =
      ((full F).det : ℂ_[p]) := by
  have he : parity p (swap none j) * ((coeffMatrix F c j).det : ℂ_[p]) =
      ((full F).det : ℂ_[p]) := by
    cases j with
    | none => simp [parity,matrix_none h]
    | some j => simp [parity,Perm.sign_swap (show none ≠ some j by simp),matrix_pivot_det h]
  refine Eq.trans ?_ he
  change _ = _ * (padicValSubring p).subtype (coeffMatrix F c j).det
  rw [Matrix.det_apply',map_sum,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [parity_decomp,mul_assoc,map_mul,map_intCast,reindex,coeffMatrix,Matrix.of_apply]
  rfl


open Rank.Lift (zeroLayer)
open Rank.Line (Nodes pack coordinate)

lemma zero_aug (hn : Nodes F.a) (hb : 1 ≤ Fintype.card B) (j : Option B) :
    aug (zeroLayer F.a hn hb) (varPt p j 0) = Rank.Tate.includeFinite (pack 0 (coordinate F.a j)) := by
  change Rank.Tate.extend (Rank.Line.colAug F.a 1) (Rank.Tate.basis p (j,0)) = _
  rw [Rank.Tate.extend_basis]
  change Rank.Tate.includeFinite (Rank.Line.colAug F.a 1 (Rank.Tate.unitVec _ (j,0))) = _
  rw [Rank.Line.colAug,LinearMap.comp_apply,Rank.Line.change_unit,Rank.Line.evaluate_pack,
    Rank.Line.power_zero,Module.End.one_apply]

def lead (π : Perm (Option B)) := Float.proj C 0 (heads c π univ.toList (start C))

lemma lead_val (j : Option B) (σ : Perm B) :
    lead C (Perm.decomposeOption.symm (j,σ)) =
    ((∏ i, units F c i (Perm.decomposeOption.symm (j,σ) (some i)) : padicValSubring p) : ℂ_[p]) •
    Rank.Tate.includeFinite (pack 0 (coordinate F.a j)) := by
  rw [lead,head_formula _ C _ (nodup_toList _) (by simp),toList_toFinset,poly_prod,
    Rank.Tate.include_smul]

lemma lead_sum (h : matchesFrame F (Float.liftCoeff c)) (j : Option B) :
    (∑ σ : Perm B, parity p (Perm.decomposeOption.symm (j,σ)) •
      lead C (Perm.decomposeOption.symm (j,σ))) =
    ((full F).det : ℂ_[p]) • Rank.Tate.includeFinite (pack 0 (coordinate F.a j)) := by
  simp only [lead_val,smul_smul,← Finset.sum_smul,det_coefficient h j]

lemma signed_near (h : matchesFrame F (Float.liftCoeff c)) (j : Option B) :
    ‖signed S C j - ((full F).det : ℂ_[p]) •
      Rank.Tate.includeFinite (pack 0 (coordinate F.a j))‖ ≤ rate p := by
  rw [← lead_sum C h j,signed,← sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (rate_pos p).le fun σ _ => ?_
  rw [← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (parity_norm _ p)).trans (face_near _ S C)

def normalize (F : Rank.Chart.Frame B (padicValSubring p)) : ℂ_[p] := (dual F).det

lemma normalize_le (F : Rank.Chart.Frame B (padicValSubring p)) : ‖normalize F‖ ≤ 1 :=
  (dual F).det.property

lemma normalized (h : matchesFrame F (Float.liftCoeff c)) (j : Option B) :
    ‖normalize F • signed S C j -
      Rank.Tate.includeFinite (pack 0 (coordinate F.a j))‖ ≤ rate p := by
  have he : normalize F * ((full F).det : ℂ_[p]) = 1 := by
    rw [normalize,← Subring.coe_mul,dual_full];rfl
  have hn := mul_le_of_le_one_left (norm_nonneg _) (normalize_le F)
    |>.trans (signed_near S C h j)
  rwa [← norm_smul,smul_sub,smul_smul,he,one_smul] at hn

def zeroSeeds (hn : Nodes F.a) (hb : 1 ≤ Fintype.card B) (h : matchesFrame F (Float.liftCoeff c)) :
    Seeds (zeroLayer F.a hn hb) where
  value j := normalize F • signed S C j
  live j y hy := by
    rw [WeightedC0.smul_apply,signed_live S C j y hy,mul_zero]
  paid j y := by
    rw [WeightedC0.smul_apply,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (normalize_le F)).trans (signed_paid S C j y)
  near j := by rw [zero_aug];exact normalized S C h j

theorem solve_zero (hn : Nodes F.a) (hb : 1 ≤ Fintype.card B)
    (h : matchesFrame F (Float.liftCoeff c)) : Nonempty (S.Coord C 0) := by
  apply S.coord_zero C hn hb (zeroSeeds S C hn hb h)
  change ∑ j, S.column C 0 j (normalize F • signed S C j) = 0
  simp only [map_smul,← Finset.smul_sum,signed_dx,smul_zero]

theorem solve (hn : Nodes F.a) (hb : 1 ≤ Fintype.card B)
    (h : matchesFrame F (Float.liftCoeff c)) (ht : t ≤ Fintype.card B + 1) :
    Nonempty (S.Coord C t) := by
  cases t with
  | zero => exact solve_zero S C hn hb h
  | succ t =>
    obtain ⟨V,_,hv⟩ := exists_subset_card_eq (s:=(univ : Finset B))
      (show t ≤ (univ : Finset B).card by rw [card_univ];omega)
    exact S.coord_free C hn V (t+1) hb ht (by omega) hv

end Alternating
end GpFruit.Raw.Canonical


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPTransitions
section
-- Row transport adapted from DswStepPerturbedSawinSum by @xiao-qiu-qiu 10423e4295.

section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit
open Fiber.Row Rank.Line Rank.Tate
namespace Stage
open Silent
open Raw.Canonical (Switch Tilt Near)

variable {p n m t : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S D H : Stage p B} {π τ : Perm (Option B)}

def vertical (S : Stage p B) : Switch S.coeff := Raw.Canonical.buildSwitch S.fits

def baseCol (S : Stage p B) (j : Option B) := Rank.Tate.extend (column S.frame.a 1 j)

structure Change (S : Stage p B) (t : ℕ) where
  f : Raw.Op p (Index B)
  u : Raw.Op p (Index B)
  fu : f*u = 1
  uf : u*f = 1
  tf : Tilt indexWeight indexWeight 0 f
  tu : Tilt indexWeight indexWeight 0 u
  small : Near f 1
  small_u : Near u 1
  legal : ∀ x, Cut.Live (usable t) (f x) ↔ Cut.Live (usable t) x
  col : 1 ≤ Fintype.card B → t ≤ Fintype.card B+1 → ∀ j x, Cut.Live (usable t) x →
    f (S.baseCol j x) = S.vertical.column S.chart t j (f x)

theorem change_exists (S : Stage p B) (t : ℕ) : Nonempty (Change S t) := by
  by_cases h : 1 ≤ Fintype.card B ∧ t ≤ Fintype.card B+1
  · obtain ⟨T⟩ := Raw.Canonical.Alternating.solve S.vertical S.chart S.nodes h.1 S.fits h.2
    exact ⟨⟨T.f,T.u,T.fu,T.uf,T.tf,T.tu,T.near,T.near_u,T.legal,fun _ _ => T.col⟩⟩
  exact ⟨⟨1,1,one_mul _,one_mul _,Tilt.one _ _,Tilt.one _ _,Near.refl _,Near.refl _,
    fun _ => Iff.rfl,fun hb ht => (h ⟨hb,ht⟩).elim⟩⟩

def change (S : Stage p B) (t : ℕ) : Change S t :=
  let T := (change_exists { S with β := 0 } t).some
  ⟨T.f,T.u,T.fu,T.uf,T.tf,T.tu,T.small,T.small_u,T.legal,T.col⟩

lemma Change.fu_apply (T : Change S t) (x : Float.quotient p B) : T.f (T.u x) = x := by
  rw [← ContinuousLinearMap.mul_apply,T.fu,one_apply_eq_self]

lemma Change.uf_apply (T : Change S t) (x : Float.quotient p B) : T.u (T.f x) = x := by
  rw [← ContinuousLinearMap.mul_apply,T.uf,one_apply_eq_self]

lemma Change.live (T : Change S t) {x : Float.quotient p B} (hx : Cut.Live (usable t) x) :
    Cut.Live (usable t) (T.f x) := (T.legal _).mpr hx

lemma Change.live_u (T : Change S t) {x : Float.quotient p B} (hx : Cut.Live (usable t) x) :
    Cut.Live (usable t) (T.u x) := (T.legal _).mp (by rwa [fu_apply])

lemma Change.reverse (T : Change S t) (hb : 1 ≤ Fintype.card B) (ht : t ≤ Fintype.card B+1)
    (j : Option B) {x : Float.quotient p B} (hx : Cut.Live (usable t) x) :
    T.u (S.vertical.column S.chart t j x) = S.baseCol j (T.u x) := by
  have he := T.col hb ht j (T.u x) (T.live_u hx)
  rw [fu_apply] at he
  rw [← he,uf_apply]

def through (S D : Stage p B) (t : ℕ) (A : Raw.Op p (Index B)) : Raw.Op p (Index B) :=
  (D.change t).u * A * (S.change t).f

lemma through_apply (S D : Stage p B) (t : ℕ) (A : Raw.Op p (Index B)) (x : Float.quotient p B) :
    S.through D t A x = (D.change t).u (A ((S.change t).f x)) := rfl

lemma through_comp (S D H : Stage p B) (t : ℕ) (A V : Raw.Op p (Index B)) :
    S.through H t (V.comp A) = (D.through H t V).comp (S.through D t A) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply,through_apply,Change.fu_apply]

lemma through_trace (S : Stage p B) (t : ℕ) (A : Raw.Op p (Index B)) (ha : IsNuclear A)
    (hn : 1 ≤ n) : nuclearTrace (A^n) = nuclearTrace (S.through S t A ^ n) := by
  have he (k : ℕ) : S.through S t A ^ k = S.through S t (A^k) := by
    induction k with
    | zero => rw [pow_zero,pow_zero,through,mul_one,Change.uf]
    | succ k ih => rw [pow_succ,pow_succ,ih]; exact (through_comp S S S t A (A^k)).symm
  rw [he,through]
  have hh : IsNuclear ((S.change t).u * (A ^ n)) := (ha.pow hn).comp_left _
  have h' := (nuclearTrace_comp_comm hh (S.change t).f).symm
  change nuclearTrace ((S.change t).f * ((S.change t).u * A ^ n)) = _ at h'
  rw [← mul_assoc,Change.fu,one_mul] at h'
  exact h'

def raw (hp : 2 ≤ p) (S : Stage p B) (n : ℕ) (π : Perm (Option B)) (t : ℕ)
    (z : Option B → Fin (p^n)) :=
  Raw.Canonical.cycle π S.coeff t (Word.digit p z) n

variable (hp : 2 ≤ p) (S D : Stage p B)

def act (n : ℕ) (π : Perm (Option B)) (t : ℕ) (z : Option B → Fin (p^n)) :=
  S.through D t (S.vertical.reduce D.vertical S.chart D.chart t (S.raw hp n π t z))

variable {S D} {I : Finset (Option B)} {z : Option B → Fin (p^n)}

lemma act_live (n : ℕ) (π : Perm (Option B)) (t : ℕ) (z : Option B → Fin (p^n))
    (x : Float.quotient p B) : Cut.Live (usable t) (act hp S D n π t z x) :=
  (D.change t).live_u (D.vertical.projected D.chart t _)

lemma reduced_nuclear (h : Move S D n π) (hn : 0 < n) (t : ℕ) (z : Option B → Fin (p^n)) :
    IsNuclear (S.vertical.reduce D.vertical S.chart D.chart t (S.raw hp n π t z)) :=
  (((Raw.Canonical.cycle_active' h.1 (Word.digit p z) t hn).nuclear ∅).comp_right _).comp_left _

lemma act_nuclear (h : Move S D n π) (hn : 0 < n) (t : ℕ) (z : Option B → Fin (p^n)) :
    IsNuclear (act hp S D n π t z) :=
  ((reduced_nuclear hp h hn t z).comp_left _).comp_right _

theorem act_cost (h : Move S D n π) (hn : 0 < n) (t : ℕ) (z : Option B → Fin (p^n)) :
    Travel (Raw.Canonical.rate p) indexWeight (act hp S D n π t z) := by
  refine ((D.change t).tu.travel (S.vertical.reduce_travel D.vertical S.chart D.chart
    (Raw.Canonical.cycle_active' h.1 _ _ hn) ?_)).pre (Raw.Canonical.rate_pos p).le _
    (S.change t).tf.norm

  cases n with
  | zero => omega
  | succ n =>
    intro x y
    let f := Word.digit p z
    change ‖Raw.Canonical.cycle π S.coeff t f (n+1) ∅ (Raw.basis p x) y‖ ≤ _
    rw [Raw.Canonical.cycle,ContinuousLinearMap.comp_apply,Raw.close_val,Raw.Canonical.walk_succ,
      ContinuousLinearMap.comp_apply]
    have hn' : ‖Raw.Canonical.walk S.coeff t f n ∅‖ ≤ 1 :=
      Word.norm_compose_le _ (fun i => Raw.Canonical.norm_operator (Raw.evolve S.coeff i) t ∅ (f i)) _
    have hx : ‖Raw.Canonical.walk S.coeff t f n ∅ (Raw.basis p x)‖ ≤ 1 := by
      apply le_trans ((Raw.Canonical.walk S.coeff t f n ∅).le_opNorm _)
      rw [show ‖Raw.basis p x‖ = 1 from basis_norm (p:=p) x,mul_one]
      exact hn'
    refine (Raw.Canonical.op_bounds _ _ _ _ _ _).trans
      ((mul_le_of_le_one_right (Raw.Canonical.bound_nonneg _ _ _ _) hx).trans ?_)
    rw [Raw.Canonical.bound]
    split
    · exact le_rfl
    exact pow_nonneg (Raw.Canonical.rate_pos p).le _

lemma raw_branch (h : Move S D n π) (hz : Word.Layer (p^n) I (Grid.digits z)) :
    Raw.Canonical.Branch S.coeff D.coeff I.card π (p^n) (Grid.digits z) (raw hp S n π I.card z) :=
  Raw.Canonical.cycle_digits h.1 hz

theorem act_var (hb : 1 ≤ Fintype.card B) (h : Move S D n π) (hz : Word.Layer (p^n) I (Grid.digits z))
    (j : Option B) (x : Float.quotient p B) (hx : Cut.Live (usable I.card) x) :
    act hp S D n π I.card z (Rank.Tate.extend (column S.frame.a 1 j) x) =
      ((p^n:ℕ):ℂ_[p]) • Rank.Tate.extend (column D.frame.a 1 (π j)) (act hp S D n π I.card z x) +
        (Grid.digits z j:ℂ_[p]) • act hp S D n π I.card z x :=
  by
    have ht : I.card ≤ Fintype.card B+1 := by simpa using card_le_univ I
    have hh := raw_branch hp h hz
    have hv := (D.change I.card).reverse hb ht (π j)
      (D.vertical.projected D.chart I.card (S.raw hp n π I.card z ∅
        (S.vertical.lift S.chart I.card ((S.change I.card).f x))))
    change S.through D I.card _ (S.baseCol j x) =
      _ • D.baseCol (π j) (S.through D I.card _ x) + _ • S.through D I.card _ x
    rw [through_apply,through_apply,(S.change I.card).col hb ht _ x hx,
      S.vertical.reduce_column D.vertical S.chart D.chart hh,map_add,map_smul,map_smul,
      Raw.Canonical.Switch.reduce_val,hv]

theorem act_add (h : Move S D n π) (h' : Move D H m τ)
    (hz : Word.Layer (p^n) I (Grid.digits z)) {d : Option B → Fin (p^m)}
    (hd : Word.Layer (p^m) (Digits.send π I) (Grid.digits d)) :
    act hp S H (n+m) (τ*π) I.card (Digits.append p π z d) =
      (act hp D H m τ I.card d).comp (act hp S D n π I.card z) := by
  have hd' := raw_branch hp h' hd
  rw [Digits.send_card] at hd'
  rw [act,raw,Raw.Canonical.cycle_add h.1]
  refine (congrArg (S.through H I.card) (S.vertical.reduce_comp D.vertical S.chart D.chart H.vertical H.chart (raw_branch hp h hz) hd')).trans ?_
  exact through_comp S D H _ _ _

def turn (S D : Stage p B) (π : Perm (Option B)) (t : ℕ) (a : Option B → ℕ) :=
  S.through D t (S.vertical.turn D.vertical S.chart D.chart π t a)

lemma one_as_turn (t : ℕ) (z : Option B → Fin (p^1)) :
    act hp S D 1 π t z = S.turn D π t (Grid.digits z) := by
  have he : Word.digit p z 0 = Grid.digits z := by
    funext j
    have hi : (z j).val < p := (z j).isLt.trans_eq (pow_one _)
    rw [Word.digit,pow_zero,Nat.div_one,Nat.mod_eq_of_lt hi]
    rfl
  have hc : Raw.evolve S.coeff 0 = S.coeff := by funext i j; simp [Raw.evolve]
  unfold act raw Raw.Canonical.cycle Raw.Canonical.walk
  simp only [Word.compose,he,hc]
  rfl

variable {A : Type} [Fintype A] [DecidableEq A] (σ : Perm A)

def loop (S D : Stage p B) (n : ℕ) (π : Perm (Option B)) (t : ℕ) (z : Option B → Fin (p^n)) :=
  ∏ c : Cycles σ, nuclearTrace (act hp S D n π t z ^ Fintype.card (Rows σ c))

lemma loop_rows [NeZero n] (h : Move S S n π) (hz : Word.Layer (p^n) I (Grid.digits z)) :
    (∑ M : Cycles σ → Finset B, (∏ c, (-1:ℂ_[p]) ^ (M c).card) *
      ∑' x : A → Raw.Index B (Option B), ∏ i,
        matrixEntry (Word.rowOp π S.coeff I (M (cycleId σ i)) z hp) (x (σ i)) (x i)) =
      loop hp σ S S n π I.card z := by
  have hu := raw_branch hp h hz
  have ha := Raw.Canonical.cycle_active' h.1 (Word.digit p z) I.card (NeZero.pos n)
  refine (Loops.signed_traces σ (raw hp S n π I.card z) ha.nuclear hu.norm).trans ?_
  apply prod_congr rfl
  intro v _
  have hk := Fintype.card_pos_iff.mpr (cycle_nonempty σ v)
  exact (S.vertical.trace S.chart hu ha hk).trans
    (through_trace S _ _ (reduced_nuclear hp h (NeZero.pos n) _ _) hk)

theorem independent [NeZero n] [Nonempty A] (h : Move S S n π) :
    Grid.independent σ π n (fun _ => S.coeff) S.β =
      ∑ z : Option B → Fin (p^n), ∑ I : Fiber.ColumnLayer π (p^n) (Grid.digits z),
        Fiber.columnWeight π S.scalar I * loop hp σ S S n π I.val.card z := by
  rw [Word.independent_cycles σ π S.coeff S.β n hp]
  refine sum_congr rfl fun z _ => sum_congr rfl fun I _ => ?_
  exact congrArg (fun x => Fiber.columnWeight π S.scalar I * x) (loop_rows hp σ h I.property.2)


def adjustedLine (S : Stage p B) (t : ℕ) (j : Option (Option B)) :=
  (S.change t).u * S.vertical.line S.chart t j * (S.change (t+1)).f

lemma adjusted_apply (S : Stage p B) (t : ℕ) (j : Option (Option B)) (x : Float.quotient p B) :
    S.adjustedLine t j x =
    (S.change t).u (S.vertical.line S.chart t j ((S.change (t+1)).f x)) := rfl

lemma adjusted_tilt (S : Stage p B) (t : ℕ) (j : Option (Option B)) :
    Tilt indexWeight indexWeight 0 (S.adjustedLine t j) :=
  ((S.change t).tu.mul (S.vertical.line_tilt S.chart t j)).mul (S.change (t+1)).tf

lemma adjusted_live (S : Stage p B) (t : ℕ) (j : Option (Option B)) (x : Float.quotient p B) :
    Cut.Live (usable t) (S.adjustedLine t j x) :=
  (S.change t).live_u (S.vertical.line_live S.chart t j _)

lemma adjusted_comm (S : Stage p B) (t : ℕ) (j k : Option (Option B)) (x : Float.quotient p B) :
    S.adjustedLine t j (S.adjustedLine (t+1) k x) =
    S.adjustedLine t k (S.adjustedLine (t+1) j x) := by
  simp only [adjusted_apply,Change.fu_apply]
  rw [S.vertical.line_comm S.chart t j k]

lemma adjusted_var (S : Stage p B) (hb : 1 ≤ Fintype.card B) (ht : t+1 ≤ Fintype.card B+1)
    (j : Option (Option B)) (k : Option B) (x : Float.quotient p B)
    (hx : Cut.Live (usable (t+1)) x) :
    S.adjustedLine t j (S.baseCol k x) =
    S.baseCol k (S.adjustedLine t j x) + Raw.shiftBy p j k • S.adjustedLine t j x := by
  rw [adjusted_apply,adjusted_apply,(S.change (t+1)).col hb ht k x hx,
    S.vertical.line_var S.chart,map_add,map_smul,(S.change t).reverse hb (by omega) k
      (S.vertical.line_live S.chart _ _ _)]

lemma adjusted_near (S : Stage p B) (j : Option (Option B)) {x : Float.quotient p B}
    (hx : Cut.Live (usable (t+1)) x) (hn : ‖x‖ ≤ 1) :
    ‖S.adjustedLine t j x - S.line j x‖ ≤ Raw.Canonical.rate p := by
  let L := S.vertical.line S.chart t j
  have hl := (S.vertical.line_tilt S.chart t j).norm
  have he : Near (S.adjustedLine t j) L := by
    have hn' := (Near.refl L).comp (S.change (t+1)).small hl (S.change (t+1)).tf.norm
    have hc := (S.change t).small_u.comp hn' ContinuousLinearMap.norm_id_le
      ((S.vertical.line_tilt S.chart t j).after (S.change (t+1)).tf).norm
    have e : (1:Raw.Op p (Index B)).comp (L.comp (1:Raw.Op p (Index B))) = L := by ext1; rfl
    rw [e] at hc
    exact hc
  rw [← sub_add_sub_cancel _ (L x)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (he.apply hn)
    (S.vertical.line_apply_near S.chart j hx hn))

variable {a : Option B → ℕ}

theorem turn_no_carry (h : Move S D 1 π) (ha : ∀ j, a j < p)
    (ht : Raw.permits p t a) (j : Option B) (hj : a j + 1 < p) (x : Float.quotient p B) :
    S.turn D π t (Raw.up a j) (S.adjustedLine t (some j) x) =
      S.turn D π t a (S.adjustedLine t none x) := by
  simp only [turn,through_apply,adjusted_apply,Change.fu_apply]
  rw [S.vertical.turn_no_carry D.vertical S.chart D.chart h.tick ha ht j hj]

theorem turn_carry_zero (h : Move S D 1 π) (ha : ∀ j, a j < p)
    (ht : Raw.permits p (t+1) a) (x : Float.quotient p B) :
    S.turn D π t a (S.adjustedLine t none x) =
      D.adjustedLine t none (S.turn D π (t+1) a x) := by
  simp only [turn,through_apply,adjusted_apply,Change.fu_apply]
  rw [S.vertical.turn_carry_zero D.vertical S.chart D.chart h.tick ha ht]

theorem turn_carry (h : Move S D 1 π) (ha : ∀ j, a j < p)
    (ht : Raw.permits p (t+1) a) (j : Option B) (hj : a j = p-1) (x : Float.quotient p B) :
    S.turn D π t (Raw.reset a j) (S.adjustedLine t (some j) x) =
      D.adjustedLine t (some (π j)) (S.turn D π (t+1) a x) := by
  simp only [turn,through_apply,adjusted_apply,Change.fu_apply]
  rw [S.vertical.turn_carry D.vertical S.chart D.chart h.tick ha ht j hj]

end Stage
end GpFruit
end

/- Seats -/
section
open Finset GammaDwork Equiv GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Stage
open Rank.Line Rank.Tate Rank.Lift Silent.Tate

variable {p t n : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]

def shelf (B : Type) [Fintype B] (t : ℕ) : Finset B :=
  (exists_subset_card_eq (s:=univ) (show min t (Fintype.card B) ≤ (univ : Finset B).card
    by rw [card_univ]; exact min_le_right _ _)).choose

lemma shelf_card (t : ℕ) (ht : t ≤ Fintype.card B) : (shelf B t).card = t :=
  (exists_subset_card_eq (s:=univ) (show min t (Fintype.card B) ≤ (univ : Finset B).card
    by rw [card_univ]; exact min_le_right _ _)).choose_spec.2.trans (min_eq_left ht)

def Seat (B : Type) [Fintype B] : ℕ → Type
  | 0 => Option B
  | t+1 => Generator (shelf B t) (t+1)

def Slot : ℕ → Type
  | 0 => Unit
  | _+1 => Empty

instance seat_fintype (t : ℕ) : Fintype (Seat B t) := by
  cases t <;> unfold Seat <;> infer_instance

instance slot_fintype (t : ℕ) : Fintype (Slot t) := by
  cases t <;> unfold Slot <;> infer_instance

def depth (B : Type) [Fintype B] : (t : ℕ) → Seat B t → ℕ
  | 0 => fun _ => 0
  | t+1 => generatorShift (shelf B t) (t+1)

variable (hb : 1 ≤ Fintype.card B)
variable (S D : Stage p B)

def panel (hb : 1 ≤ Fintype.card B) (S : Stage p B) (t : ℕ)
    (ht : t ≤ Fintype.card B+1) :
    Parametric p (Seat B t) (Slot t) (Option B) (Index B) := by
  cases t with
  | zero => exact zeroLayer S.frame.a S.nodes hb
  | succ t =>
    exact positive S.frame.a S.nodes (shelf B t) (t+1) hb ht (Nat.succ_pos _)
      (shelf_card _ (Nat.le_of_succ_le_succ ht))

variable {S D}
variable (ht : t ≤ Fintype.card B+1)

lemma panel_source :
    (panel hb S t ht).source = wordWeight (depth B t) := by
  cases t with
  | zero => funext x; change x.2.degree = 0 + x.2.degree; rw [zero_add]
  | succ => rfl

lemma panel_target : (panel hb S t ht).target = indexWeight := by cases t <;> rfl

lemma panel_valid : (panel hb S t ht).valid = usable t := by cases t <;> rfl

lemma panel_live (x : Float.quotient p B) :
    Rank.Lift.Live (panel hb S t ht) x ↔ Cut.Live (usable t) x := by cases t <;> rfl

lemma panel_col (j : Option B) :
    (panel hb S t ht).col j = Rank.Tate.extend (Rank.Line.column S.frame.a 1 j) := by cases t <;> rfl

abbrev Free (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) :=
  Coeffs p (Seat B t) (Option B)

abbrev Lifted (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) :=
  Operator p (Seat B t) (Option B)

def degrees (p : ℕ) [Fact p.Prime] (z : Option B → Fin (p^n)) (j : Option B) : ℂ_[p] :=
  (Grid.digits z j:ℂ_[p])

lemma degrees_bound (z : Option B → Fin (p^n)) (j : Option B) : ‖degrees p z j‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ _

lemma charge_le (p n : ℕ) [Fact p.Prime] [NeZero n] :
    ‖((p^n:ℕ) : ℂ_[p])‖ ≤ Raw.Canonical.rate p := by
  have h := IsUltrametricDist.norm_natCast_le_one ℂ_[p] p
  rw [Nat.cast_pow,norm_pow]
  exact (pow_le_pow_of_le_one (norm_nonneg _) h (NeZero.pos n)).trans
    (by rw [pow_one]; exact step_rate p)

variable (hp : 2 ≤ p) {π : Perm (Option B)}

def admissible (t : ℕ) (z : Option B → Fin (p^n)) : Prop :=
  ∃ I : Finset (Option B), I.card = t ∧ Word.Layer (p^n) I (Grid.digits z)

abbrev Board (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B) (S D : Stage p B) (π : Perm (Option B))
    (t : ℕ) (ht : t ≤ Fintype.card B+1) (z : Option B → Fin (p^n)) :=
  Lifting (panel hb S t ht) (panel hb D t ht) π ((p^n:ℕ):ℂ_[p]) (degrees p z)
    (Raw.Canonical.rate p) (act hp S D n π t z)

variable {z : Option B → Fin (p^n)}

theorem board_exists [NeZero n] (h : Move S D n π) (hz : admissible t z) :
    Nonempty (Board hp hb S D π t ht z) := by
  refine lift_live _ _ (Raw.Canonical.rate_pos p).le (Raw.Canonical.rate_lt_one p).le π (charge_le p n)
    (degrees_bound z) _ ?_ ?_ ?_
  · rw [panel_target]
    exact act_cost hp h (NeZero.pos n) _ _
  · intro x _
    exact (panel_live (S:=D) hb ht _).mpr (act_live _ _ _ _ _ _)
  intro j x hx
  rw [panel_col,panel_col]
  have hx' := (panel_live (S:=S) hb ht x).mp hx
  obtain ⟨I,rfl,hi⟩ := hz
  exact act_var hp hb h hi j x hx'

def board [NeZero n] (h : Move S D n π) (hz : admissible t z) : Board hp hb S D π t ht z :=
  Classical.choice (board_exists hb ht hp h hz)

lemma is_costed (V : Board hp hb S D π t ht z) :
    Travel (Raw.Canonical.rate p) (wordWeight (depth B t)) V.base := by
  rw [← panel_source (S:=D) hb ht]
  exact V.base_cost

lemma norm_base (V : Board hp hb S D π t ht z) : ‖V.base‖ ≤ 1 :=
  travel_norm V.base_cost (Raw.Canonical.rate_pos p).le (Raw.Canonical.rate_lt_one p).le

lemma norm_upper (V : Board hp hb S D π t ht z) : ‖V.upper‖ ≤ 1 :=
  travel_norm V.upper_cost (Raw.Canonical.rate_pos p).le (Raw.Canonical.rate_lt_one p).le

lemma on_return [NeZero n] (h : Move S S n π) (V : Board hp hb S S π t ht z)
    {k : ℕ} (hk : 1 ≤ k) :
    nuclearTrace (act hp S S n π t z ^ k) =
      nuclearTrace (V.base^k) - nuclearTrace (V.upper^k) :=
  (V.trace_on_rows (power_contract p n) (degrees_bound z)
    (act_nuclear hp h (NeZero.pos n) _ _)
    (fun x => (panel_live (S:=S) hb ht (act hp S S n π t z x)).mpr (act_live hp _ _ _ _ _)) hk).symm

variable {A : Type} [Fintype A] [DecidableEq A] (σ : Perm A)

theorem on_loops [NeZero n] (h : Move S S n π) (V : Board hp hb S S π t ht z) :
    loop hp σ S S n π t z =
      ∏ c : Silent.Cycles σ, (nuclearTrace (V.base^Fintype.card (Silent.Rows σ c)) -
        nuclearTrace (V.upper^Fintype.card (Silent.Rows σ c))) :=
  prod_congr rfl fun c _ => on_return hb ht hp h V (Fintype.card_pos_iff.mpr (Silent.cycle_nonempty σ c))

theorem positive_return [NeZero n] (h : Move S S n π)
    (ht' : t+1 ≤ Fintype.card B+1) (V : Board hp hb S S π (t+1) ht' z) :
    Grid.ratio σ π p n * loop hp σ S S n π (t+1) z =
      nuclearTrace (common σ π (power_contract p n).le (degrees_bound z) (fun _ => V.base)) := by
  have hz (k : ℕ) : nuclearTrace (V.upper^k) = 0 := by
    have he : V.upper^k = 0 := by
      apply ext_basis
      intro e
      exact Empty.elim e
    rw [he,nuclearTrace_zero]
  rw [on_loops hb ht' hp σ h V]
  simp only [hz,sub_zero]
  exact joint_trace σ π (fun _ => V.base) (fun _ => V.base_var)
    (fun _ => norm_base hb ht' hp V) (power_contract p n) (degrees_bound z)

theorem zero_return [NeZero n] (h : Move S S n π)
    (ht' : 0 ≤ Fintype.card B+1) (V : Board hp hb S S π 0 ht' z) :
    Grid.ratio σ π p n * loop hp σ S S n π 0 z =
      superTrace σ π (power_contract p n).le (degrees_bound z) V.base
        ((relation (none : Option B)).pad V.upper) := by
  rw [on_loops hb ht' hp σ h V]
  exact zero_ratio σ π none V.base_var V.upper_var
    (norm_base hb ht' hp V) (norm_upper hb ht' hp V) (degrees_bound z)

end GpFruit.Stage
end
end

/- FiberWedge -/
section
open Finset
noncomputable section
namespace GpFruit.Fiber.Koszul

abbrev Cube (B V : Type) := Finset B → V

variable {B R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

def coeff (B : Type) : Module.End R V →ₐ[R] Module.End R (Cube B V) where
  toFun f :=
    { toFun := fun x M => f (x M)
      map_add' := fun x y => funext fun M => map_add f (x M) (y M)
      map_smul' := fun c x => funext fun M => map_smul f c (x M) }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma coeff_apply (f : Module.End R V) (x : Cube B V) (M : Finset B) :
    coeff B f x M = f (x M) := rfl

section
variable {A : Type} [Ring A]

lemma square_sum (s : Finset B) (f : B → A) (sq : ∀ i, f i * f i = 0)
    (anti : ∀ i j, i ≠ j → f i * f j + f j * f i = 0) :
    (∑ i ∈ s, f i) * (∑ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha : f i * (∑ j ∈ s, f j) + (∑ j ∈ s, f j) * f i = 0 := by
      rw [mul_sum,sum_mul,← sum_add_distrib]
      exact sum_eq_zero fun j hj => anti i j (by rintro rfl; exact hi hj)
    rw [sum_insert hi,add_mul,mul_add,mul_add,sq,ih,zero_add,add_zero,ha]

end

variable [LinearOrder B]

def parity (R : Type) [CommRing R] (i : B) (M : Finset B) : R :=
  (-1 : R) ^ (M.filter fun j => j < i).card

lemma parity_square (i : B) (M : Finset B) : parity R i M * parity R i M = 1 := by
  rw [parity,← mul_pow,neg_mul_neg,one_mul,one_pow]

lemma parity_insert (i j : B) {M : Finset B} (hj : j ∉ M) :
    parity R i (insert j M) = (if j < i then -1 else 1 : R) * parity R i M := by
  rw [parity,parity,filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hj (mem_filter.mp h).1),pow_succ']
  · rw [one_mul]

lemma parity_erase (i j : B) {M : Finset B} (hj : j ∈ M) :
    parity R i M = (if j < i then -1 else 1 : R) * parity R i (M.erase j) := by
  simpa only [insert_erase hj] using parity_insert (R := R) i j (notMem_erase j M)

variable (R V)

def cut (i : B) : Module.End R (Cube B V) where
  toFun x M := if i ∈ M then 0 else parity R i M • x (insert i M)
  map_add' x y := by funext M; by_cases h : i ∈ M <;> simp [h,smul_add]
  map_smul' c x := by funext M; by_cases h : i ∈ M <;> simp [h,smul_comm (parity R i M) c]

def put (i : B) : Module.End R (Cube B V) where
  toFun x M := if i ∈ M then parity R i M • x (M.erase i) else 0
  map_add' x y := by funext M; by_cases h : i ∈ M <;> simp [h,smul_add]
  map_smul' c x := by funext M; by_cases h : i ∈ M <;> simp [h,smul_comm (parity R i M) c]

variable {R V}

lemma cut_apply (i : B) (x : Cube B V) (M : Finset B) :
    cut R V i x M = if i ∈ M then 0 else parity R i M • x (insert i M) := rfl

lemma put_apply (i : B) (x : Cube B V) (M : Finset B) :
    put R V i x M = if i ∈ M then parity R i M • x (M.erase i) else 0 := rfl

lemma coeff_cut (f : Module.End R V) (i : B) :
    coeff B f * cut R V i = cut R V i * coeff B f := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [mul_apply_eq_comp,cut_apply,coeff_apply]
  split <;> simp

lemma coeff_put (f : Module.End R V) (i : B) :
    coeff B f * put R V i = put R V i * coeff B f := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [mul_apply_eq_comp,put_apply,coeff_apply]
  split <;> simp

variable (R V)

lemma cut_square (i : B) : cut R V i * cut R V i = 0 := by
  apply LinearMap.ext
  intro x
  funext M
  simp [mul_apply_eq_comp,cut_apply]

lemma cut_cut (i j : B) (hne : i ≠ j) :
    cut R V i * cut R V j + cut R V j * cut R V i = 0 := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp,cut_apply,
    LinearMap.zero_apply,Pi.zero_apply]
  by_cases hi : i ∈ M
  · simp [hi]
  by_cases hj : j ∈ M
  · simp [hj]
  simp only [mem_insert,hne,hne.symm,hi,hj,
    or_self,ite_false,insert_comm j i,smul_smul,← add_smul]
  rw [parity_insert j i hi,parity_insert i j hj]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
    ring_nf
    exact zero_smul _ _
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
    ring_nf
    exact zero_smul _ _

lemma cut_put_same (i : B) :
    cut R V i * put R V i + put R V i * cut R V i = 1 := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp,cut_apply,put_apply,
    one_apply_eq_self]
  by_cases hi : i ∈ M
  · have h : parity R i M = parity R i (M.erase i) := by
      simpa using parity_erase (R := R) i i hi
    simp [hi,insert_erase hi,h,smul_smul,parity_square]
  · simp [hi,erase_insert hi,parity_insert i i hi,smul_smul,parity_square]

lemma cut_put_ne (i j : B) (hne : i ≠ j) :
    cut R V i * put R V j + put R V j * cut R V i = 0 := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp,cut_apply,put_apply,
    LinearMap.zero_apply,Pi.zero_apply]
  by_cases hi : i ∈ M
  · simp [hi,hne]
  by_cases hj : j ∈ M
  · simp only [hi,hj,mem_insert,mem_erase,hne.symm,and_false,
      or_true,ite_true,ite_false,erase_insert_of_ne hne,smul_smul,← add_smul]
    rw [parity_insert j i hi,parity_erase i j hj]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
      ring_nf
      exact zero_smul _ _
    · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
      ring_nf
      exact zero_smul _ _
  · simp [hj,hne.symm]

variable [Fintype B]

def lower (a : B → R) := ∑ i, a i • cut R V i
def raise (a : B → R) := ∑ i, a i • put R V i

variable {R V}

lemma coeff_lower (f : Module.End R V) (a : B → R) :
    coeff B f * lower R V a = lower R V a * coeff B f := by
  simp only [lower,mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,coeff_cut]

lemma coeff_raise (f : Module.End R V) (a : B → R) :
    coeff B f * raise R V a = raise R V a * coeff B f := by
  simp only [raise,mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,coeff_put]

variable (V)

lemma lower_square (a : B → R) : lower R V a * lower R V a = 0 := by
  refine square_sum univ (fun i => a i • cut R V i) ?_ ?_
  · intro i
    rw [smul_mul_assoc,mul_smul_comm,cut_square,smul_zero,smul_zero]
  · intro i j hij
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      smul_comm (a j) (a i),← smul_add,← smul_add,cut_cut R V i j hij,smul_zero,smul_zero]

lemma lower_add (a b : B → R) : lower R V (a+b) = lower R V a + lower R V b := by
  simp only [lower,Pi.add_apply,add_smul,sum_add_distrib]

lemma lower_lower (a b : B → R) :
    lower R V a * lower R V b + lower R V b * lower R V a = 0 := by
  have h := lower_square V (a+b)
  rwa [lower_add,add_mul,mul_add,mul_add,lower_square,lower_square,zero_add,add_zero] at h

lemma lower_raise (a b : B → R) :
    lower R V a * raise R V b + raise R V b * lower R V a = (∑ i, b i * a i) • 1 := by
  rw [lower,mul_sum,sum_mul,← sum_add_distrib,Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [raise,mul_sum,sum_mul,← sum_add_distrib,sum_eq_single i]
  · rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      smul_comm (a i) (b i),← smul_add,← smul_add,cut_put_same,mul_smul]
  · intro j _ hji
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      smul_comm (a i) (b j),← smul_add,← smul_add,cut_put_ne R V i j hji.symm,
      smul_zero,smul_zero]
  · exact fun h => (h (mem_univ _)).elim

lemma raise_empty (a : B → R) (x : Cube B V) : raise R V a x ∅ = 0 := by
  simp [raise,LinearMap.sum_apply,Finset.sum_apply,put_apply]

omit [Fintype B] in
lemma lower_ne {x : Cube B V} (h : ∀ i, cut R V i x = 0) {M : Finset B} (hm : M ≠ ∅) :
    x M = 0 := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hm
  have he := congrFun (h i) (M.erase i)
  rw [cut_apply,ite_eq_right (notMem_erase _ _),insert_erase hi,Pi.zero_apply] at he
  have ht := congrArg (fun v : V => parity R i (M.erase i) • v) he
  simpa only [smul_smul,parity_square,one_smul,smul_zero] using ht

end GpFruit.Fiber.Koszul
end
end

/- Oriented -/
section
open Finset Equiv GammaDwork
open scoped Classical
noncomputable section
namespace GpFruit.Digits

open Fiber.Koszul
open Silent.Tate (twist koszul_twist)

variable {J R : Type} [LinearOrder J] [CommRing R]
variable {π τ : Perm J} {i j : J} {I : Finset J}

lemma send_insert (π : Perm J) (i : J) (I : Finset J) :
    send π (insert i I) = insert (π i) (send π I) := map_insert _ _ _

lemma send_erase (π : Perm J) (i : J) (I : Finset J) :
    send π (I.erase i) = (send π I).erase (π i) := by
  ext j
  obtain ⟨k,rfl⟩ := π.surjective j
  rw [mem_send,mem_erase,mem_erase,mem_send,π.injective.ne_iff]

lemma send_one (I : Finset J) : send 1 I = I :=
  (send_fixed _ _).mpr fun _ => Iff.rfl

lemma parity_product (R : Type) [CommRing R] (i : J) (I : Finset J) :
    parity R i I = ∏ j ∈ I, if j < i then (-1:R) else 1 := by
  rw [← prod_filter,prod_const,parity]

def inversion (R : Type) [CommRing R] (π : Perm J) (i j : J) : R :=
  if i < j ∧ π j < π i then -1 else 1

lemma inversion_product (R : Type) [CommRing R] (π : Perm J) (h : i ≠ j) :
    inversion R π i j * inversion R π j i =
      (if j < i then -1 else 1) * (if π j < π i then -1 else 1) := by
  rcases lt_or_gt_of_ne h with h₁|h₁ <;>
    rcases lt_or_gt_of_ne (π.injective.ne h) with h₂|h₂ <;>
    simp [inversion,h₁,h₂,not_lt.mpr h₁.le,not_lt.mpr h₂.le]

lemma twist_insert (R : Type) [CommRing R] (π : Perm J) (h : i ∉ I) :
    twist R π (insert i I) =
      parity R i I * parity R (π i) (send π I) * twist R π I := by
  change (∏ l ∈ insert i I, ∏ j ∈ insert i I, inversion R π l j) =
      _ * _ * (∏ l ∈ I, ∏ j ∈ I, inversion R π l j)
  have he : inversion R π i i = 1 := by simp [inversion]
  rw [prod_insert h,prod_insert h,he,one_mul]
  simp only [prod_insert h]
  rw [prod_mul_distrib,← mul_assoc,parity_product,parity_product,send,prod_map]
  congr 1
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  exact inversion_product R π (by rintro rfl; exact h hj)

theorem twist_face (π : Perm J) (h : i ∉ I) :
    twist R π (insert i I) * parity R (π i) (send π I) =
      parity R i I * twist R π I := by
  rw [twist_insert R π h,mul_right_comm,mul_assoc (parity R i I),parity_square,mul_one]

theorem twist_mul (R : Type) [CommRing R] (τ π : Perm J) (I : Finset J) :
    twist R (τ*π) I = twist R π I * twist R τ (send π I) := by
  induction I using Finset.induction_on with
  | empty => simp [twist,send]
  | @insert j I hj ih =>
    rw [twist_insert R _ hj,ih,twist_insert R π hj,send_insert,
      twist_insert R τ (mt (mem_send π I j).mp hj),send_mul,Perm.mul_apply]
    symm
    calc _ = (parity R (π j) (send π I) * parity R (π j) (send π I)) *
        (parity R j I * parity R (τ (π j)) (send τ (send π I)) *
          (twist R π I * twist R τ (send π I))) := by ac_rfl
         _ = _ := by rw [parity_square,one_mul]

lemma twist_one (R : Type) [CommRing R] (I : Finset J) : twist R 1 I = 1 := by
  refine prod_eq_one fun i _ => prod_eq_one fun j _ => if_neg ?_
  exact fun h => (not_lt.mpr h.1.le) h.2

lemma twist_unit (R : Type) [CommRing R] (π : Perm J) (I : Finset J) :
    twist R π I * twist R π I = 1 := by
  unfold twist
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  rw [← prod_mul_distrib]
  refine prod_eq_one fun j _ => ?_
  split <;> simp

variable [Fintype J]

def ink (β : J → R) (π : Perm J) (I : Finset J) (a : J → ℕ) : R :=
  twist R π I * (∏ j ∈ Iᶜ, β j ^ a j)

lemma weight {Q : ℕ} {a : J → ℕ} (β : J → R) (I : Fiber.ColumnLayer π Q a) :
    Fiber.columnWeight π β I = (-1:R)^I.val.card * ink β π I.val a := by
  have h := koszul_twist (R:=R) π ⟨I.val,I.property.1⟩
  rw [Fiber.columnWeight,ink,← mul_assoc]
  exact congrArg (fun z => (-1:R)^I.val.card * z * (∏ j ∈ I.valᶜ, β j ^ a j)) h

variable {p n m : ℕ} [Fact p.Prime]

lemma norm_twist (π : Perm J) (I : Finset J) : ‖twist ℂ_[p] π I‖ = 1 := by
  have h := congrArg norm (twist_unit ℂ_[p] π I)
  rw [norm_mul,norm_one] at h
  nlinarith [norm_nonneg (twist ℂ_[p] π I)]

lemma norm_ink {β : J → ℂ_[p]} (hβ : ∀ j, ‖β j‖ ≤ 1) (π : Perm J)
    (I : Finset J) (a : J → ℕ) : ‖ink β π I a‖ ≤ 1 := by
  rw [ink,norm_mul,norm_twist,one_mul,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hβ _)

theorem ink_append (β : J → ℂ_[p]) (ht : ∀ j, β (π j) = β j ^ p^n)
    (τ : Perm J) (I : Finset J) (a : J → Fin (p^n)) (d : J → Fin (p^m)) :
    ink β (τ*π) I (Grid.digits (append p π a d)) =
      ink β π I (Grid.digits a) * ink β τ (send π I) (Grid.digits d) := by
  rw [ink,ink,ink,twist_mul,Digits.beta π a d β ht]
  ac_rfl

end GpFruit.Digits
end

open Finset Equiv GammaDwork
open scoped Classical
noncomputable section
namespace GpFruit.Digits

open Fiber.Koszul
open Silent.Tate (twist koszul_twist)

variable {J M R : Type} [LinearOrder J] [CommRing R]
variable {π τ : Perm J} {i j : J} {I : Finset J} {q : ℕ}

abbrev Darts (q : ℕ) (I : Finset J) :=
  {a : J → Fin q // Word.Layer q I (Grid.digits a)}

def spin (q : ℕ) (i : J) : Perm (J → Fin q) :=
  Equiv.piCongrRight (β₁:=fun _ => Fin q) (β₂:=fun _ => Fin q)
    (fun j => if j=i then finRotate q else Equiv.refl _)

lemma spin_apply (q : ℕ) (i : J) (a : J → Fin q) (j : J) :
    spin q i a j = if j=i then finRotate q (a j) else a j := by
  unfold spin
  by_cases h : j=i <;> simp [h]

def next (hi : i ∉ I) (q : ℕ) : Perm (Darts q I) :=
  (spin q i).subtypePerm (p:=fun a => Word.Layer q I (Grid.digits a)) (by
    intro a
    have h (j) (hj : j ∈ I) : Grid.digits (spin q i a) j = Grid.digits a j := by
      rw [Grid.digits,Grid.digits,spin_apply,if_neg (by rintro rfl; exact hi hj)]
    exact ⟨fun H j hj => (h j hj).symm.trans (H j hj),
      fun H j hj => (h j hj).trans (H j hj)⟩)

lemma next_val (hi : i ∉ I) (a : Darts q I) (j : J) :
    (next hi q a).val j = if j=i then finRotate q (a.val j) else a.val j :=
  spin_apply q i a.val j

lemma next_up (hi : i ∉ I) (a : Darts q I) (h : Grid.digits a.val i + 1 < q) :
    Grid.digits (next hi q a).val = Raw.up (Grid.digits a.val) i := by
  funext j
  rw [Raw.up,Grid.digits,next_val]
  by_cases he : j=i
  · subst j
    simp only [ite_true]
    have he (x : Fin q) (hx : x.val + 1 < q) : (finRotate q x).val = x.val + 1 := by
      cases q with
      | zero => omega
      | succ n =>
        cases x with
        | mk k hk =>
          change k + 1 < n + 1 at hx
          rw [finRotate_of_lt (Nat.lt_of_succ_lt_succ hx)]
    exact he _ h
  rw [if_neg he,if_neg he,add_zero]
  rfl

lemma next_reset (hi : i ∉ I) (a : Darts q I) (h : Grid.digits a.val i = q-1) :
    Grid.digits (next hi q a).val = Raw.reset (Grid.digits a.val) i := by
  funext j
  rw [Raw.reset,Grid.digits,next_val]
  by_cases he : j=i
  · subst j
    simp only [ite_true]
    have he (x : Fin q) (hx : x.val = q - 1) : (finRotate q x).val = 0 := by
      cases q with
      | zero => omega
      | succ n =>
        have he : x = Fin.last n := Fin.ext (by simpa using hx)
        rw [he,finRotate_last]
        rfl
    exact he _ h
  rw [if_neg he,if_neg he]
  rfl

def forget (i : J) (I : Finset J) (a : Darts q (insert i I)) : Darts q I :=
  ⟨a.val,fun j hj => a.property j (mem_insert_of_mem hj)⟩

lemma forget_max (a : Darts q (insert i I)) :
    Grid.digits (forget i I a).val i = q-1 := a.property i (mem_insert_self _ _)

def atMax (q : ℕ) (i : J) (I : Finset J) :
    Darts q (insert i I) ≃ {a : Darts q I // Grid.digits a.val i = q-1} where
  toFun a := ⟨forget i I a,forget_max a⟩
  invFun a := ⟨a.val.val,by
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact a.property
    exact a.val.property j h⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype J]

lemma excl (hi : i ∉ I) : Iᶜ = insert i (insert i I)ᶜ := by
  ext j
  by_cases h : j=i <;> simp [h,hi]

lemma ink_separate (β : J → R) (π : Perm J) (hi : i ∉ I) (a : J → ℕ) :
    ink β π I a = β i ^ a i * twist R π I * ∏ j ∈ (insert i I)ᶜ, β j ^ a j := by
  rw [ink,excl hi,prod_insert (by simp)]
  ac_rfl

lemma ink_up (β : J → R) (π : Perm J) (hi : i ∉ I) (a : J → ℕ) :
    ink β π I (Raw.up a i) = ink β π I a * β i := by
  have he : (∏ j ∈ (insert i I)ᶜ, β j ^ Raw.up a i j) = ∏ j ∈ (insert i I)ᶜ, β j ^ a j := by
    apply prod_congr rfl
    intro j hj
    rw [Raw.up,if_neg (fun h => mem_compl.mp hj (mem_insert.mpr (Or.inl h))),add_zero]
  rw [ink_separate β π hi,ink_separate β π hi,he,Raw.up,if_pos rfl,pow_succ]
  ac_rfl

lemma ink_reset (β : J → R) (π : Perm J) (hi : i ∉ I) (a : J → ℕ) :
    parity R i I * ink β π I (Raw.reset a i) =
      parity R (π i) (send π I) * ink β π (insert i I) a := by
  have he : (∏ j ∈ (insert i I)ᶜ, β j ^ Raw.reset a i j) = ∏ j ∈ (insert i I)ᶜ, β j ^ a j := by
    apply prod_congr rfl
    intro j hj
    rw [Raw.reset,if_neg (fun h => mem_compl.mp hj (mem_insert.mpr (Or.inl h)))]
  rw [ink_separate β π hi,he,Raw.reset,if_pos rfl,pow_zero,one_mul,ink,← mul_assoc,
    ← twist_face π hi]
  ac_rfl

lemma ink_max (β : J → R) (π : Perm J) (hi : i ∉ I) {a : J → ℕ} (ha : a i = q-1)
    (hq : 0 < q) :
    parity R i I * (ink β π I a * β i) =
      parity R (π i) (send π I) * (ink β π (insert i I) a * β i ^ q) := by
  rw [← mul_assoc _ (ink _ _ (insert i I) a),← ink_reset _ _ hi,
    ink_separate β π hi,ink_separate β π hi]
  have he : (∏ j ∈ (insert i I)ᶜ, β j ^ Raw.reset a i j) = ∏ j ∈ (insert i I)ᶜ, β j ^ a j := by
    apply prod_congr rfl
    intro j hj
    rw [Raw.reset,if_neg (fun h => mem_compl.mp hj (mem_insert.mpr (Or.inl h)))]
  have hh := congrArg (β i ^ ·) (show a i + 1 = q by omega)
  rw [pow_succ] at hh
  rw [he,Raw.reset,if_pos rfl,pow_zero,one_mul,← hh]
  ac_rfl

variable [AddCommGroup M] [Module R M]

def blend (β : J → R) (π : Perm J) (I : Finset J) (F : Darts q I → M) : M :=
  ∑ a, ink β π I (Grid.digits a.val) • F a

theorem carry (β : J → R) (π : Perm J) (hi : i ∉ I) (F G : Darts q I → M)
    (U V : Darts q (insert i I) → M)
    (hn : ∀ a : Darts q I, Grid.digits a.val i + 1 < q → F (next hi q a) = G a)
    (hc : ∀ a, F (next hi q (forget i I a)) = U a)
    (hz : ∀ a, G (forget i I a) = V a) :
    parity R i I • blend β π I (fun a => F a - β i • G a) =
      parity R (π i) (send π I) • blend β π (insert i I) (fun a => U a - β i ^ q • V a) := by
  let H (a : Darts q I) := ink β π I (Grid.digits (next hi q a).val) • F (next hi q a) -
    ink β π I (Grid.digits a.val) • β i • G a
  have he : blend β π I (fun a => F a - β i • G a) = ∑ a, H a := by
    simp only [blend,H,smul_sub,Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (next hi q) (fun a => ink β π I (Grid.digits a.val) • F a)]
  have hsmall (a : Darts q I) (h : Grid.digits a.val i ≠ q-1) : H a = 0 := by
    have ht : Grid.digits a.val i < q := (a.val i).isLt
    have hl : Grid.digits a.val i + 1 < q := by omega
    dsimp only [H]
    rw [next_up hi a hl,hn a hl,ink_up β π hi,smul_smul,sub_self]
  rw [he,← Finset.sum_filter_of_ne (p:=fun a : Darts q I => Grid.digits a.val i = q-1)
    (fun a _ h => Classical.byContradiction fun h' => h (hsmall a h')),
    Finset.sum_subtype _ (p:=fun a : Darts q I => Grid.digits a.val i = q-1) (fun _ => by simp) H,blend,Finset.smul_sum,Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (atMax q i I) _ _ fun a => ?_
  change _ = parity R i I • H (forget i I a)
  have hq : 0 < q := Nat.zero_lt_of_lt (a.val i).isLt
  have hr : Grid.digits a.val i = q-1 := forget_max a
  dsimp only [H]
  rw [next_reset hi _ (forget_max a),hc,hz]
  simp only [forget,smul_sub,smul_smul,ink_reset β π hi,ink_max β π hi hr hq]

end GpFruit.Digits
end
end

/- Mix -/
section
open Finset GammaDwork Equiv
open scoped Classical
noncomputable section
namespace GpFruit.Digits

variable {J M R : Type} [LinearOrder J] {q : ℕ}
variable {p n m : ℕ} [Fact p.Prime]

def stack (p : ℕ) [Fact p.Prime] (π : Perm J) (I : Finset J)
    (x : Darts (p^n) I) (y : Darts (p^m) (send π I)) : Darts (p^(n+m)) I :=
  ⟨append p π x.val y.val,(layer_append π _ _).mpr ⟨x.property,y.property⟩⟩

def doubles (p n m : ℕ) [Fact p.Prime] (π : Perm J) (I : Finset J) :
    Darts (p^n) I × Darts (p^m) (send π I) ≃ Darts (p^(n+m)) I where
  toFun w := stack p π I w.1 w.2
  invFun z :=
    let w := (split p n m π).symm z.val
    have he : Word.Layer (p^(n+m)) I (Grid.digits (append p π w.1 w.2)) := by
      have h : append p π w.1 w.2 = z.val := (split p n m π).apply_symm_apply _
      rw [h]
      exact z.property
    (⟨w.1,((layer_append π _ _).mp he).1⟩,⟨w.2,((layer_append π _ _).mp he).2⟩)
  left_inv w := by
    have h := (split p n m π).symm_apply_apply (w.1.val,w.2.val)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  right_inv z := Subtype.ext ((split p n m π).apply_symm_apply z.val)

variable [Fintype J]

lemma ink_stack {β β' : J → ℂ_[p]} {π : Perm J} (ht : ∀ j, β' (π j) = β j ^ p^n)
    (τ : Perm J) (I : Finset J) (a : Darts (p^n) I) (d : Darts (p^m) (send π I)) :
    ink β (τ*π) I (Grid.digits (stack p π I a d).val) =
      ink β π I (Grid.digits a.val) * ink β' τ (send π I) (Grid.digits d.val) := by
  have he : (send π I)ᶜ = send π Iᶜ := by
    ext j
    obtain ⟨i,rfl⟩ := π.surjective j
    rw [mem_compl,mem_send,mem_send,mem_compl]
  rw [ink,ink,ink,twist_mul,he,show send π Iᶜ = Iᶜ.map π.toEmbedding from rfl,prod_map]
  have hh : (∏ j ∈ Iᶜ, β j ^ Grid.digits (stack p π I a d).val j) =
      (∏ j ∈ Iᶜ, β j ^ Grid.digits a.val j) *
      (∏ j ∈ Iᶜ, β' (π j) ^ Grid.digits d.val (π j)) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    change β j ^ ((a.val j).val + p^n * (d.val (π j)).val) =
      β j ^ (a.val j).val * β' (π j) ^ (d.val (π j)).val
    rw [ht,pow_add,pow_mul]
  rw [hh]
  simp only [Equiv.coe_toEmbedding]
  ac_rfl

theorem blend_product [Ring R]
    [Module ℂ_[p] R] [IsScalarTower ℂ_[p] R R] [SMulCommClass ℂ_[p] R R]
    {β β' : J → ℂ_[p]} {π : Perm J} (ht : ∀ j, β' (π j) = β j ^ p^n)
    (τ : Perm J) (I : Finset J)
    (F : Darts (p^n) I → R) (G : Darts (p^m) (send π I) → R)
    (H : Darts (p^(n+m)) I → R)
    (he : ∀ a d, H (stack p π I a d) = G d * F a) :
    blend β (τ*π) I H = blend β' τ (send π I) G * blend β π I F := by
  unfold blend
  rw [← Equiv.sum_comp (doubles p n m π I)
    (fun x => ink β (τ*π) I (Grid.digits x.val) • H x),Fintype.sum_prod_type,
    Finset.sum_comm,Finset.sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change ink β (τ*π) I (Grid.digits (stack p π I a d).val) • H (stack p π I a d) = _
  rw [ink_stack ht,he,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

theorem flip [AddCommMonoid M] (π : Perm J) (q : ℕ)
    (F : Finset J → (J → Fin q) → M) :
    (∑ z : J → Fin q, ∑ I : Fiber.ColumnLayer π q (Grid.digits z), F I.val z) =
      ∑ I ∈ univ.filter (fun I : Finset J => send π I = I),
        ∑ a : Darts q I, F I a.val := by
  have hu (z : J → Fin q) : (∑ I : Fiber.ColumnLayer π q (Grid.digits z), F I.val z) =
      ∑ I : Finset J, if send π I = I ∧ Word.Layer q I (Grid.digits z) then F I z else 0 := by
    rw [← sum_filter]
    symm
    apply sum_subtype _ (p := fun I => (∀ j, π j ∈ I ↔ j ∈ I) ∧
      ∀ j ∈ I, Grid.digits z j = q-1) _ (fun I => F I z)
    intro I
    simp only [mem_filter,mem_univ,true_and,send_fixed,Word.Layer]
  simp_rw [hu]
  rw [Finset.sum_comm,sum_filter]
  refine sum_congr rfl fun I _ => ?_
  by_cases hi : send π I = I
  · simp only [hi,true_and,ite_true]
    rw [← sum_filter]
    apply sum_subtype _ (p:=fun a => Word.Layer q I (Grid.digits a)) _ (F I)
    intro a
    simp
  simp [hi]

theorem change_order [CommRing R] (π : Perm J) (q : ℕ) (β : J → R)
    (F : Finset J → (J → Fin q) → R) :
    (∑ z : J → Fin q, ∑ I : Fiber.ColumnLayer π q (Grid.digits z),
      Fiber.columnWeight π β I * F I.val z) =
      ∑ I ∈ univ.filter (fun I : Finset J => send π I = I),
        (-1:R)^I.card * blend β π I (fun a : Darts q I => F I a.val) := by
  simp_rw [weight]
  rw [flip π q (fun I z => (-1:R)^I.card * ink β π I (Grid.digits z) * F I z)]
  refine sum_congr rfl fun I _ => ?_
  rw [blend,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by rw [smul_eq_mul,mul_assoc]

theorem by_degree [AddCommMonoid M] (π : Perm J) (F : Finset J → M) :
    (∑ I ∈ univ.filter (fun I : Finset J => send π I = I), F I) =
    ∑ t ∈ range (Fintype.card J + 1),
      ∑ I ∈ univ.filter (fun I : Finset J => I.card = t ∧ send π I = I), F I := by
  simp only [sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro I _
  rw [sum_eq_single I.card]
  · simp
  · intro n _ hn
    rw [if_neg (fun h => hn h.1.symm)]
  intro h
  exact (h (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ I)))).elim

end GpFruit.Digits
end

open Finset GammaDwork Equiv
open scoped Classical
noncomputable section
namespace GpFruit.Stage
open Digits Silent

variable {p n : ℕ} [Fact p.Prime] [NeZero n] {B A : Type}
variable [Fintype B] [DecidableEq B] [LinearOrder (Option B)] [Fintype A] [DecidableEq A]
variable (hp : 2 ≤ p) (σ : Perm A)
variable {π : Perm (Option B)} {S : Stage p B}

def paired (S : Stage p B) (n : ℕ) (π : Perm (Option B)) (t : ℕ) (z : Option B → Fin (p^n)) :=
  Grid.ratio σ π p n * loop hp σ S S n π t z

theorem circle [Nonempty A] (h : Move S S n π) :
    Grid.circle σ π n (fun _ => S.coeff) S.β =
      ∑ t ∈ range (Fintype.card (Option B)+1),
        ∑ I ∈ univ.filter (fun I : Finset (Option B) => I.card=t ∧ send π I=I),
          (-1:ℂ_[p])^t * blend S.scalar π I
            (fun a : Darts (p^n) I => paired hp σ S n π t a.val) := by
  rw [Grid.circle,independent hp σ h]
  have he : Grid.ratio σ π p n *
      (∑ z, ∑ I : Fiber.ColumnLayer π (p^n) (Grid.digits z),
        Fiber.columnWeight π S.scalar I * loop hp σ S S n π I.val.card z) =
      ∑ z, ∑ I : Fiber.ColumnLayer π (p^n) (Grid.digits z),
        Fiber.columnWeight π S.scalar I * paired hp σ S n π I.val.card z := by
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun z _ => sum_congr rfl fun I _ => mul_left_comm _ _ _
  rw [he]
  have hc := change_order π (p^n) S.scalar (fun I => paired hp σ S n π I.card)
  refine Eq.trans ?_ (hc.trans ?_)
  · congr! 6 <;> first | rfl | exact Subsingleton.elim _ _
  rw [by_degree]
  apply sum_congr rfl
  intro t _
  refine sum_congr ?_ ?_
  · ext I
    simp
  intro I hI
  rw [(mem_filter.mp hI).2.1]
  all_goals congr! 5 <;> first | rfl | exact Subsingleton.elim _ _

end GpFruit.Stage
end
end

end
end
