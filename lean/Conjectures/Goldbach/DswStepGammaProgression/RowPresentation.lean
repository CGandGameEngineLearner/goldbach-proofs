import Conjectures.Goldbach.DswStepGammaProgression.GPGenerators
import Conjectures.Goldbach.DswStepGammaProgression.GPTensor
import Conjectures.Goldbach.DswStepGammaProgression.GPTheta
import Conjectures.Goldbach.DswStepGammaProgression.GPSpectral
import Conjectures.Goldbach.DswStepGammaProgression.GPSingleRow
import Conjectures.Goldbach.DswStepGammaProgression.GPCartier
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

