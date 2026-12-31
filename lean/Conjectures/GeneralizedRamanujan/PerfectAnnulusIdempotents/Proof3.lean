import Conjectures.GeneralizedRamanujan.PerfectAnnulusIdempotents.Proof2

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]

open BoundedContinuousFunction
structure Param (Y K : Type) [TopologicalSpace Y] [NormedField K] where
  a : ℝ
  b : ℝ
  positive : 0 < a
  ordered : a ≤ b
  left : ∃ t : K, ‖t‖ = a
  right : ∃ t : K, ‖t‖ = b
  t : Y → K
  cont : Continuous t
  range : Set.range t = region K a b

namespace Param
variable {Y : Type} [TopologicalSpace Y] (P : Param Y K)

theorem bounds (y : Y) : ‖P.t y‖ ∈ Set.Icc P.a P.b := by
  change P.t y ∈ region K P.a P.b
  rw [← P.range]
  exact Set.mem_range_self y

theorem ne (y : Y) : P.t y ≠ 0 := norm_pos_iff.mp (P.positive.trans_le (P.bounds y).1)

def variableUnit : (BoundedContinuousFunction Y K)ˣ where
  val := ofNormedAddCommGroup P.t P.cont P.b (fun y => (P.bounds y).2)
  inv := ofNormedAddCommGroup (fun y => (P.t y)⁻¹) (P.cont.inv₀ P.ne) P.a⁻¹ (by
    intro y
    rw [norm_inv]
    exact one_div_le_one_div_of_le P.positive (P.bounds y).1 |> fun h => by simpa using h)
  val_inv := by
    ext y
    exact mul_inv_cancel₀ (P.ne y)
  inv_val := by
    ext y
    exact inv_mul_cancel₀ (P.ne y)

def polynomial : K[X] →+* BoundedContinuousFunction Y K :=
  (aeval P.variableUnit.val).toRingHom

theorem apply_polynomial (p : K[X]) (y : Y) : P.polynomial p y = p.eval (P.t y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,add_apply,hp,hq,eval_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X]
    change aeval P.variableUnit.val _ y = _
    rw [map_mul,map_pow,aeval_X,aeval_C,mul_apply,pow_apply,BoundedContinuousFunction.algebraMap_apply,smul_eq_mul,mul_one]
    rfl
end Param
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]
variable [IsUltrametricDist K]


open BoundedContinuousFunction
namespace Param
variable {Y : Type} [TopologicalSpace Y] (P : Param Y K)

omit [IsUltrametricDist K] in
theorem apply_laurent (p : K[X]) (n : ℕ) (y : Y) :
    (P.polynomial p * (P.variableUnit⁻¹).val ^ n) y = fraction p n (P.t y) := by
  rw [mul_apply,apply_polynomial,pow_apply,fraction,div_eq_mul_inv,← inv_pow]
  rfl

variable [IsAlgClosed K] (j : k →+* K)
include j in
theorem max_norm (p : K[X]) (n : ℕ) :
    ‖P.polynomial p * (P.variableUnit⁻¹).val ^ n‖ = boundary (NormedField.toAbsoluteValue K) P.a P.b p n := by
  obtain ⟨u,hu,he⟩ := lower j p n P.positive P.ordered P.left P.right
  rw [← P.range] at hu
  obtain ⟨y,rfl⟩ := hu
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (he ▸ norm_nonneg _)).mpr
    intro z
    rw [apply_laurent]
    exact upper P.positive p n (P.bounds z)
  · rw [← he,← apply_laurent]
    exact norm_coe_le_norm _ _

def chart (j : k →+* K) : Chart K (BoundedContinuousFunction Y K) where
  value := (NormedField.toAbsoluteValue K)
  ultrametric := IsUltrametricDist.isNonarchimedean_norm
  a := P.a
  b := P.b
  pos := P.positive
  ordered := P.ordered
  j := P.polynomial
  u := P.variableUnit
  coord := aeval_X _
  norm := P.max_norm j
end Param
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

open Polynomial
variable {K : Type} [Field K]
namespace Chart
variable (D : Chart K R)

theorem shift (p : K[X]) (n m : ℕ) : D.eval (p * X^m) (n+m) = D.eval p n := by
  unfold eval
  rw [map_mul,map_pow,D.coord,pow_add,mul_mul_mul_comm,← mul_pow,Units.mul_inv,one_pow,mul_one]

def finiteSums : Subring R := by
  refine Subring.mk (Subsemiring.mk (Submonoid.mk (Subsemigroup.mk
    {x | ∃ p n, D.eval p n = x} ?_) ⟨1,0,by simp [eval]⟩) ?_ ⟨0,0,by simp [eval]⟩) ?_
  · rintro x y ⟨p,n,rfl⟩ ⟨q,m,rfl⟩
    exact ⟨p*q,n+m,by rw [eval,eval,eval,map_mul,pow_add,mul_mul_mul_comm]⟩
  · rintro x y ⟨p,n,rfl⟩ ⟨q,m,rfl⟩
    refine ⟨p * X^m + q * X^n,n+m,?_⟩
    have h : D.eval (q * X^n) (n+m) = D.eval q m := by rw [add_comm,D.shift]
    rw [← D.shift p n m,← h]
    simp only [eval,map_add,add_mul]
  · rintro x ⟨p,n,rfl⟩
    exact ⟨-p,n,by simp [eval]⟩

def analytic := D.finiteSums.topologicalClosure

theorem mem_analytic (p : K[X]) (n : ℕ) : D.eval p n ∈ D.analytic :=
  subset_closure (show D.eval p n ∈ D.finiteSums from ⟨p,n,rfl⟩)

theorem closed : IsClosed (D.analytic : Set R) := isClosed_closure
end Chart
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
noncomputable section
open BoundedContinuousFunction
variable {Y K : Type} [TopologicalSpace Y] [NormedField K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

def raise (n : ℕ) : (Y →ᵇ K) →+* (Y →ᵇ K) where
  toFun f := f ^ p ^ n
  map_one' := one_pow _
  map_zero' := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  map_mul' _ _ := mul_pow _ _ _
  map_add' f g := by
    ext y
    simp only [pow_apply,add_apply,add_pow_expChar_pow]

variable (S : Subring (Y →ᵇ K))
def rootsAt (n : ℕ) := S.comap (raise p n)

theorem roots_mono : Monotone (rootsAt p S) := by
  intro m n h f hf
  change f ^ p ^ m ∈ S at hf
  change f ^ p ^ n ∈ S
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_mul]
  exact S.pow_mem hf _

def perfectClosure := (⨆ n, rootsAt p S n).topologicalClosure

theorem descends (hc : IsClosed (S : Set (Y →ᵇ K))) (e : Y →ᵇ K)
    (he : IsIdempotentElem e) (hm : e ∈ perfectClosure p S) : e ∈ S := by
  have closed (n : ℕ) : IsClosed (rootsAt p S n : Set (Y →ᵇ K)) :=
    hc.preimage (continuous_id.pow (p^n))
  change e ∈ closure ((⨆ n, rootsAt p S n : Subring (Y →ᵇ K)) : Set (Y →ᵇ K)) at hm
  rw [Subring.coe_iSup_of_directed (roots_mono p S).directed_le] at hm
  obtain ⟨n,hn⟩ := relative_descent _ closed e hm he
  change e ^ p ^ n ∈ S at hn
  obtain ⟨m,h⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  rwa [h,he.pow_succ_eq] at hn
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
noncomputable section
open BoundedContinuousFunction
variable {Y K : Type} [TopologicalSpace Y] [NormedField K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

variable [IsAlgClosed K]
def root (x : K) : K :=
  (IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos).choose

omit [CharP K p] in
theorem root_pow (x : K) : root p x ^ p = x :=
  (IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos).choose_spec

theorem root_dist (x y : K) : dist (root p x) (root p y) ^ p = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← norm_pow,sub_pow_expChar,root_pow,root_pow]

theorem root_cont : Continuous (root p : K → K) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε^p,pow_pos hε _,fun y h => ?_⟩
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le (Fact.out : p.Prime).ne_zero).mp
    (by rw [root_dist]; exact h)

def rootFunction (f : Y →ᵇ K) : Y →ᵇ K :=
  ofNormedAddCommGroup (fun y => root p (f y)) ((root_cont p).comp f.continuous)
    (max 1 ‖f‖) (by
      intro y
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (zero_le_one.trans (le_max_left _ _))
        (Fact.out : p.Prime).ne_zero).mp
      rw [← norm_pow,root_pow]
      exact (norm_coe_le_norm f y).trans ((le_max_right _ _).trans
        (le_self_pow₀ (le_max_left _ _) (Fact.out : p.Prime).ne_zero)))

theorem rootFunction_pow (f : Y →ᵇ K) : rootFunction p f ^ p = f := by
  ext y
  rw [pow_apply]
  exact root_pow p (f y)
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
noncomputable section
open BoundedContinuousFunction
variable {Y K : Type} [TopologicalSpace Y] [NormedField K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

variable [IsAlgClosed K] (S : Subring (Y →ᵇ K))

theorem root_close {f g : Y →ᵇ K} {ε : ℝ} (hε : 0 < ε) (h : dist f g < ε^p) :
    dist (rootFunction p f) (rootFunction p g) ≤ ε := by
  rw [dist_eq_norm] at h ⊢
  apply (BoundedContinuousFunction.norm_le hε.le).mpr
  intro y
  rw [sub_apply,← dist_eq_norm]
  apply (pow_le_pow_iff_left₀ dist_nonneg hε.le (Fact.out : p.Prime).ne_zero).mp
  change dist (root p (f y)) (root p (g y)) ^ p ≤ _
  rw [root_dist,dist_eq_norm,← sub_apply]
  exact (norm_coe_le_norm _ y).trans h.le

theorem root_mem (f : Y →ᵇ K) (hf : f ∈ perfectClosure p S) :
    rootFunction p f ∈ perfectClosure p S := by
  let U := (⨆ n, rootsAt p S n : Subring (Y →ᵇ K))
  change f ∈ closure (U : Set (Y →ᵇ K)) at hf
  change rootFunction p f ∈ closure (U : Set (Y →ᵇ K))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨g,hg,h⟩ := Metric.mem_closure_iff.mp hf ((ε/2)^p) (by positivity)
  refine ⟨rootFunction p g,?_,(root_close p (half_pos hε) h).trans_lt (half_lt_self hε)⟩
  obtain ⟨n,hn⟩ := (Subring.mem_iSup_of_directed (roots_mono p S).directed_le).mp hg
  apply (le_iSup (rootsAt p S) (n+1))
  change rootFunction p g ^ p ^ (n+1) ∈ S
  rw [pow_succ',pow_mul,rootFunction_pow]
  exact hn
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
noncomputable section
open BoundedContinuousFunction
variable {Y K : Type} [TopologicalSpace Y] [NormedField K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

variable (S : Subring (Y →ᵇ K))

theorem sub_perfect : S ≤ perfectClosure p S := by
  intro f hf
  have h : f ∈ rootsAt p S 0 := by
    change f ^ p ^ 0 ∈ S
    rwa [pow_zero,pow_one]
  exact Subring.le_topologicalClosure _ ((le_iSup (rootsAt p S) 0) h)

variable [IsAlgClosed K]

theorem take_root (f : Y →ᵇ K) (hf : f ^ p ∈ perfectClosure p S) :
    f ∈ perfectClosure p S := by
  have h : rootFunction p (f ^ p) = f := by
    ext y
    have hy := DFunLike.congr_fun (rootFunction_pow p (f ^ p)) y
    rw [pow_apply,pow_apply] at hy
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp
    rw [sub_pow_expChar,hy,sub_self]
  exact h ▸ root_mem p S (f ^ p) hf

theorem commute_closure :
    perfectClosure p S.topologicalClosure = perfectClosure p S := by
  have hcl : IsClosed (perfectClosure p S : Set (Y →ᵇ K)) :=
    Subring.isClosed_topologicalClosure _
  apply le_antisymm
  · refine Subring.topologicalClosure_minimal _ (iSup_le fun n f hf => ?_) hcl
    change f ^ p ^ n ∈ S.topologicalClosure at hf
    induction n generalizing f with
    | zero =>
      rw [pow_zero,pow_one] at hf
      exact Subring.topologicalClosure_minimal _ (sub_perfect p S) hcl hf
    | succ n ih =>
      rw [pow_succ',pow_mul] at hf
      exact take_root p S f (ih _ hf)
  apply Subring.topologicalClosure_mono
  exact iSup_mono fun n _ h => Subring.le_topologicalClosure S h
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
