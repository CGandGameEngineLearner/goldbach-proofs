
import Mathlib.RepresentationTheory.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Module.LinearMap.Star



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

namespace Theta
open MeasureTheory
open scoped Classical
variable {A B D V Y : Type} [Group A] [Group B] [Group D] [AddCommGroup V] [Module ℂ V]
  [MeasurableSpace Y]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Evaluation on a measured source quotient for an ambient representation restricted along j. -/
structure Kernel (j : A × B →* D) (ρ : Representation ℂ D V) (μ : Measure Y) where
  ev : Y → V →ₗ[ℂ] ℂ
  shift : A → Y ≃ᵐ Y
  comp : ∀ a b x, shift (a*b) x = shift b (shift a x)
  inverse : ∀ a, (shift a⁻¹).symm = shift a
  pres : ∀ a, MeasurePreserving (shift a) μ μ
  cov : ∀ a x w, ev x (ρ (j (a,1)) w) = ev (shift a x) w
variable {j : A × B →* D} {ρ : Representation ℂ D V} {μ : Measure Y}
  (d : Kernel j ρ μ) (f : Y → ℂ)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def κ (w : V) (y : B) (x : Y) := d.ev x (ρ (j (1,y)) w)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def lift (w : V) (y : B) := ∫ x, f x * κ d w y x ∂μ
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
structure Converges : Prop where
  base : ∀ w y, Integrable (fun x => f x * κ d w y x) μ
  shift : ∀ a w y, Integrable (fun x => f (d.shift a x) * κ d w y x) μ
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def contraction (h : Converges d f) (y : B) : V →ₗ[ℂ] ℂ where
  toFun w := lift d f w y
  map_add' u v := by
    simp only [lift,κ,map_add,mul_add]
    exact integral_add (h.base u y) (h.base v y)
  map_smul' c u := by simp [lift,κ,mul_left_comm (f _),integral_const_mul]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem right (w : V) (y b : B) : lift d f (ρ (j (1,b)) w) y = lift d f w (y*b) := by
  have e : j (1,y*b) = j (1,y)*j (1,b) := by rw [← map_mul]; simp
  simp only [lift,κ,e,map_mul,mul_apply_eq_comp]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem left (w : V) (y : B) (a : A) : lift d f (ρ (j (a,1)) w) y =
    ∫ x, f ((d.shift a).symm x) * κ d w y x ∂μ := by
  have e : j (1,y)*j (a,1) = j (a,1)*j (1,y) := by rw [← map_mul,← map_mul]; simp
  rw [← (d.pres a).integral_comp' (fun x => f ((d.shift a).symm x) * κ d w y x)]
  simp only [lift,κ,MeasurableEquiv.symm_apply_apply,← d.cov,← mul_apply_eq_comp,
    ← map_mul ρ,e]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem invariant (w : V) (Γ : Subgroup B)
    (inv : ∀ γ ∈ Γ, ∀ x v, d.ev x (ρ (j (1,γ)) v) = d.ev x v) :
    ∀ γ ∈ Γ, ∀ y, lift d f w (γ*y) = lift d f w y := by
  intro γ hγ y
  have e : j (1,γ*y) = j (1,γ)*j (1,y) := by rw [← map_mul]; simp
  simp only [lift,κ,e,map_mul,mul_apply_eq_comp,inv γ hγ]
variable {Q : Type} [Group Q]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- A finite linear combination of translates indexed by left cosets. -/
structure CosetSum {P : Type} [Group P] (L : Subgroup P) where
  val : (P ⧸ L) →₀ ℂ

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def CosetSum.sum {P W : Type} [Group P] {L : Subgroup P}
    [AddCommMonoid W] [Module ℂ W] (T : CosetSum L) (F : P → W) : W :=
  T.val.sum fun g c => c • F g.out

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def Correspond (σ : Representation ℂ D V) (e : A × B →* D) (ι : Q →* A) (K : Subgroup Q)
    {P : Type} [Group P] {L : Subgroup P} (w : V) (u : P → B)
    (T : CosetSum L) (S : CosetSum K) :=
  ∀ l : V →ₗ[ℂ] ℂ, (∀ k ∈ K, ∀ v, l (σ (e (ι k,1)) v) = l v) →
      l (T.sum (fun b => σ (e (1,u b)) w)) = l (S.sum (fun a => σ (e ((ι a)⁻¹,1)) w))
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- One finite Gram sum for the averaged difference suffices for all invariant functionals. -/
theorem gram {P I Z : Type} [Group P] [Fintype I] [Fintype Z] [Nonempty Z]
    {ι : Q →* A} {K : Subgroup Q} {L : Subgroup P} (w : V) (u : P → B)
    (T : CosetSum L) (S : CosetSum K) (k : Z → K) (x : I → D) (c : I → ℂ)
    (flat : ∀ F : D → V, T.sum (fun b => F (j (1,u b))) - S.sum (fun a => F (j ((ι a)⁻¹,1))) = ∑ i, c i • F (x i))
    (M : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) (pos : ∀ z, M z z = 0 → z = 0)
    (φ : D → ℂ) (coef : ∀ a b, M (ρ a w) (ρ b w) = φ (a⁻¹*b))
    (zero : let y := fun a : Z × I => j (ι (k a.1),1) * x a.2
            ∑ b : Z × I, c b.2 * ∑ a : Z × I, (starRingEnd ℂ) (c a.2) * φ ((y a)⁻¹*y b) = 0) :
    Correspond ρ j ι K w u T S := by
  let y := fun a : Z × I => j (ι (k a.1),1) * x a.2
  have s : ∑ a : Z × I, c a.2 • ρ (y a) w = 0 := by
    apply pos
    simp only [map_sum,LinearMap.sum_apply,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,coef]
    exact zero
  intro l h
  rw [← sub_eq_zero,← map_sub,flat (fun g => ρ g w)]
  rw [Fintype.sum_prod_type] at s
  have a := congrArg l s
  simp only [map_sum,map_smul,y,map_mul,mul_apply_eq_comp,h _ (k _).property,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,map_zero] at a
  simp only [map_sum,map_smul]
  exact (mul_eq_zero.mp a).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Use inverse representatives in K-coinvariants even for nonnormal K. -/
def Match (ι : Q →* A) (K : Subgroup Q) {P : Type} [Group P] {L : Subgroup P} (w : V) (u : P → B)
    (T : CosetSum L) (c : ℂ) :=
  (∀ k ∈ K, ρ (j (ι k,1)) w = w) ∧ (∀ k ∈ K, ∀ x, f (d.shift (ι k) x) = f x) ∧
  ∃ S : CosetSum K,
    Correspond ρ j ι K w u T S ∧
    ∀ x, S.sum (fun a => f (d.shift (ι a) x)) = c * f x
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem transfer {ι : Q →* A} {K : Subgroup Q} {P : Type} [Group P] {L : Subgroup P} {w : V} {u : P → B}
    {T : CosetSum L} {c : ℂ} (h : Converges d f) (m : Match d f ι K w u T c) (y : B) :
    T.sum (fun b => lift d f w (y*u b)) = c * lift d f w y := by
  obtain ⟨_,fixed,S,eq,src⟩ := m
  have a := eq (contraction d f h y) (by
    intro k hk v
    change lift d f _ y = lift d f v y
    have g : (d.shift (ι k)).symm = d.shift (ι k⁻¹) := by simpa using d.inverse (ι k)⁻¹
    rw [left,g]; simp only [fixed _ (K.inv_mem hk),lift])
  simp only [CosetSum.sum,Finsupp.sum,map_sum,map_smul,smul_eq_mul] at a
  simp only [show ∀ z, contraction d f h y z = lift d f z y from fun _ => rfl,right,left,d.inverse] at a
  refine a.trans ?_; simp only [lift,← integral_const_mul]
  rw [← integral_finsetSum S.val.support (fun i _ => (h.shift (ι i.out) w y).const_mul (S.val i))]
  apply integral_congr_ae; filter_upwards with x
  simp only [← mul_assoc,← Finset.sum_mul]
  exact congrArg (· * κ d w y x) (src x)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem inverse_representatives (ι : Q →* A) (K : Subgroup Q) (a b : Q)
    (same : (a : Q ⧸ K) = b) (l : V →ₗ[ℂ] ℂ)
    (fixed : ∀ k ∈ K, ∀ v, l (ρ (j (ι k,1)) v) = l v) (w : V) :
    l (ρ (j ((ι a)⁻¹,1)) w) = l (ρ (j ((ι b)⁻¹,1)) w) := by
  have k := QuotientGroup.eq.mp same
  have e : j ((ι b)⁻¹,1) = j (ι ((a⁻¹*b)⁻¹),1) * j ((ι a)⁻¹,1) := by
    rw [← map_mul]; simp [DivisionMonoid.mul_inv_rev,mul_assoc]
  rw [e,map_mul,mul_apply_eq_comp,fixed _ (K.inv_mem k)]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Unfold the Fourier–Jacobi test before contracting with the source.
N is a measured unipotent quotient. ψ includes the oscillator coefficient. -/
theorem period {N : Type} [MeasurableSpace N] (ν : Measure N) [SigmaFinite ν] [SigmaFinite μ]
    (w : V) (n : N → B) (ψ : N → ℂ)
    (hi : Integrable (fun p : N × Y => ψ p.1 * (f p.2 * κ d w (n p.1) p.2)) (ν.prod μ)) :
    (∫ t, ψ t * lift d f w (n t) ∂ν) =
      ∫ x, f x * (∫ t, ψ t * κ d w (n t) x ∂ν) ∂μ := by
  simp only [lift,← integral_const_mul]
  rw [integral_integral_swap hi]
  simp only [mul_left_comm (f _)]
variable {N : Type} [MeasurableSpace N] (ν : Measure N)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
structure Jacobi where
  n : N → B
  ψ : N → ℂ
  translate : N ≃ᵐ N
  invariant : MeasurePreserving translate ν ν
  χ : ℂˣ
  nontrivial : χ ≠ 1
  phase : ∀ t, ψ (translate t) = χ.val * ψ t
variable (J : Jacobi (B := B) ν)
omit [Group B] in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem kill (k : N → ℂ) (h : ∀ t, k (J.translate t) = k t) :
    (∫ t, J.ψ t * k t ∂ν) = 0 := by
  have z := J.invariant.integral_comp' (fun t => J.ψ t * k t)
  simp only [J.phase,h,mul_assoc,integral_const_mul] at z
  exact (mul_eq_zero.mp (show (J.χ.val-1) * _ = 0 from by
    rw [sub_mul,one_mul,sub_eq_zero]; exact z)).resolve_left
      (sub_ne_zero.mpr (fun p => J.nontrivial (Units.ext p)))
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem nonzero [SigmaFinite μ] [SigmaFinite ν] (w : V) (main : Y → N → ℂ)
    (hi : Integrable (fun p : N × Y => J.ψ p.1 * (f p.2 * κ d w (J.n p.1) p.2)) (ν.prod μ))
    (hm : ∀ x, Integrable (fun t => J.ψ t * main x t) ν)
    (rest : ∀ x, ∃ k : N → ℂ, Integrable (fun t => J.ψ t * k t) ν ∧
      (∀ t, k (J.translate t) = k t) ∧ ∀ t, κ d w (J.n t) x = main x t + k t)
    (live : (∫ x, f x * (∫ t, J.ψ t * main x t ∂ν) ∂μ) ≠ 0) : lift d f w ≠ 0 := by
  intro z; have e := period d f ν w J.n J.ψ hi
  have cut (x) : (∫ t, J.ψ t * κ d w (J.n t) x ∂ν) = ∫ t, J.ψ t * main x t ∂ν := by
    obtain ⟨k,hk,h,u⟩ := rest x
    simp only [u,mul_add]
    rw [integral_add (hm x) hk,kill ν J k h,add_zero]
  simp only [z,Pi.zero_apply,mul_zero,integral_zero,cut] at e
  exact live e.symm
end Theta

end LFInfra.ParabolicEisensteinTheta
end
