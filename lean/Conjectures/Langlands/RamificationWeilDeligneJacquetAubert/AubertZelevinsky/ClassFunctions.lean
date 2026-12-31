
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.AubertZelevinsky.Transversals
import Mathlib.LinearAlgebra.StdBasis

/-! The integral class-function lattice. Its permutation basis is indexed
by the actual conjugacy classes of the finite parabolic. Induction of the
constant function counts fixed points on the parabolic coset space. -/

noncomputable section

namespace LFInfra.AubertZelevinsky

namespace Characters
open Finset
open scoped Classical
variable {S W : Type*} [Group W] (A : Weyl S W)
variable {I J L : Finset S} {x y t : W}

abbrev K (I : Finset S) := ConjClasses (A.par I) → ℤ

def rep (I : Finset S) (c : ConjClasses (A.par I)) : W := (ConjClasses.exists_rep c).choose

def ev (I : Finset S) (t : W) : K A I →ₗ[ℤ] ℤ :=
  if h : t ∈ A.par I then LinearMap.proj (ConjClasses.mk (⟨t,h⟩ : A.par I)) else 0

lemma inside (ht : t ∈ A.par I) (f : K A I) :
    ev A I t f = f (ConjClasses.mk (⟨t,ht⟩ : A.par I)) := by simp [ev,ht]

lemma outside (ht : t ∉ A.par I) (f : K A I) : ev A I t f = 0 := by simp [ev,ht]

lemma ext {f g : K A I} (h : ∀ t ∈ A.par I, ev A I t f = ev A I t g) : f = g := by
  funext c
  obtain ⟨⟨t,ht⟩,rfl⟩ := ConjClasses.mk_surjective c
  simpa only [inside A ht] using h t ht

/-- Pull back along conjugation. -/
def pull (x t : W) := x⁻¹*t*x

lemma chain (x y t : W) : pull y (pull x t) = pull (x*y) t := by
  simp only [pull, mul_inv_rev, mul_assoc]

@[simp] lemma pull_one (t : W) : pull 1 t = t := by simp [pull]

lemma closed (hx : x ∈ A.par I) : pull x t ∈ A.par I ↔ t ∈ A.par I := by
  rw [pull, (A.par I).mul_mem_cancel_right hx, (A.par I).mul_mem_cancel_left ((A.par I).inv_mem hx)]

lemma invariant (hx : x ∈ A.par I) (f : K A I) (t : W) :
    ev A I (pull x t) f = ev A I t f := by
  by_cases ht : t ∈ A.par I
  · rw [inside A ((closed A hx).mpr ht), inside A ht]
    apply congrArg f
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    refine isConj_iff.mpr ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    change x * (x⁻¹*t*x) * x⁻¹ = t
    simp [mul_assoc]
  rw [outside A ht, outside A (mt (closed A hx).mp ht)]

lemma representative (ht : t ∈ A.par I) :
    ∃ x ∈ A.par I, rep A I (ConjClasses.mk (⟨t,ht⟩ : A.par I)) = pull x t := by
  let c := ConjClasses.mk (⟨t,ht⟩ : A.par I)
  obtain ⟨x,hx⟩ := isConj_iff.mp
    (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.exists_rep c).choose_spec)
  refine ⟨x,x.property,?_⟩
  have he : (x : W) * rep A I c * (x : W)⁻¹ = t := congrArg Subtype.val hx
  change rep A I c = pull (x : W) t
  unfold pull
  conv_rhs => rw [← he]
  simp [mul_assoc]

def tr (x : W) (I J : Finset S) : K A I →ₗ[ℤ] K A J :=
  LinearMap.pi fun c => ev A I (pull x (rep A J c))

def res (I J : Finset S) : K A J →ₗ[ℤ] K A I := tr A 1 J I

lemma ev_res (sub : I ⊆ J) (ht : t ∈ A.par I) (f : K A J) :
    ev A I t (res A I J f) = ev A J t f := by
  rw [inside A ht]
  obtain ⟨x,hx,e⟩ := representative A ht
  change ev A J (pull 1 (rep A I _)) f = _
  rw [pull_one,e,invariant A (A.par_mono sub hx)]

lemma pull_mem (h : A.Sends x I J) : pull x t ∈ A.par I ↔ t ∈ A.par J := by
  constructor
  · intro ht
    simpa [pull,mul_assoc] using A.sends_par h ht
  intro ht
  simpa [pull,mul_assoc] using A.sends_par (A.sends_symm h) ht

lemma ev_tr (h : A.Sends x I J) (f : K A I) (t : W) :
    ev A J t (tr A x I J f) = ev A I (pull x t) f := by
  by_cases ht : t ∈ A.par J
  · rw [inside A ht]
    obtain ⟨y,hy,e⟩ := representative A ht
    change ev A I (pull x (rep A J _)) f = _
    rw [e, chain, show y*x = x * pull x y by simp [pull, mul_assoc], ← chain,
      invariant A ((pull_mem A h).mpr hy)]
  rw [outside A ht, outside A (mt (pull_mem A h).mp ht)]

variable [Fintype W]

def ind (I J : Finset S) : K A I →ₗ[ℤ] K A J :=
  ∑ x ∈ A.transv J I, tr A x I J

lemma scale (sub : I ⊆ J) (f : K A I) (t : W) :
    (A.carrier I).card * (∑ x ∈ A.transv J I, ev A I (pull x t) f) =
      ∑ x ∈ A.carrier J, ev A I (pull x t) f :=
  A.scaled_sum sub _ fun _ _ ha => by rw [← chain, invariant A ha]

lemma ev_ind (sub : I ⊆ J) (f : K A I) (t : W) :
    ev A J t (ind A I J f) = ∑ x ∈ A.transv J I, ev A I (pull x t) f := by
  by_cases ht : t ∈ A.par J
  · rw [inside A ht, ind, LinearMap.sum_apply, Finset.sum_apply]
    obtain ⟨y,hy,e⟩ := representative A ht
    change (∑ x ∈ A.transv J I, ev A I (pull x (rep A J _)) f) = _
    rw [e]
    apply mul_left_cancel₀ (A.nonzero I)
    rw [scale A sub,scale A sub]
    refine sum_bij' (fun x _ => y*x) (fun x _ => y⁻¹*x) ?_ ?_
      (fun _ _ => inv_mul_cancel_left _ _) (fun _ _ => mul_inv_cancel_left _ _) ?_
    · exact fun _ hx => A.mem_carrier.mpr ((A.par J).mul_mem hy (A.mem_carrier.mp hx))
    · exact fun _ hx => A.mem_carrier.mpr
        ((A.par J).mul_mem ((A.par J).inv_mem hy) (A.mem_carrier.mp hx))
    · intro x _
      rw [chain]
  rw [outside A ht]
  symm
  exact sum_eq_zero fun _ hx => outside A
    (fun h => ht ((closed A (A.mem_transv.mp hx).1).mp (A.par_mono sub h))) f

lemma ind_trivial (sub : I ⊆ J) (t : W) :
    ev A J t (ind A I J (fun _ => 1)) =
      ((A.transv J I).filter (fun x => pull x t ∈ A.par I)).card := by
  rw [ev_ind A sub, ← sum_boole]
  exact sum_congr rfl fun x _ => by
    by_cases h : pull x t ∈ A.par I
    · simp [inside A h,h]
    simp [outside A h,h]

def basis (I : Finset S) : Module.Basis (ConjClasses (A.par I)) ℤ (K A I) :=
  letI : Finite (ConjClasses (A.par I)) := Finite.of_surjective _ ConjClasses.mk_surjective
  Pi.basisFun ℤ _

end Characters
end LFInfra.AubertZelevinsky
