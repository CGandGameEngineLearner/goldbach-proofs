import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Matching
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Large
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxCycles

namespace SFP
noncomputable section
open Filter Topology Finset Polynomial SurfaceCore SurfaceCore.Cfg Chart
namespace Frame
variable (A : Frame)

def familyZ : (A.I → ℤ) →+* A.R where
  toFun := A.zz
  map_one' := A.iZ.map_one
  map_zero' := A.iZ.map_zero
  map_mul' x y := A.iZ.map_mul (A.z x) (A.z y)
  map_add' x y := A.iZ.map_add (A.z x) (A.z y)
lemma family_const (c : ℤ) : A.familyZ (fun _ => c) = (c:A.R) := by
  change A.iZ (A.z (fun _ => c)) = _
  rw [← A.zcast,map_intCast]

def Along (p : A.I → ℤ[X]) (P : A.R[X]) :=
  ∀ t : A.I → ℤ, P.eval (A.zz t) = A.familyZ (fun i => (p i).eval (t i))

lemma base_along (p : ℤ[X]) : A.Along (fun _ => p) (baseP A.R p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro t;rw [map_add,eval_add,hp,hq,← map_add]
    congr 1;funext i;exact (eval_add).symm
  | monomial n c =>
    intro t
    change ((monomial n c).map (Int.castRingHom A.R)).eval (A.zz t) = _
    simp only [Polynomial.map_monomial,eval_monomial,Int.coe_castRingHom]
    rw [← A.family_const]
    change _ * (A.familyZ t)^n = _
    rw [← map_pow,← map_mul];rfl

lemma family_sum {D : Type*} (s : Finset D) (p : A.I → D → ℤ) :
    A.familyZ (fun i => ∑ j ∈ s, p i j) = ∑ j ∈ s, A.familyZ (fun i => p i j) := by
  rw [← map_sum];congr 1;funext i;rw [Finset.sum_apply]

lemma along_poly {p : A.I → ℤ[X]} {D : ℕ} (hp : ∀ i, (p i).natDegree ≤ D) :
    A.Along p (∑ d ∈ range (D+1), C (A.familyZ (fun i => (p i).coeff d)) * X^d) := by
  intro t
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  have h (i : A.I) := eval_eq_sum_range' (p:=p i) (n:=D+1) (by have := hp i;omega) (t i)
  simp only [h,A.family_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  change _ * (A.familyZ t)^d = _
  rw [← map_pow,← map_mul];rfl

lemma family_ext {p q : A.R[X]} (h : ∀ t : A.I → ℤ, p.eval (A.zz t) = q.eval (A.zz t)) : p=q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Function.Injective (fun z : ℤ => (z:A.R)) := Int.cast_injective
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨c,rfl⟩
  change p.eval (c:A.R) = q.eval _
  rw [← A.family_const c]
  exact h _

lemma along_dvd {p q : A.I → ℤ[X]} {P Q : A.R[X]} {D : ℕ}
    (hp : A.Along p P) (hq : A.Along q Q)
    (hd : ∀ i, (p i).natDegree ≤ D) (he : ∀ i, (q i).natDegree ≤ D)
    (F : ℤ[X]) (hf : F ≠ 0) (h : ∀ i, F ∣ p i-q i) : baseP A.R F ∣ P-Q := by
  choose u hu using h
  have hdu (i) : (u i).natDegree ≤ D := by
    by_cases hz : u i = 0
    · simp [hz]
    have hw := (natDegree_sub_le (p i) (q i)).trans (max_le (hd i) (he i))
    rw [hu,natDegree_mul hf hz] at hw;omega
  refine ⟨∑ d ∈ range (D+1), C (A.familyZ (fun i => (u i).coeff d)) * X^d,A.family_ext ?_⟩
  intro t
  rw [eval_sub,hp,hq,eval_mul,A.base_along,A.along_poly hdu,← map_mul,← map_sub]
  congr 1
  funext i
  simpa only [Pi.sub_apply,Pi.mul_apply,eval_sub,eval_mul] using congrArg (eval (t i)) (hu i)

def boundedWord (w : A.I → List (Fin 3)) :=
  ∃ k : ℕ, ∀ᶠ i in A.U.toFilter, ((w i).length:ℤ) ≤ A.N i ^ k

lemma b_word {w : A.I → List (Fin 3)} (hw : A.boundedWord w) :
    A.B (A.z (fun i => ((w i).length:ℤ))) := by
  obtain ⟨k,hk⟩ := hw
  have h0 : 0 ≤ A.z (fun i => ((w i).length:ℤ)) := by
    exact Germ.coe_le.mpr (Eventually.of_forall fun i => Int.natCast_nonneg _)
  refine ⟨k,?_⟩
  rw [abs_of_nonneg h0]
  exact Germ.coe_le.mpr hk

lemma b_mono {f g : A.I → ℤ} (h : ∀ i, |f i| ≤ g i) (hg : A.B (A.z g)) : A.B (A.z f) := by
  obtain ⟨k,hk⟩ := hg
  have hh := (le_abs_self (A.z g)).trans hk
  refine ⟨k,abs_le.mpr ⟨neg_le.mp ?_,?_⟩⟩
  · exact le_trans (show A.z (fun i => -f i) ≤ A.z g from
      Germ.coe_le.mpr (Eventually.of_forall fun i => (neg_le_abs _).trans (h i))) hh
  exact le_trans (show A.z f ≤ A.z g from
    Germ.coe_le.mpr (Eventually.of_forall fun i => (le_abs_self _).trans (h i))) hh

def smallInt (x : A.I → ℤ) (hx : A.B (A.z x)) : A.K := ⟨A.inc (A.z x),A.fi true _ (fun _ => hx)⟩

lemma smallInt_map (x : A.I → ℤ) (hx : A.B (A.z x)) :
    algebraMap A.K A.R (A.smallInt x hx) = A.familyZ x := rfl

abbrev embedP : A.K[X] →+* A.R[X] := (aeval (X:A.R[X]) : A.K[X] →ₐ[A.K] A.R[X]).toRingHom

lemma embedP_map (p : A.K[X]) : A.embedP p = p.map (algebraMap A.K A.R) := by
  change aeval (X:A.R[X]) p = _
  rw [← aeval_map_algebraMap A.R,aeval_X_left_apply]

lemma embedP_base (p : ℤ[X]) : A.embedP (baseP A.K p) = baseP A.R p := by
  rw [A.embedP_map]
  change (p.map (Int.castRingHom A.K)).map _ = p.map (Int.castRingHom A.R)
  rw [Polynomial.map_map]
  congr 1

lemma along_polyK {p : A.I → ℤ[X]} {D : ℕ} (hp : ∀ i, (p i).natDegree ≤ D)
    (hb : ∀ d, A.B (A.z (fun i => (p i).coeff d))) :
    ∃ P : A.K[X], A.Along p (A.embedP P) := by
  refine ⟨∑ d ∈ range (D+1), C (A.smallInt _ (hb d)) * X^d,?_⟩
  rw [A.embedP_map]
  simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_C,A.smallInt_map]
  exact A.along_poly hp

end Frame

end
end SFP
