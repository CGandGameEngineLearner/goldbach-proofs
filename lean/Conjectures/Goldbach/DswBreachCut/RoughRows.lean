import Conjectures.Goldbach.DswBreachCut.CompositeProgression

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Fourth
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open Filter UniqueFactorizationMonoid
open Conjectures.Goldbach.DswProp26Bridge
open FruitG1.Balanced
variable {T : F[X]} {η κ : ℝ} {ds : Multiset ℕ} {S : Finset (M F z)}


/- Fourth moment of CGandGameEngineLearner, with the Balanced reduction
   by xiao-qiu-qiu generalized to arbitrary degree types. -/
def den (F : Type) [Field F] [Fintype F] (Y : ℕ) (ds : Multiset ℕ) : Finset F[X] :=
  (dswM F Y).filter fun A =>
    Squarefree A ∧ (normalizedFactors A).map natDegree = ds

def row (ψ : AddChar F ℂ) (Y H d : ℕ) (ds : Multiset ℕ) (f : F[X] → ℂ) (slope : F) (u Q w : F[X]) : ℂ :=
  ∑ A ∈ den F Y ds, ∑ x ∈ inverses d Q A, ∑ t ∈ (dswV F H).erase 0,
    ((normalizedFactors A).map f).prod * ψ (slope*t.coeff (H-1)) *
      phase ψ Q (w*t*x) * phase ψ A (X^(Y-H)*u*t)

def Moment (ψ : AddChar F ℂ) (n : ℕ) (κ ε : ℝ) : Prop :=
  ∀ Y H d : ℕ, 1 ≤ H → H ≤ Y → Y ≤ n → 1 ≤ d → ∀ ds : Multiset ℕ, (∀ y ∈ ds, κ*n < (y:ℝ)) →
    ∀ (f : F[X] → ℂ) (slope : F), (∀ P, ‖f P‖ ≤ 1) →
    (∑ t ∈ dswV F 0, ∑ Q ∈ dswM F d, ∑ w ∈ units d Q,
      ‖row ψ Y H d ds f slope t Q w‖^4) / (Fintype.card F:ℝ)^(4*(Y+H)+d+0) ≤
      (Fintype.card F:ℝ)^(ε*n-HighCorner.weight Y H d)

theorem moment_of (hκ : 0 < κ) (hκ' : κ < 1/10) (ho : Odd (Fintype.card F))
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Moment ψ n κ ε := by
  have input : Input := Conjectures.Goldbach.DswStepRoughFourthMoment
  have hex : ∃ x, ψ x ≠ 1 := by
    by_contra! hall
    apply hψ
    ext x
    exact hall x
  obtain ⟨N, hN⟩ := input F ψ (fun x y => ψ.map_add_eq_mul x y)
    (norm_addChar_eq_one ψ) hex ho κ ε hκ hκ' hε
  filter_upwards [eventually_ge_atTop N] with n hn
  intro Y H d hH hHY hY hd ds hrough f slope hf
  have hb : ∀ x : F, ‖ψ (slope*x)‖ ≤ 1 := fun x => (norm_addChar_eq_one ψ _).le
  have h := hN n hn Y H d 0 hH hHY hY hd ds hrough f (fun x => ψ (slope*x)) hf hb
  simp only [Nat.cast_zero, add_zero] at h
  exact h


lemma inner_row (ψ : AddChar F ℂ) (H Y : ℕ) (slope : F)
    {Q : F[X]} (hm : Q.Monic) (hd : Q.natDegree = d)
    (w A : F[X]) (b : ℂ) :
    (∑ x ∈ inverses d Q A, ∑ t ∈ (dswV F H).erase 0,
      b * ψ (slope*t.coeff (H-1)) * phase ψ Q (w*t*x) * phase ψ A (X^(Y-H)*0*t)) =
      b * opposite ψ H slope Q w A := by
  by_cases hc : IsCoprime A Q
  · rw [inverses_eq hm hd hc,sum_singleton,opposite,ite_eq_left hc,mul_sum]
    rw [sum_freq]
    refine sum_congr rfl fun t _ => ?_
    have hz : phase ψ A (X^(Y-H)*0*t.val) = 1 := by
      simp [phase,ψ.map_zero_eq_one]
    have he : phase ψ Q (w*t.val*(Polynomial.modByMonic (polyModInv Q A) Q)) =
        residueChar F ψ Q (w*t.val*polyModInv Q A) := by
      rw [phase_eq ψ hm]
      apply OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ hm
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (dvd_modByMonic_sub _ _) _
    rw [hz,he,mul_one,mul_assoc]
  · have he : inverses d Q A = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun x hx => hc (coprime_of_one (mem_filter.mp hx).2)
    rw [he,sum_empty,opposite,ite_eq_right hc,mul_zero]


def centered (d H : ℕ) (Q h R U : F[X]) : ℂ :=
  (Fintype.card F:ℂ)^H *
    (∑ J : M F d, if Q ∣ R*U*J.val-h then (1:ℂ) else 0) -
    if IsCoprime (R*U) Q then (1:ℂ) else 0

lemma centered_eq (hH : 0 < H) (hψ : ψ ≠ 1) {Q R : F[X]} (hq : Q.Monic)
    (hd : Q.natDegree = d+H) (hh : IsCoprime h Q) (hr : IsCoprime R Q) (U : F[X]) :
    centered d H Q h R U = opposite ψ H (-1) Q (h*polyModInv Q R) U := by
  rw [centered,column_complete hH hψ hq hd hh,add_sub_cancel_left,column,opposite,
    IsCoprime.mul_left_iff,and_iff_right hr]
  split
  · rename_i hu
    refine sum_congr rfl fun t _ => ?_
    rw [neg_one_mul]
    congr 1
    have hs := split_inverse (G := 1) hr hu (by rw [one_mul];exact hr.mul_left hu)
    rw [one_mul] at hs
    apply OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ hq
    rw [show h*polyModInv Q R*t.val*polyModInv Q U =
      h*t.val*(polyModInv Q R*polyModInv Q U) by ring,← mul_sub]
    exact dvd_mul_of_dvd_right hs _
  · rfl

def discrepancy (Y d H : ℕ) (ds : Multiset ℕ) (f : F[X] → ℂ) (Q h R : F[X]) :=
  ∑ U ∈ den F Y ds, ((normalizedFactors U).map f).prod * centered d H Q h R U

lemma row_eq (hH : 0 < H) (hψ : ψ ≠ 1) (ht : T.Monic)
    (hd : T.natDegree+c = d+H)
    {i : M F c × M F z} (hi : i ∈ samples c S W T (-h) 1)
    (Y : ℕ) (ds : Multiset ℕ) (f : F[X] → ℂ) :
    discrepancy Y d H ds f (T*i.1.val) h (i.2.val*W) =
      row ψ Y H (d+H) ds f (-1) 0 (modulus T 1 i) (residue W T (-h) 1 i) := by
  obtain ⟨_,_,_,_,hc,hr,_⟩ := sample_data ht hi
  simp only [modulus,EuclideanDomain.div_one,one_mul,IsCoprime.neg_left_iff] at hc hr
  have hm := ht.mul i.1.property.1
  have he : (T*i.1.val).natDegree = d+H := by
    rw [ht.natDegree_mul i.1.property.1,i.1.property.2,hd]
  unfold discrepancy row
  refine sum_congr rfl fun U _ => ?_
  simp only [residue,modulus,EuclideanDomain.div_one,neg_neg]
  rw [inner_row ψ H Y (-1) hm he,opposite_mod ψ H (-1) hm,
    centered_eq hH hψ hm he hc hr]

end DswBreach.Fourth
