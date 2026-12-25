import Conjectures.Goldbach.DswBreachCut.AffineCounts

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Affine
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open Filter UniqueFactorizationMonoid
open Conjectures.Goldbach.DswProp26Bridge
open Zone
variable {T : F[X]} {η κ : ℝ} {ds : Multiset ℕ} {S : Finset (M F z)}

variable {u v l E w : ℕ} {Q D : F[X]} {a : F}


def factor (f : F[X] → ℂ) (U : F[X]) := ((normalizedFactors U).map f).prod

def typed (Y : ℕ) (ds : Multiset ℕ) (f : F[X] → ℂ) (U : F[X]) : ℂ :=
  if U ∈ Fourth.den F Y ds then factor f U else 0

omit [Fintype F] in
lemma factor_le {f : F[X] → ℂ} (hf : ∀ P, ‖f P‖ ≤ 1) (U : F[X]) : ‖factor f U‖ ≤ 1 := by
  unfold factor
  induction normalizedFactors U using Multiset.induction_on with
  | empty => simp
  | @cons P s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf P)).trans ih

lemma typed_le {f : F[X] → ℂ} (hf : ∀ P, ‖f P‖ ≤ 1)
    (Y : ℕ) (ds : Multiset ℕ) (U : F[X]) : ‖typed Y ds f U‖ ≤ 1 := by
  unfold typed
  split
  · exact factor_le hf _
  simp

omit [Fintype F] in
lemma factor_unit {f : F[X] → ℂ} {U : F[X]} (hm : U.Monic)
    (hf : ∀ P, f P ≠ 0 → IsCoprime P Q) (he : factor f U ≠ 0) : IsCoprime U Q := by
  have hs : IsCoprime (normalizedFactors U).prod Q := by
    unfold factor at he
    generalize normalizedFactors U = s at he ⊢
    induction s using Multiset.induction_on with
    | empty => rw [Multiset.prod_zero];exact isCoprime_one_left
    | @cons P s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons] at he
      rw [Multiset.prod_cons]
      exact (hf _ (left_ne_zero_of_mul he)).mul_left (ih (right_ne_zero_of_mul he))
  exact hs.of_isCoprime_of_dvd_left (prod_normalizedFactors hm.ne_zero).symm.dvd

lemma typed_unit {f : F[X] → ℂ} {U : F[X]} (hm : U.Monic)
    (hf : ∀ P, f P ≠ 0 → IsCoprime P Q) (he : typed Y ds f U ≠ 0) : IsCoprime U Q := by
  unfold typed at he
  split at he
  · exact factor_unit hm hf he
  contradiction

lemma sum_type (Y : ℕ) (ds : Multiset ℕ) (f g : F[X] → ℂ) :
    (∑ U ∈ Fourth.den F Y ds, ((normalizedFactors U).map f).prod * g U) =
    ∑ U : M F Y, typed Y ds f U.val * g U.val := by
  simp only [typed,ite_mul,zero_mul,← sum_filter]
  symm
  refine sum_bij (fun U _ => U.val) (fun _ hu => (mem_filter.mp hu).2)
    (fun _ _ _ _ he => Subtype.ext he) ?_ (fun _ _ => rfl)
  intro A ha
  have hm := mem_dswM_iff.mp (mem_filter.mp ha).1
  exact ⟨⟨A,hm⟩,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩

def mult (c : ℕ) (_W T h : F[X]) (ds : Multiset ℕ) (f : F[X] → ℂ)
    (g : M F c → ℂ) (i : M F Y × M F c) :=
  if IsCoprime h (T*i.2.val) then g i.2 * typed Y ds f i.1.val else 0

lemma mult_le {f : F[X] → ℂ} {g : M F c → ℂ} (hf : ∀ P, ‖f P‖ ≤ 1)
    (hg : ∀ A, ‖g A‖ ≤ 1) (W T h : F[X]) (ds : Multiset ℕ) (i : M F Y × M F c) :
    ‖mult c W T h ds f g i‖ ≤ 1 := by
  unfold mult
  split
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hg _)).trans (typed_le hf _ _ _)
  simp

lemma entry (ha : a ≠ 0) (hh : h-C (1-a)*X^n ∈ dswV F n)
    (ht : T.Monic) (hw : W.Monic) (hv : T.natDegree+c+l=n) (hu : z+Y+W.natDegree+d=n)
    (H : ℕ) (P : M F z) (U : M F Y) (A : M F c) :
    Fourth.centered d H (T*A.val) h (P.val*W) U.val =
      ((Fintype.card F:ℂ)^H * (∑ E : M F l,
        if P.val*U.val*W ∣ T*A.val*E.val-backwards a h then (1:ℂ) else 0) -
        if IsCoprime (T*A.val) (P.val*U.val*W) then (1:ℂ) else 0) := by
  unfold Fourth.centered
  rw [mul_right_comm P.val W U.val]
  exact change_centered ha hh (ht.mul A.property.1)
    ((P.property.1.mul U.property.1).mul hw)
    (by rw [ht.natDegree_mul A.property.1,A.property.2,hv])
    (by rw [(P.property.1.mul U.property.1).natDegree_mul hw,
      P.property.1.natDegree_mul U.property.1,P.property.2,U.property.2,hu]) H

end DswBreach.Affine
