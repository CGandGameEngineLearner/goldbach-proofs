import Conjectures.Goldbach.DswBreachCut.FourthRegion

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


lemma count_dvd {B : F[X]} (hb : B ∈ M F n) (hq : Q.Monic) (hd : Q.natDegree+d = n) :
    (if Q ∣ B then (1:ℂ) else 0) =
      ∑ x : M F d, if Q*x.val = B then (1:ℂ) else 0 := by
  by_cases hx : Q ∣ B
  · obtain ⟨hm,he,_⟩ := div_monic_of_mem_monicDivisors hb.1
      ((mem_monicDivisors_iff hb.1.ne_zero).mpr ⟨hq,hx⟩)
    have hv := congrArg natDegree he
    rw [hq.natDegree_mul hm,hb.2] at hv
    let y : M F d := ⟨_,hm,show (B/Q).natDegree = d by omega⟩
    have hy : Q*y.val=B := he
    rw [sum_eq_single_of_mem y (mem_univ _),ite_eq_left hx,ite_eq_left hy]
    intro z _ hz
    exact ite_eq_right (fun he' => hz (Subtype.ext (mul_left_cancel₀ hq.ne_zero (he'.trans hy.symm))))
  rw [ite_eq_right hx]
  exact (sum_eq_zero (fun x _ => ite_eq_right (fun he => hx ⟨x.val,he.symm⟩))).symm

def backwards (a : F) (h : F[X]) := -(C a⁻¹*h)

omit [Fintype F] in
lemma shift_left (ha : a ≠ 0) (h : F[X]) : IsCoprime (backwards a h) Q ↔ IsCoprime h Q := by
  have hc : IsCoprime (C a⁻¹) Q := ⟨C a,0,by
    rw [← map_mul,mul_inv_cancel₀ ha,map_one,zero_mul,add_zero]⟩
  rw [backwards,IsCoprime.neg_left_iff,IsCoprime.mul_left_iff,and_iff_right hc]

lemma change_count (ha : a ≠ 0) (hh : h-C (1-a)*X^n ∈ dswV F n)
    (hq : Q.Monic) (hd : D.Monic) (hv : Q.natDegree+l=n) (hu : D.natDegree+d=n) :
    (∑ J : M F d, if Q ∣ D*J.val-h then (1:ℂ) else 0) =
      ∑ E : M F l, if D ∣ Q*E.val-backwards a h then (1:ℂ) else 0 := by
  have hx : C a⁻¹ * C a = 1 := by rw [← map_mul,inv_mul_cancel₀ ha,map_one]
  have hx' : C a * C a⁻¹ = 1 := by rw [mul_comm,hx]
  have hj (J : M F d) : (if Q ∣ D*J.val-h then (1:ℂ) else 0) =
      ∑ E : M F l, if Q*E.val = C a⁻¹*(D*J.val-h) then (1:ℂ) else 0 := by
    rw [← count_dvd (inv_affine_mem_M ha hh
      ⟨hd.mul J.property.1,by rw [hd.natDegree_mul J.property.1,J.property.2,hu]⟩) hq hv]
    congr 1
    apply propext
    constructor
    · exact fun he => dvd_mul_of_dvd_right he _
    intro he
    simpa only [← mul_assoc,hx',one_mul] using dvd_mul_of_dvd_right he (C a)
  have he (E : M F l) : (if D ∣ Q*E.val-backwards a h then (1:ℂ) else 0) =
      ∑ J : M F d, if D*J.val = C a*(Q*E.val)+h then (1:ℂ) else 0 := by
    rw [← count_dvd (affine_mem_M hh
      ⟨hq.mul E.property.1,by rw [hq.natDegree_mul E.property.1,E.property.2,hv]⟩) hd hu]
    have heq : Q*E.val-backwards a h = C a⁻¹*(C a*(Q*E.val)+h) := by
      rw [mul_add,← mul_assoc,hx,one_mul,backwards,sub_neg_eq_add]
    rw [heq]
    congr 1
    apply propext
    constructor
    · intro ht
      simpa only [← mul_assoc,hx',one_mul] using dvd_mul_of_dvd_right ht (C a)
    exact fun ht => dvd_mul_of_dvd_right ht _
  simp_rw [hj,he]
  rw [sum_comm]
  refine sum_congr rfl fun E _ => sum_congr rfl fun J _ => ?_
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  apply propext
  constructor
  · intro hE
    rw [hE,← mul_assoc,hx',one_mul,sub_add_cancel]
  intro hJ
  rw [hJ,add_sub_cancel_right,← mul_assoc,hx,one_mul]

lemma change_centered (ha : a ≠ 0) (hh : h-C (1-a)*X^n ∈ dswV F n)
    (hq : Q.Monic) (hd : D.Monic) (hv : Q.natDegree+l=n) (hu : D.natDegree+d=n) (H : ℕ) :
    (Fintype.card F:ℂ)^H * (∑ J : M F d, if Q ∣ D*J.val-h then (1:ℂ) else 0) -
      (if IsCoprime D Q then (1:ℂ) else 0) =
    (Fintype.card F:ℂ)^H *
      (∑ E : M F l, if D ∣ Q*E.val-backwards a h then (1:ℂ) else 0) -
      (if IsCoprime Q D then (1:ℂ) else 0) := by
  rw [change_count ha hh hq hd hv hu,isCoprime_comm]


omit [Fintype F] in
lemma shift_ne (ha : a ≠ 0) (hh : h ≠ 0) : backwards a h ≠ 0 := by
  exact neg_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr (inv_ne_zero ha)) hh)

omit [Fintype F] in
lemma shift_degree (a : F) (hh : h.natDegree ≤ n) : (backwards a h).natDegree ≤ n := by
  rw [backwards,natDegree_neg]
  exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact hh)

omit [Fintype F] in
lemma shifted {j : ℕ} (ha : a ≠ 0) (had : Overlap.admissible S j h) :
    Overlap.admissible S j (backwards a h) := by
  intro P hp
  exact ⟨((shift_left ha h).mpr (had _ hp).1.symm).symm,(had _ hp).2⟩

end DswBreach.Affine
