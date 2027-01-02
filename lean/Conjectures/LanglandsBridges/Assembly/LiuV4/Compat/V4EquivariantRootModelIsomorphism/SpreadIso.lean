-- Adapted from the community proof Conjectures.LanglandsBridges.V4EquivariantRootModelIsomorphism.SpreadIso in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 16aa5bb2973bfde308fbcda0c856a34a75c84b1c.
-- Import paths point to the compatible assembly copies.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions

namespace IsoSpread
open Orbit4 PinnedJet PinBundle PinnedPatch PinOpen MvPolynomial
noncomputable section
variable {n m : ℕ} {K : Type} [Field K] {G : Subgroup (Sq K n)ˣ} {F : Subgroup (Sq K m)ˣ}
def Dense (J : Subgroup (G × F)) :=
  ∀ p : MP K n, (∀ y : J, eval (point y.val.1.val) p = 0) →
    ∀ x : G, eval (point x.val) p = 0

def denominators (J : Subgroup (G × F)) (f : J → K) : Ideal (Poly K n) := by
  refine { carrier := {d | ∃ p : Poly K n, ∀ x : J, eval (point x.val.1.val) d * f x = eval (point x.val.1.val) p}, add_mem' := ?_,
           zero_mem' := ⟨0, fun x => by rw [map_zero,zero_mul]⟩, smul_mem' := ?_ }
  · rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun x => by rw [map_add,add_mul,hp,hq,map_add]⟩
  · rintro a b ⟨p,hp⟩
    refine ⟨a*p,fun x => ?_⟩
    rw [smul_eq_mul,map_mul,mul_assoc,hp,map_mul]

theorem patch [IsAlgClosed K] (hclosed : closedG G (RingHom.id K)) (J : Subgroup (G × F)) (f : J → K)
    (hl : ∀ x : G, ∃ d ∈ denominators J f, eval (point x.val) d ≠ 0) :
    ∃ p : Poly K n, ∀ x : J, eval (point x.val.1.val) p = f x := by
  classical
  have top : denominators J f = ⊤ := by
    by_contra h
    obtain ⟨M,hmax,hM⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨y,rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hmax
    have zero (d : Poly K n) (hd : d ∈ denominators J f) : eval y d = 0 := by
      have e := (mem_vanishingIdeal_singleton_iff y d).mp (hM hd)
      simpa only [aeval_eq_eval] using e
    obtain ⟨x,hx⟩ := read_units G (RingHom.id K) hclosed y (by
      intro d hd
      change eval y d = 0
      apply zero
      refine ⟨0, fun z => ?_⟩
      have he : eval (point z.val.1.val) d = 0 := hd z.val.1.val z.val.1.property
      rw [he,zero_mul,map_zero])
    obtain ⟨d,hd,hn⟩ := hl x
    exact hn (hx.symm ▸ zero d hd)
  have h : (1 : Poly K n) ∈ denominators J f := top.symm ▸ (show (1 : Poly K n) ∈ (⊤ : Ideal (Poly K n)) from trivial)
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun x => by simpa using (hp x).symm⟩


variable {J : Subgroup (G × F)}

def mixAcross (x : (Sq K m)ˣ) (P : Idx m → Poly K n) (a : Idx m) : Poly K n :=
  if a.1 then ∑ l, C (x.val a.2.1 l) * P (true,l,a.2.2)
  else ∑ l, P (false,a.2.1,l) * C (x.inv l a.2.2)

theorem mixAcross_eval (x : (Sq K m)ˣ) (y : (Sq K n)ˣ) (z : (Sq K m)ˣ) (c : K) (P : Idx m → Poly K n)
    (h : ∀ i, eval (point y) (P i) = c * point z i) (a : Idx m) :
    eval (point y) (mixAcross x P a) = c * point (x*z) a := by
  rcases a with ⟨b,i,j⟩
  have hinv : (x*z).inv = z.inv*x.inv := rfl
  cases b <;>
    simp only [mixAcross, Bool.false_eq_true, ite_false, ite_true, map_sum, map_mul, eval_C, h,
      point, Units.val_mul, hinv, Matrix.mul_apply, Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

def Fraction (J : Subgroup (G × F)) :=
  ∃ (d : MP K n) (P : Idx m → MP K n), eval (base K n) d ≠ 0 ∧
    ∀ (y : J) i, eval (point y.val.1.val) (P i) =
      eval (point y.val.1.val) d * point y.val.2.val i

theorem poly_global [IsAlgClosed K] (hc : closedG G (RingHom.id K))
    (hi : Dense J) (hf : Fraction J) :
    ∃ F : Idx m → MP K n, ∀ (y : J) i, eval (point y.val.1.val) (F i) = point y.val.2.val i := by
  classical
  obtain ⟨d,P,hd,hP⟩ := hf
  have each (i : Idx m) : ∃ f : MP K n, ∀ y : J,
      eval (point y.val.1.val) f = point y.val.2.val i := by
    apply patch hc J (fun y => point y.val.2.val i)
    intro x
    obtain ⟨b,hb⟩ : ∃ b : J, eval (point (b.val.1.val*x.val)) d ≠ 0 := by
      by_contra! hn
      have hzero : ∀ z : G, PinDense.ev (PinDense.right x.val d) z.val = 0 := by
        apply hi
        intro y
        change PinDense.ev (PinDense.right x.val d) y.val.1.val = 0
        rw [PinDense.ev_right]
        exact hn y
      have h := hzero x⁻¹
      rw [PinDense.ev_right,show (x⁻¹).val*x.val = 1 from inv_mul_cancel x.val] at h
      exact hd h
    refine ⟨bind₁ (left b.val.1.val) d,?_,by rwa [shift]⟩
    refine ⟨bind₁ (left b.val.1.val) (mixAcross b.val.2.val⁻¹ P i),?_⟩
    intro y
    rw [shift,shift]
    have hm := mixAcross_eval b.val.2.val⁻¹ (b.val.1.val*y.val.1.val)
      (b.val.2.val*y.val.2.val) (eval (point (b.val.1.val*y.val.1.val)) d) P (hP (b*y)) i
    rw [inv_mul_cancel_left] at hm
    exact hm.symm
  choose F hF using each
  exact ⟨F,fun y i => hF i y⟩

theorem eq_of_point {u v : G} (h : ∀ i, point u.val i = point v.val i) : u = v := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact h (true,i,j)

theorem equalizer (hi : Dense J) (p q : MP K n)
    (h : ∀ y : J, eval (point y.val.1.val) p = eval (point y.val.1.val) q)
    (x : G) : eval (point x.val) p = eval (point x.val) q := by
  have he := hi (p-q) (fun y => by rw [map_sub,h y,sub_self]) x
  rwa [map_sub,sub_eq_zero] at he

set_option maxHeartbeats 580000 in
theorem spread [IsAlgClosed K] (hc : closedG G (RingHom.id K)) (hc' : closedG F (RingHom.id K))
    (hi : Dense J) (hf : Fraction J) :
    ∃ (e : G →* F) (W : Idx m → MP K n), (∀ (x : G) i,
      eval (point x.val) (W i) = point (e x).val i) ∧ ∀ y : J, e y.val.1 = y.val.2 := by
  obtain ⟨W,hF⟩ := poly_global hc hi hf
  have some (x : G) : ∃ y : F, point y.val = (fun i => eval (point x.val) (W i)) := by
    apply read_units F (RingHom.id K) hc'
    intro p hp
    change eval (fun i => eval (point x.val) (W i)) p = 0
    rw [← Orbit4.eval_bind]
    apply hi
    intro y
    rw [Orbit4.eval_bind]
    simp only [hF]
    exact hp _ y.val.2.property
  choose f h using some
  have he (x : G) (i) : eval (point x.val) (W i) = point (f x).val i := (congrFun (h x) i).symm
  have hj (y : J) : f y.val.1 = y.val.2 :=
    eq_of_point (fun i => (he y.val.1 i).symm.trans (hF y i))
  have h1 : f 1 = 1 := hj 1
  have aux (y : J) (x : G) : f (y.val.1*x) = y.val.2 * f x := by
    apply eq_of_point
    intro i
    have a (u : G) : eval (point u.val) (bind₁ (left y.val.1.val) (W i)) =
        point (f (y.val.1*u)).val i := by
      rw [shift]
      exact he (y.val.1*u) i
    have b (u : G) : eval (point u.val) (bind₁ W (left y.val.2.val i)) =
        point (y.val.2*f u).val i := by
      rw [Orbit4.eval_bind]
      simp only [he]
      exact left_eval y.val.2.val (f u).val i
    rw [← a x,← b x]
    apply equalizer hi
    intro z
    rw [a z.val.1,b z.val.1,hj z,show f (y.val.1*z.val.1) = y.val.2*z.val.2 from hj (y*z)]

  have hm (x z : G) : f (x*z) = f x * f z := by
    apply eq_of_point
    intro i
    have a (u : G) : eval (point u.val) (PinDense.right z.val (W i)) =
        point (f (u*z)).val i := by
      change PinDense.ev (PinDense.right z.val (W i)) u.val = _
      rw [PinDense.ev_right]
      exact he (u*z) i
    have b (u : G) : eval (point u.val) (bind₁ W (PinDense.right (f z).val (MvPolynomial.X i))) =
        point (f u*f z).val i := by
      rw [Orbit4.eval_bind]
      simp only [he]
      change PinDense.ev (PinDense.right (f z).val (MvPolynomial.X i)) (f u).val = _
      rw [PinDense.ev_right,PinDense.ev,eval_X]
      rfl
    rw [← a x,← b x]
    apply equalizer hi
    intro y
    rw [a y.val.1,b y.val.1,hj y,aux]
  exact ⟨{toFun := f, map_one' := h1, map_mul' := hm},W,he,hj⟩

end
end IsoSpread


namespace IsoRead
noncomputable section
open Orbit4 PinnedJet PinRead PinWord MvPolynomial
variable {K A : Type} [Field K] {n m : ℕ}
variable {X : A → (Sq K n)ˣ} {o : A} {Y Z : A → (Sq K m)ˣ}

def AcrossFr (X : A → (Sq K n)ˣ) (o : A) (Y : A → (Sq K m)ˣ) :=
  ∀ i, Fr X o (fun a => point (Y a) i)

theorem AcrossFr.mul (hy : AcrossFr X o Y) (hz : AcrossFr X o Z) :
    AcrossFr X o (fun a => Y a * Z a) := by
  rintro ⟨b,i,j⟩
  cases b
  · refine (Fr.sum Finset.univ (F := fun l a => (Z a).inv i l * (Y a).inv l j)
      (fun l => (hz (false,i,l)).mul (hy (false,l,j)))).congr ?_
    intro a
    change _ = ((Z a).inv * (Y a).inv) i j
    rw [Matrix.mul_apply]
  · refine (Fr.sum Finset.univ (F := fun l a => (Y a).val i l * (Z a).val l j)
      (fun l => (hy (true,i,l)).mul (hz (true,l,j)))).congr ?_
    intro a
    change _ = ((Y a).val * (Z a).val) i j
    rw [Matrix.mul_apply]

end
end IsoRead
