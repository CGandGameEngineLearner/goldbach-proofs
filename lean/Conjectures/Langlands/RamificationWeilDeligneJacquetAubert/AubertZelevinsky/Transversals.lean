
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.AubertZelevinsky.AubertInvolution

/-! Right parabolic factorization. A double-coset cell is itself a
disjoint union of cosets indexed by the intersection parabolic. -/

noncomputable section

namespace LFInfra.AubertZelevinsky

namespace Weyl
open Finset
open scoped Classical
variable {S W : Type*} [Group W] (A : Weyl S W)
variable {I J L : Finset S} {x y a b : W}

lemma right_unique (mx : A.Min I x⁻¹) (my : A.Min I y⁻¹)
    (ha : a ∈ A.par I) (e : x*a = y) : x = y := by
  have l := A.add_right mx ha
  have l' := A.add_right my ((A.par I).inv_mem ha)
  rw [e] at l
  rw [← e, mul_inv_cancel_right, e] at l'
  rwa [A.eq_one (x := a) (by omega), mul_one] at e

lemma right_unique₂ (mx : A.Min I x⁻¹) (my : A.Min I y⁻¹)
    (ha : a ∈ A.par I) (hb : b ∈ A.par I) (e : x*a = y*b) : x = y :=
  A.right_unique mx my ((A.par I).mul_mem ha ((A.par I).inv_mem hb))
    (by rw [← mul_assoc, e, mul_inv_cancel_right])

lemma coset_factor (h : I ⊆ J) (hx : x ∈ A.par J) :
    ∃ u ∈ A.par J, ∃ b ∈ A.par I, A.Min I u⁻¹ ∧ x = u*b := by
  obtain ⟨u,b,hu,hb,e⟩ := A.factor I x
  refine ⟨u,?_,b,hb,hu,e⟩
  rw [e] at hx
  simpa using (A.par J).mul_mem hx ((A.par J).inv_mem (A.par_mono h hb))

lemma compose_min (sub : I ⊆ J) (mx : A.Min J x⁻¹) (my : A.Min I y⁻¹)
    (hy : y ∈ A.par J) : A.Min I (x*y)⁻¹ := by
  apply A.right_iff.mpr
  intro i hi
  rw [mul_assoc, A.add_right mx hy, A.add_right mx ((A.par J).mul_mem hy (A.gen (sub hi)))]
  exact Nat.add_lt_add_left (A.right_iff.mp my i hi) _

lemma extract_min (mx : A.Min I (x*y)⁻¹) (l : A.len (x*y) = A.len x + A.len y) :
    A.Min I y⁻¹ := by
  apply A.right_iff.mpr
  intro i hi
  have h := A.right_iff.mp mx i hi
  rw [mul_assoc] at h
  have := A.triangle x (y*A.s i)
  omega

variable [Fintype W]

def transv (J I : Finset S) : Finset W :=
  univ.filter fun x => x ∈ A.par J ∧ A.Min I x⁻¹

@[simp] lemma mem_transv : x ∈ A.transv J I ↔ x ∈ A.par J ∧ A.Min I x⁻¹ := by
  simp [transv]

lemma same_transv (I : Finset S) : A.transv I I = {1} := by
  ext x
  rw [A.mem_transv, mem_singleton]
  constructor
  · rintro ⟨hx,m⟩
    have l := A.add_right m ((A.par I).inv_mem hx)
    rw [mul_inv_cancel,A.zero] at l
    exact A.eq_one (by omega)
  rintro rfl
  exact ⟨(A.par I).one_mem,by intro i _; simp [A.zero]⟩

/-- Transitivity by a bijection of minimal transversals. -/
lemma nested_sum (h : I ⊆ J) (k : J ⊆ L) (f : W → ℤ) :
    (∑ x ∈ A.transv L J, ∑ y ∈ A.transv J I, f (x*y)) = ∑ z ∈ A.transv L I, f z := by
  rw [← sum_product']
  refine sum_bij (fun p _ => p.1*p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · simp only [mem_product, mem_transv]
    rintro ⟨x,y⟩ ⟨⟨hx,mx⟩,⟨hy,my⟩⟩
    exact ⟨(A.par L).mul_mem hx (A.par_mono k hy), A.compose_min h mx my hy⟩
  · simp only [mem_product, mem_transv]
    rintro ⟨x,y⟩ ⟨⟨_,mx⟩,⟨hy,_⟩⟩ ⟨a,b⟩ ⟨⟨_,ma⟩,⟨hb,_⟩⟩ e
    have : x = a := A.right_unique₂ mx ma hy hb e
    subst a
    exact Prod.ext rfl (mul_left_cancel e)
  intro z hz
  obtain ⟨hz,mz⟩ := A.mem_transv.mp hz
  obtain ⟨x,hx,y,hy,mx,rfl⟩ := A.coset_factor k hz
  exact ⟨(x,y),mem_product.mpr ⟨A.mem_transv.mpr ⟨hx,mx⟩,
    A.mem_transv.mpr ⟨hy,A.extract_min mz (A.add_right mx hy)⟩⟩,rfl⟩

def carrier (I : Finset S) : Finset W := univ.filter (· ∈ A.par I)

@[simp] lemma mem_carrier : x ∈ A.carrier I ↔ x ∈ A.par I := by simp [carrier]

lemma scaled_sum (sub : I ⊆ J) (f : W → ℤ) (h : ∀ x a, a ∈ A.par I → f (x*a) = f x) :
    (A.carrier I).card * (∑ x ∈ A.transv J I, f x) = ∑ x ∈ A.carrier J, f x := by
  rw [mul_sum]
  have inner (x : W) : (A.carrier I).card * f x = ∑ a ∈ A.carrier I, f (x*a) := by
    rw [sum_congr rfl (g := fun _ => f x) (fun a ha => h x a (A.mem_carrier.mp ha)),
      sum_const, nsmul_eq_mul]
  simp_rw [inner]
  rw [← sum_product']
  refine sum_bij (fun p _ => p.1*p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · simp only [mem_product, mem_transv, mem_carrier]
    rintro ⟨x,y⟩ ⟨⟨hx,_⟩,hy⟩
    exact (A.par J).mul_mem hx (A.par_mono sub hy)
  · simp only [mem_product, mem_transv, mem_carrier]
    rintro ⟨x,y⟩ ⟨⟨_,mx⟩,hy⟩ ⟨a,b⟩ ⟨⟨_,ma⟩,hb⟩ e
    have : x = a := A.right_unique₂ mx ma hy hb e
    subst a
    exact Prod.ext rfl (mul_left_cancel e)
  intro z hz
  obtain ⟨x,hx,y,hy,mx,rfl⟩ := A.coset_factor sub (A.mem_carrier.mp hz)
  exact ⟨(x,y),mem_product.mpr ⟨A.mem_transv.mpr ⟨hx,mx⟩, A.mem_carrier.mpr hy⟩,rfl⟩

lemma nonzero (I : Finset S) : ((A.carrier I).card : ℤ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (card_pos.mpr ⟨1,A.mem_carrier.mpr (A.par I).one_mem⟩).ne'

variable [Fintype S]

omit [Fintype S] in
@[simp] lemma mem_reps : x ∈ A.reps J I ↔ A.Rep J I x := by simp [reps]

theorem cells (J I : Finset S) (f : W → ℤ) :
    (∑ x ∈ A.reps J I, ∑ a ∈ A.transv J (A.cut x J I), f (a*x)) =
      ∑ y ∈ A.transv univ I, f y := by
  rw [sum_sigma']
  refine sum_bij (fun p _ => p.2*p.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · simp only [mem_sigma, mem_reps, mem_transv]
    rintro ⟨x,a⟩ ⟨hx,ha,ma⟩
    exact ⟨A.all_mem _, A.strip hx ha ma⟩
  · simp only [mem_sigma, mem_reps, mem_transv]
    rintro ⟨x,a⟩ ⟨hx,ha,_⟩ ⟨y,b⟩ ⟨hy,hb,_⟩ e
    have hxy : x = y := A.unique hy hx (DoubleCoset.mem_doubleCoset.mpr
      ⟨_,(A.par J).mul_mem ((A.par J).inv_mem ha) hb, 1,(A.par I).one_mem,by
        change a*x = b*y at e
        rw [mul_one,mul_assoc,← e, inv_mul_cancel_left]⟩)
    subst y
    have hab : a = b := mul_right_cancel e
    subst b
    rfl
  intro y hy
  obtain ⟨_,my⟩ := A.mem_transv.mp hy
  obtain ⟨x,hx,mx⟩ := A.representative J I y
  have h : y ∈ DoubleCoset.doubleCoset x (A.par J) (A.par I) := by
    rw [DoubleCoset.doubleCoset_eq_of_mem hx]
    exact DoubleCoset.mem_doubleCoset_self _ _ _
  obtain ⟨a,ha,_,hb,ma,e,_⟩ := A.decompose mx h
  exact ⟨⟨x,a⟩, mem_sigma.mpr ⟨A.mem_reps.mpr mx,A.mem_transv.mpr ⟨ha,ma⟩⟩,
    A.right_unique (A.strip mx ha ma) my hb e.symm⟩

end Weyl
end LFInfra.AubertZelevinsky
