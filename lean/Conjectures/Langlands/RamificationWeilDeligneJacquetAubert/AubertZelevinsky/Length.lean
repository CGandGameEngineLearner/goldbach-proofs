
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.AubertZelevinsky.Walls
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic

/-! An executable length interface. The constructor from Mathlib uses the
actual simple reflections as indices, so no presentation injectivity
side condition is needed. -/

noncomputable section

namespace LFInfra.AubertZelevinsky

structure Weyl (S W : Type*) [Group W] where
  s : S → W
  inj : ∀ i j, s i = s j → i = j
  len : W → ℕ
  zero : len 1 = 0
  inv : ∀ x, len x⁻¹ = len x
  square : ∀ i, s i * s i = 1
  step : ∀ i x, len (s i * x) = len x + 1 ∨ len (s i * x) + 1 = len x
  desc : ∀ x, x ≠ 1 → ∃ i, len (s i * x) < len x
  exchange : ∀ i j x, s i * x ≠ x * s j →
    (len (s i * (x * s j)) < len (x * s j) ↔ len (s i * x) < len x)
  longest : W
  reverseLen : ∀ x, len (x * longest) + len x = len longest

namespace Weyl

def ofCoxeter {B W : Type*} [Group W] [Fintype W] {M : CoxeterMatrix B}
    (C : CoxeterSystem M W) : Weyl (Set.range C.simple) W := by
  classical
  let h := Finset.exists_max_image Finset.univ C.length Finset.univ_nonempty
  exact {
    s := Subtype.val
    inj := fun _ _ => Subtype.ext
    len := C.length
    zero := C.length_one
    inv := C.length_inv
    square := by rintro ⟨_,i,rfl⟩; exact C.simple_mul_simple_self i
    step := by rintro ⟨_,i,rfl⟩ x; exact C.length_simple_mul x i
    desc := by
      intro x hx
      obtain ⟨i,hi⟩ := C.exists_leftDescent_of_ne_one hx
      exact ⟨⟨_,i,rfl⟩,hi⟩
    exchange := by
      rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
      exact Walls.exchange C i j
    longest := h.choose
    reverseLen := Walls.reverse_length C (fun x => h.choose_spec.2 x (Finset.mem_univ x)) }

variable {S W : Type*} [Group W] (A : Weyl S W)

@[simp] lemma sinv (i : S) : (A.s i)⁻¹ = A.s i := inv_eq_of_mul_eq_one_right (A.square i)
@[simp] lemma cancel (i : S) (x : W) : A.s i * (A.s i * x) = x := by
  rw [← mul_assoc, A.square, one_mul]
@[simp] lemma cancel' (x : W) (i : S) : x * A.s i * A.s i = x := by
  rw [mul_assoc, A.square, mul_one]
@[simp] lemma simpleLen (i : S) : A.len (A.s i) = 1 := by
  simpa [A.zero] using A.step i 1

lemma eq_one {x : W} (h : A.len x = 0) : x = 1 := by
  by_contra he
  obtain ⟨_,ha⟩ := A.desc x he
  omega

lemma rightStep (x : W) (i : S) :
    A.len (x*A.s i) = A.len x + 1 ∨ A.len (x*A.s i) + 1 = A.len x := by
  simpa only [← A.inv (x*A.s i), mul_inv_rev, A.sinv, A.inv x] using A.step i x⁻¹

lemma rightDesc {x : W} (h : x ≠ 1) : ∃ i, A.len (x*A.s i) < A.len x := by
  obtain ⟨i,hi⟩ := A.desc x⁻¹ (by simpa)
  refine ⟨i, ?_⟩
  rw [← A.inv (x*A.s i), mul_inv_rev, A.sinv, ← A.inv x]
  exact hi

lemma rightExchange (i j : S) (x : W) (h : A.s i * x ≠ x * A.s j) :
    A.len (A.s i * x * A.s j) < A.len (A.s i * x) ↔ A.len (x * A.s j) < A.len x := by
  rw [← A.inv (_ * _ * _), ← A.inv (A.s i*x), ← A.inv (x*A.s j), ← A.inv x]
  simp only [mul_inv_rev, A.sinv]
  exact A.exchange j i x⁻¹ (fun e => h (by
    simpa using (congrArg Inv.inv e).symm))

def par (I : Finset S) : Subgroup W := Subgroup.closure (A.s '' (I : Set S))

lemma gen {I : Finset S} {i : S} (h : i ∈ I) : A.s i ∈ A.par I :=
  Subgroup.subset_closure ⟨i,h,rfl⟩

lemma walk {I : Finset S} {P : W → Prop} (one : P 1)
    (next : ∀ i ∈ I, ∀ a ∈ A.par I, P a → P (A.s i * a)) {x : W} (h : x ∈ A.par I) :
    P x := by
  induction h using Subgroup.closure_induction_left with
  | one => exact one
  | mul_left _ hg y hy ih => obtain ⟨i,hi,rfl⟩ := hg; exact next i hi y hy ih
  | inv_mul_cancel _ hg y hy ih =>
    obtain ⟨i,hi,rfl⟩ := hg
    rw [A.sinv]
    exact next i hi y hy ih

/-- A gallery inside one residue whose every step increases length. -/
inductive Gallery (I : Finset S) : W → Prop where
  | one : Gallery I 1
  | snoc {x : W} {i : S} : Gallery I x → i ∈ I → A.len x < A.len (x*A.s i) →
      Gallery I (x*A.s i)

variable {A} {I J : Finset S} {x : W}

lemma Gallery.peel (h : A.Gallery I x) (j : S) (hj : A.len (A.s j*x) < A.len x) :
    A.Gallery I (A.s j*x) := by
  induction h with
  | one => simp [A.zero] at hj
  | @snoc x i hx hi ha ih =>
    by_cases he : A.s j * x = x * A.s i
    · have h₁ : A.s j * (x*A.s i) = x := by rw [← he, A.cancel]
      rw [h₁]
      exact hx
    have hd := (A.exchange j i x he).mp hj
    rw [← mul_assoc]
    refine (ih hd).snoc hi ?_
    have := A.step j x
    have := A.step j (x*A.s i)
    rw [mul_assoc]
    omega

lemma Gallery.prepend (h : A.Gallery I x) {j : S} (hj : j ∈ I)
    (l : A.len x < A.len (A.s j*x)) : A.Gallery I (A.s j*x) := by
  induction h with
  | one => simpa using (Gallery.snoc (A := A) .one hj (by simp [A.zero]))
  | @snoc x i _ hi ha ih =>
    rw [← mul_assoc] at l ⊢
    have := A.step j x
    have := A.rightStep (A.s j*x) i
    exact (ih (by omega)).snoc hi (by omega)

variable (A)

lemma gallery (h : x ∈ A.par I) : A.Gallery I x := by
  refine A.walk Gallery.one ?_ h
  intro i hi y _ hy
  have := A.step i y
  by_cases l : A.len y < A.len (A.s i*y)
  · exact hy.prepend hi l
  exact hy.peel i (by omega)

lemma length_one (h : x ∈ A.par I) (hl : A.len x = 1) : ∃ i ∈ I, A.s i = x := by
  cases A.gallery h with
  | one => simp [A.zero] at hl
  | @snoc y i _ hi l =>
    rw [A.eq_one (x := y) (by omega), one_mul]
    exact ⟨i,hi,rfl⟩

lemma descent (h : x ∈ A.par I) (hx : x ≠ 1) : ∃ i ∈ I, A.len (A.s i*x) < A.len x := by
  have aux : ∀ y ∈ A.par I, y ≠ 1 → ∃ i ∈ I, A.len (y*A.s i) < A.len y := by
    intro y hy ne
    cases A.gallery hy with
    | one => exact (ne rfl).elim
    | @snoc z i _ hi l => exact ⟨i,hi,by rwa [A.cancel']⟩
  obtain ⟨i,hi,l⟩ := aux x⁻¹ ((A.par I).inv_mem h) (by simpa)
  rw [← A.inv (_ * _), mul_inv_rev, A.sinv, inv_inv, A.inv] at l
  exact ⟨i,hi,l⟩

end Weyl
end LFInfra.AubertZelevinsky
