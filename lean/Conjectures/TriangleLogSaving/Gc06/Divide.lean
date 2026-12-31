import Conjectures.TriangleLogSaving.Gc06.Coords

-- Alternating sum below adapted from our GR07 Alt with original credits.
-- Adapted from our GB04 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

private lemma alt (n : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ range (n+1), (-1:ℝ)^j * (g j + g (j+1))) =
    g 0 + (-1:ℝ)^n * g (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ]
    ring

private def boxD {k : ℕ} (s : Fin k → ℤ) (f : ℤ → ℝ) :=
  ∑ η : Fin k → Bool, f (∑ j, bit (η j) * s j)

private lemma boxSucc {k : ℕ} (s : Fin (k+1) → ℤ) (f : ℤ → ℝ) :
    boxD s f = boxD (fun j : Fin k => s j.succ) (fun x => f (x+s 0)) +
      boxD (fun j : Fin k => s j.succ) (fun x => f (x-s 0)) := by
  unfold boxD
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp [bit, sub_eq_add_neg, add_comm]

private lemma faceD {k : ℕ} (s : Ix k → ℤ) (i : Fin 4) (f : ℤ → ℝ) :
    ∑ ε, f (tip s i ε) =
      ∑ b : Bool, boxD (fun j => s (i,some j)) (fun x => f (x + bit b * s (i,none))) := by
  rw [← (Equiv.piOptionEquivProd (β := fun _ : Option (Fin k) => Bool)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => sum_congr rfl fun η _ => ?_
  rw [tip, Fintype.sum_option, add_comm]
  rfl

private def stepD (n : ℕ) (b : ℤ) (j : ℕ) := 2*b*((n:ℤ)-j)

private lemma expandD {k : ℕ} (s : Fin (k+1) → ℤ) (n : ℕ) (f : ℤ → ℝ) (a : ℤ) :
    let t := fun j : Fin k => s j.succ
    boxD t (fun x => f (x+a+(2*(n:ℤ)+1)*s 0)) +
      boxD t (fun x => f (x+a-(2*(n:ℤ)+1)*s 0)) =
    ∑ j ∈ range (2*n+1), (-1:ℝ)^j * boxD s (fun x => f (x+(a+stepD n (s 0) j))) := by
  intro t
  let g (j : ℕ) := boxD t (fun x => f (x+a+stepD n (s 0) j+s 0))
  have h (j : ℕ) : boxD s (fun x => f (x+(a+stepD n (s 0) j))) = g j + g (j+1) := by
    rw [boxSucc]
    refine congrArg₂ (· + ·) (congrArg (boxD t) ?_) (congrArg (boxD t) ?_)
    all_goals
      funext x
      apply congrArg f
      unfold stepD
      push_cast
      ring
  simp_rw [h]
  rw [alt, pow_mul]
  norm_num
  refine congrArg₂ (· + ·) (congrArg (boxD t) ?_) (congrArg (boxD t) ?_)
  all_goals
    funext x
    apply congrArg f
    unfold stepD
    push_cast
    ring

private lemma boxFactor {k : ℕ} (r s : Fin k → ℤ)
    (h : ∀ j, ∃ n : ℕ, r j = (2*(n:ℤ)+1)*s j) :
    ∃ (I : Type) (C : Finset I) (a : I → ℤ) (w : I → ℝ), ∀ f : ℤ → ℝ,
      boxD r f = ∑ u ∈ C, w u * boxD s (fun x => f (x+a u)) := by
  induction k with
  | zero =>
    refine ⟨Unit, {()}, fun _ => 0, fun _ => 1, fun f => ?_⟩
    simp [boxD]
  | succ k ih =>
    obtain ⟨I,C,a,w,hw⟩ := ih (fun j => r j.succ) (fun j => s j.succ) (fun j => h j.succ)
    obtain ⟨n,hn⟩ := h 0
    refine ⟨I × ℕ, C ×ˢ range (2*n+1), fun u => a u.1 + stepD n (s 0) u.2,
      fun u => w u.1 * (-1)^u.2, fun f => ?_⟩
    rw [boxSucc, hn, hw, hw, ← sum_add_distrib, sum_product]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_add, expandD s n f (a u), mul_sum]
    exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

private lemma groupD {I : Type} (C : Finset I) (a : I → ℤ) (w : I → ℝ)
    (g : ℤ → ℝ) :
    (∑ u ∈ C, w u * g (a u)) =
      ∑ z ∈ C.image a, (∑ u ∈ C with a u = z, w u) * g z := by
  have h : ∀ u ∈ C, a u ∈ C.image a := fun _ hu => mem_image_of_mem a hu
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]

theorem divide {k : ℕ} (s : Ix k → ℤ) (hs : UnitS s) (he : BasisOK s)
    (i : Fin 4) : ∃ (C : Finset ℤ) (w : ℤ → ℝ), ∀ f : ℤ → ℝ,
      (∑ x ∈ full s i, f x) = ∑ a ∈ C, ∑ x ∈ seed s, w a * f (x+a) := by
  let t := fun j : Fin k => s (3,some j)
  obtain ⟨I,C,a,w,hw⟩ := boxFactor (fun j => s (i,some j)) t (hs.2.2 i)
  let D := (univ : Finset Bool) ×ˢ C
  let d : Bool × I → ℤ := fun u => a u.2 + bit u.1 * s (i,none)
  refine ⟨D.image d, fun z => ∑ u ∈ D with d u = z, w u.2, fun f => ?_⟩
  change (∑ x ∈ univ.image (tip s i), f x) = _
  rw [sum_image (he.1 i).injOn, faceD, he.2.2]
  simp_rw [sum_image he.2.1.injOn, ← mul_sum]
  change _ = ∑ z ∈ D.image d, (∑ u ∈ D with d u = z, w u.2) * boxD t (fun x => f (x+z))
  rw [← groupD D d (fun u => w u.2) (fun z => boxD t (fun x => f (x+z)))]
  unfold D
  rw [sum_product]
  refine sum_congr rfl fun b _ => ?_
  rw [hw]
  simp only [d, add_assoc]

end TileC
