import Mathlib
import Conjectures.ArxivProblems.PaleyThirdSpectrum.Coordinates

/-!
# A two-fiber identity

Every quadratic over the fixed field splits over the extension. Counting
the two roots on a line and on a circle with the same reciprocal sum
transports the agreement statistic to the twisted Legendre cubic.
-/

noncomputable section

namespace PaleyThird

open Finset PaleyLimit PaleyNeighbors
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
variable {q w : ℕ} {T S V : Finset K} {r x y u v z : K}

/-- Reciprocal sum on the real line and on a norm fiber. -/
def push (r x : K) := x+r/x

def shell (q : ℕ) (r : K) := univ.filter fun x => x*x^q = r

@[simp] lemma mem_shell : x ∈ shell q r ↔ x*x^q = r := by simp [shell]

variable (D : Plane T q w)
include D

lemma bar_add (x y : K) : (x+y)^q = x^q+y^q := by
  have ht := D.sub (x+y) y
  rw [add_sub_cancel_right] at ht
  exact (sub_eq_iff_eq_add.mp ht.symm)

lemma push_line (hf : r^q = r) (hx : x ∈ T) : push r x ∈ T := by
  apply (D.fix _).mpr
  rw [push,bar_add D,div_pow,hf,(D.fix _).mp hx]

omit D in
lemma push_shell (hx : x ∈ shell q r) (hn : r ≠ 0) :
    push r x = x+x^q := by
  have e := mem_shell.mp hx
  have ne : x ≠ 0 := left_ne_zero_of_mul (e.trans_ne hn)
  rw [push,← e,mul_div_cancel_left₀ _ ne]

lemma push_fixed (hx : x ∈ shell q r) (hn : r ≠ 0) : push r x ∈ T := by
  rw [push_shell hx hn,D.fix,bar_add D,D.period,add_comm]

lemma two_roots (hf : r^q = r) (hy : y ∈ T) :
    ∃ a b : K, a+b = y ∧ a*b = r := by
  have hh := (D.fix _).mp hy
  obtain ⟨d,hd⟩ := D.fixed_square (u:=y^2-(1+1+1+1)*r)
    (by rw [D.sub,← pow_mul,show 2*q = q*2 by omega,pow_mul,hh,mul_pow,hf,
      bar_add D,bar_add D,bar_add D,one_pow])
  refine ⟨(y+d)/2,(y-d)/2,?_,?_⟩
  · field_simp [D.two]
    ring
  field_simp [D.two]
  linear_combination hd

omit D [Fintype K] in
lemma push_root (hx : x ≠ 0) : push r x = y ↔ (y-x)*x = r := by
  rw [push,add_comm,← eq_sub_iff_add_eq,div_eq_iff hx,eq_comm]

/-- At fixed trace the two types of fibers have total size two.
A repeated root contributes once to each. -/
lemma fiber_total (hf : r^q = r) (hn : r ≠ 0) (hy : y ∈ T) :
    ((T.erase 0).filter fun x => push r x = y).card +
    ((shell q r).filter fun x => push r x = y).card = 2 := by
  let A := (T.erase 0).filter fun x => push r x = y
  let B := (shell q r).filter fun x => push r x = y
  obtain ⟨a,b,hab,hab'⟩ := two_roots D hf hy
  have root (x : K) : (y-x)*x = r ↔ x = a ∨ x = b := by
    rw [← hab,← hab',← sub_eq_zero,← sub_eq_zero (a:=x) (b:=a),
      ← sub_eq_zero (a:=x) (b:=b),← mul_eq_zero]
    constructor <;> intro e <;> linear_combination -e
  have cover (x : K) : x ∈ A ∨ x ∈ B ↔ x = a ∨ x = b := by
    constructor
    · rintro (hx|hx)
      · obtain ⟨hx,h⟩ := mem_filter.mp hx
        exact (root _).mp ((push_root (mem_erase.mp hx).1).mp h)
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact (root _).mp ((push_root (left_ne_zero_of_mul
        ((mem_shell.mp hx).trans_ne hn))).mp h)
    intro hx
    have e := (root x).mpr hx
    have ne := right_ne_zero_of_mul (e.trans_ne hn)
    have he := (push_root ne).mpr e
    have hm : x^q = a ∨ x^q = b := (root _).mp (by
      simpa only [mul_pow,D.sub,(D.fix _).mp hy,hf] using congrArg (fun t : K => t^q) e)
    by_cases h : x^q = x
    · exact Or.inl (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,(D.fix _).mpr h⟩,he⟩)
    have eq : x^q = y-x := by
      rw [← hab]
      rcases hx with h'|h'
      · rw [show a+b-x=b by rw [h',add_sub_cancel_left]]
        exact hm.resolve_left (fun e => h (e.trans h'.symm))
      rw [show a+b-x=a by rw [h',add_sub_cancel_right]]
      exact hm.resolve_right (fun e => h (e.trans h'.symm))
    exact Or.inr (mem_filter.mpr ⟨mem_shell.mpr (by rw [eq,mul_comm,e]),he⟩)
  have hu : A ∪ B = {a,b} := by ext t; simp [cover]
  have hcard := card_union_add_card_inter A B
  rw [hu] at hcard
  by_cases e : a = b
  · have hi : A ∩ B = {a} := by
      ext x
      have he : x ∈ A ∨ x ∈ B ↔ x = a := by simp only [cover,e,or_self]
      rw [mem_inter,mem_singleton]
      refine ⟨fun h => he.mp (Or.inl h.1),?_⟩
      intro hx
      have hq : x^q = x := by
        apply mul_left_cancel₀ D.two
        have hxy : x+x = y := by rw [hx,← hab,← e]
        rw [two_mul,two_mul,← bar_add D,hxy,(D.fix _).mp hy]
      have ne : x ≠ 0 := by rw [hx]; exact left_ne_zero_of_mul (hab'.trans_ne hn)
      have hx' := (push_root ne).mpr ((root x).mpr (Or.inl hx))
      exact ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne,(D.fix _).mpr hq⟩,hx'⟩,
        mem_filter.mpr ⟨mem_shell.mpr (by rw [hq,hx];exact (congrArg (a*·) e).trans hab'),hx'⟩⟩
    rw [hi,e,insert_eq_of_mem (mem_singleton_self _),card_singleton] at hcard
    exact hcard.symm
  have hi : A ∩ B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    have ht := (D.fix x).mp (mem_erase.mp (mem_filter.mp ha).1).2
    have he := (push_shell (mem_filter.mp hb).1 hn).symm.trans (mem_filter.mp hb).2
    rw [ht,←hab] at he
    apply e
    rcases (cover x).mp (Or.inl ha) with hx|hx
    · linear_combination he - 2*hx
    · linear_combination -he + 2*hx
  simpa only [hi,card_empty,add_zero,card_pair e] using hcard.symm

end PaleyThird

end

noncomputable section

namespace PaleyThird

open Finset PaleyLimit PaleyNeighbors
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
variable {q w : ℕ} {T S V : Finset K} {r x y u v z : K}

def linear (r s : K) := r*(s-1-r)
def cubic (r t : K) := r*t*(t-1)*(t-r)

def points (T : Finset K) (w : ℕ) (r : K) :=
  (T.filter fun t => cubic r t ^ w = 1).card

variable (D : Plane T q w)
include D

lemma real_pm (hf : x^q = x) (hn : x ≠ 0) : x^w = 1 ∨ x^w = -1 := by
  apply sq_eq_one_iff.mp
  apply mul_right_cancel₀ hn
  rw [one_mul,← pow_mul,← pow_succ,mul_comm w 2,D.half,hf]

lemma partition (hw : w ≠ 0) (f : K → K) (hf : ∀ t ∈ T, (f t)^q = f t) :
    (T.filter fun t => f t = 0).card + (T.filter fun t => f t ^ w = 1).card +
    (T.filter fun t => f t ^ w = -1).card = q := by
  have h : (-1:K) ≠ 1 := fun h => D.two (by linear_combination -h)
  apply Eq.trans _ D.size
  simp only [card_eq_sum_ones,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  by_cases hn : f t = 0
  · simp [hn,zero_pow hw]
  rcases real_pm D (hf t ht) hn with he|he <;> simp [hn,he,h,h.symm]

lemma negative_linear (hw : w ≠ 0) (hf : r^q = r) (hn : r ≠ 0) :
    (T.filter fun s => linear r s ^ w = -1).card = w := by
  have h := partition D hw (linear r) (by
    intro t ht
    rw [linear,mul_pow,D.sub,D.sub,(D.fix _).mp ht,one_pow,hf])
  have hz : (T.filter fun t => linear r t = 0) = {r+1} := by
    ext t
    rw [mem_filter,mem_singleton]
    constructor
    · intro ht
      exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp
        ((mul_eq_zero.mp ht.2).resolve_left hn))
    rintro rfl
    exact ⟨(D.fix _).mpr (by rw [bar_add D,hf,one_pow]),by simp [linear]⟩
  rw [hz,card_singleton] at h
  have hb (a : K) : (T.filter fun s => linear r s ^ w = a).card ≤ w := by
    have hi : Function.Injective (linear r) := fun _ _ e =>
      sub_left_inj.mp (sub_left_inj.mp (mul_left_cancel₀ hn e))
    rw [← card_image_of_injective _ hi]
    apply fiber_bound (r:=a) hw
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp ht).2
  have := D.half
  have := hb 1
  have := hb (-1)
  omega

lemma cubic_sum (hw : w ≠ 0) (hf : r^q = r) (hn : r ≠ 0) (ho : r ≠ 1) :
    3 + points T w r + (T.filter fun t => cubic r t ^ w = -1).card = q := by
  have h := partition D hw (cubic r) (by
    intro t ht
    simp only [cubic,mul_pow,D.sub,(D.fix t).mp ht,hf,one_pow])
  have hz : (T.filter fun t => cubic r t = 0) = {0,1,r} := by
    ext t
    rw [mem_filter]
    have h₀ : (0:K) ∈ T :=
      (D.fix 0).mpr (zero_pow (show q ≠ 0 by have := D.half;omega))
    have h₁ : (1:K) ∈ T := (D.fix _).mpr (one_pow _)
    have h₂ := (D.fix _).mpr hf
    simp only [cubic,mul_eq_zero,hn,false_or,sub_eq_zero,mem_insert,mem_singleton]
    aesop
  have hc : ({0,1,r} : Finset K).card = 3 := by
    rw [card_insert_of_notMem (by simp [hn.symm]),card_pair ho.symm]
  rw [hz,hc] at h
  exact h

lemma cubic_push (hx : x ∈ T) (hn : x ≠ 0) :
    cubic r x ^ w = linear r (push r x) ^ w := by
  have h : cubic r x = linear r (push r x) * x ^ 2 := by
    unfold cubic linear push
    field_simp
    ring
  have he := sq_eq_one_iff.mpr (real_pm D ((D.fix _).mp hx) hn)
  rw [h,mul_pow,← pow_mul,mul_comm 2 w,pow_mul,he,mul_one]

end PaleyThird

end

noncomputable section

namespace PaleyThird

open Finset PaleyLimit PaleyNeighbors
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
variable {q w : ℕ} {T S V : Finset K} {r x y u v z : K}

omit [Field K] [Fintype K] in
lemma selected [DecidableEq K] (f : K → K) (s t : Finset K) (P : K → Prop)
    [DecidablePred P] (hm : ∀ x ∈ s, f x ∈ t) :
    (s.filter fun x => P (f x)).card =
    ∑ y ∈ t.filter P, (s.filter fun x => f x = y).card := by
  have hm' : (↑(s.filter fun x => P (f x)) : Set K).MapsTo f ↑(t.filter P) := by
    intro x hx
    have he := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm _ he.1,he.2⟩
  rw [card_eq_sum_card_fiberwise hm']
  apply sum_congr rfl
  intro y hy
  congr 1
  ext x
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1,h.2.symm ▸ (mem_filter.mp hy).2⟩,h.2⟩⟩

variable (D : Plane T q w)
include D

lemma minus_norm (hx : x ≠ 0) :
    (-(x*x^q))^w = -1 ↔ (IsSquare x ↔ q % 4 = 3) := by
  rw [neg_pow,via_norm D hx]
  have hh := D.half
  have he : (-1:K) ≠ 1 := fun h => D.two (by linear_combination -h)
  rcases Nat.even_or_odd w with h|h
  · have hq : q % 4 ≠ 3 := by obtain ⟨a,ha⟩ := h;omega
    rcases test_sign D hx with e|e <;> simp [e,h.neg_one_pow,hq,he,he.symm]
  · have hq : q % 4 = 3 := by obtain ⟨a,ha⟩ := h;omega
    simp [h.neg_one_pow,hq]

lemma shell_negative (hn : r ≠ 0) (ho : r ≠ 1) :
    (shell q r).filter (fun z => linear r (push r z) ^ w = -1) = hits q r := by
  ext z
  rw [mem_filter,mem_hits,mem_shell,and_congr_right_iff]
  intro he
  have hz := left_ne_zero_of_mul (he.trans_ne hn)
  have hk : 1-z ≠ 0 := sub_ne_zero.mpr (by
    rintro rfl
    exact ho (by simpa using he.symm))
  have hm : linear r (push r z) = -((z*(1-z))*(z*(1-z))^q) := by
    rw [push_shell (mem_shell.mpr he) hn,linear,mul_pow,D.sub,one_pow,← he]
    ring
  rw [hm,minus_norm D (mul_ne_zero hz hk),mul_sq D hz hk,div_sq D hz hk]

lemma line_negative (hw : w ≠ 0) :
    (T.erase 0).filter (fun t => linear r (push r t) ^ w = -1) =
      T.filter (fun t => cubic r t ^ w = -1) := by
  ext t
  rw [mem_filter,mem_filter,mem_erase]
  by_cases h : t ∈ T
  · by_cases hn : t = 0
    · simp [hn,cubic,zero_pow hw]
    simp only [hn,ne_eq,not_false_eq_true,h,true_and,cubic_push D h hn]
  simp [h]

/-- The positivity count of the twisted Legendre cubic determines a
norm-fiber count, without evaluating either character sum. -/
lemma trace_identity (hw : w ≠ 0) (hf : r^q = r) (hn : r ≠ 0) (ho : r ≠ 1) :
    (hits q r).card = points T w r + 2 := by
  let P := fun s => linear r s ^ w = -1
  have hl := selected (push r) (T.erase 0) T P
    (fun _ ht => push_line D hf (mem_erase.mp ht).2)
  have hs := selected (push r) (shell q r) T P (fun _ hz => push_fixed D hz hn)
  have h := congrArg₂ (·+·) hl hs
  rw [← sum_add_distrib,sum_congr rfl (g:=fun _ => 2)
    (fun _ hs => fiber_total D hf hn (mem_filter.mp hs).1),sum_const,smul_eq_mul] at h
  unfold P at h
  rw [line_negative D hw,shell_negative D hn ho, negative_linear D hw hf hn] at h
  have := cubic_sum D hw hf hn ho
  have := D.half
  omega

end PaleyThird

end
