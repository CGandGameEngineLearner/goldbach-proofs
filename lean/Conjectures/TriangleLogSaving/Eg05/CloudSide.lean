import Conjectures.TriangleLogSaving.Eg05.IncidenceMajor
import Conjectures.TriangleLogSaving.Eg05.Repeated

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M W α β L : ℕ} [NeZero L] {A : Side} {x : Twin} {H : ℤ}

def Side.cloud (A : Side) (α β : ℕ) (w : ℤ → Twin → ℂ) : Cloud Twin :=
  ⟨A.twins,base2,drift α β,w⟩

def Side.good (A : Side) := A.twins.filter (fun x => x.1.1 ≠ x.2.1)
def Side.bad (A : Side) := A.twins.filter (fun x => x.1.1 = x.2.1)

def Side.off (A : Side) (α β : ℕ) (w : ℤ → Twin → ℂ) : Cloud Twin :=
  ⟨A.good,base2,drift α β,w⟩

def Side.full (A : Side) (α β : ℕ) (H : ℤ) (x : Twin) : ℂ :=
  wtx x * ∑ v ∈ A.sol α β H x, wtv v

def Side.cut (A : Side) (α β : ℕ) (S : Finset (ZMod L)) (H : ℤ) (x : Twin) : ℂ :=
  wtx x * ((∑ t ∈ S, ∑ v ∈ A.vecs, wtv v * wave t (line α β x v H))/L)

lemma Side.full_support (h : A.full α β H x ≠ 0) : (A.sol α β H x).Nonempty := by
  by_contra he
  rw [Side.full,not_nonempty_iff_eq_empty.mp he,sum_empty,mul_zero] at h
  contradiction

lemma Side.cut_split (S : Finset (ZMod L)) :
    A.cut α β (univ : Finset (ZMod L)) H x = A.cut α β S H x + A.cut α β (univ \ S) H x := by
  unfold cut
  rw [← mul_add,← add_div,add_comm,sum_sdiff (subset_univ _)]

lemma Span.size3 (r : Span M W) : 8*W^2*M^3 ≤ M^6 := by
  have hw : 8 ≤ W := (by have := r.wide; omega)
  calc
    _ ≤ M*M^2*M^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (hw.trans r.wm)
      (Nat.pow_le_pow_left r.wm _))
    _ = _ := by ring

namespace Valid

variable (h : Valid A M W) (r : Span M W) (l : PairSize W α β)
include h l

lemma drift_size (hx : x ∈ A.twins) : (drift α β x).natAbs ≤ 2*W*M^2 := by
  have h1 := Nat.mul_le_mul l.al (h.left.prod2_lt (mem_product.mp hx).1).le
  have h2 := Nat.mul_le_mul l.bl (h.right.prod2_lt (mem_product.mp hx).2).le
  unfold drift
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_natCast,Int.natAbs_natCast,mul_assoc]
  omega

include r

lemma line_size {v : Vec} (hx : x ∈ A.twins) (hv : v ∈ A.vecs)
    (hh : H ∈ heights M W) : (line α β x v H).natAbs ≤ M^6 := by
  apply le_trans _ r.size3
  unfold line
  refine (Int.natAbs_sub_le _ _).trans
    (le_trans (Nat.add_le_add (Int.natAbs_sub_le _ _) le_rfl) ?_)
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  have hw := Nat.le_self_pow (by decide : 2 ≠ 0) W
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul (l.al.trans hw)
    (h.left.prod2_lt (mem_product.mp hx).1).le) (h.Fmem hv).hi.le
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul (l.bl.trans hw)
    (h.right.prod2_lt (mem_product.mp hx).2).le) (h.Fmem' hv).hi.le
  have h3 := Nat.mul_le_mul (mem_heights.mp hh) (h.Bmem hv).hi.le
  exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans (by
    nlinarith only [Nat.zero_le (W^2*M^3)])

lemma cut_all (hl : M^6 < L) (hx : x ∈ A.twins) (hh : H ∈ heights M W) :
    A.cut α β (univ : Finset (ZMod L)) H x = A.full α β H x := by
  unfold Side.cut Side.full
  congr 1
  rw [sum_comm,Finset.sum_div,Side.sol,sum_filter]
  apply sum_congr rfl
  intro v hv
  have ha := Fourier.avg_wave_short ((h.line_size r l hx hv hh).trans_lt hl)
  rw [Fintype.expect_eq_sum_div_card,ZMod.card] at ha
  rw [← mul_sum,mul_div_assoc,ha,mul_ite,mul_one,mul_zero]

lemma full_point (H : ℤ) (hx : x ∈ A.twins) :
    ‖A.full α β H x‖ ≤ 5*(W:ℝ)^9 * loss M x := by
  rw [Side.full,norm_mul]
  have hc : ((A.sol α β H x).card : ℝ) ≤ 5*(W:ℝ)^2*loss M x :=
    by exact_mod_cast h.sol_card r l H hx
  refine (mul_le_mul (h.wt_twin r hx) ((norm_sum_le _ _).trans
    (sum_le_sum fun v hv => h.wt_vec r (mem_filter.mp hv).1)) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity)).trans_eq (by ring)

lemma full_sum (H : ℤ) :
    ∑ x ∈ A.twins, ‖A.full α β H x‖ ≤ 20*(W:ℝ)^9*M^4 := by
  have h0 : (∑ x ∈ A.twins, (loss M x:ℝ)) ≤ 4*(M:ℝ)^4 := by exact_mod_cast h.loss_sum
  refine (sum_le_sum fun x hx => h.full_point r l H hx).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h0 (by positivity)).trans_eq (by ring)

lemma solve_count {x} (hx : x ∈ A.good) :
    ((A.good.filter (fun y => base2 y = base2 x ∧ drift α β x = drift α β y)).card : ℝ)
      ≤ 3*W := by
  let S := A.good.filter (fun y => base2 y = base2 x ∧ drift α β x = drift α β y)
  let f (y : Twin) := (y.1.2:ℤ) - x.1.2
  have m (y : Twin) (hy : y ∈ S) : y ∈ A.twins := (mem_filter.mp (mem_filter.mp hy).1).1
  obtain ⟨hx,hne⟩ := mem_filter.mp hx
  have h1 := h.Dmem hx
  have h2 := h.Dmem' hx
  have he (y : Twin) (hy : y ∈ S) :
      (α:ℤ)*x.1.1*f y = (β:ℤ)*x.2.1*((y.2.2:ℤ)-x.2.2) := by
    obtain ⟨e,e'⟩ := (mem_filter.mp hy).2
    obtain ⟨d,d'⟩ := Prod.mk.inj e
    unfold drift prod2 at e'
    rw [d,d'] at e'
    push_cast at e'
    unfold f
    linear_combination -e'
  have hd (y : Twin) (hy : y ∈ S) : (x.2.1:ℤ) ∣ f y := by
    apply Lattice.cancel_coprime ((h2.coprime r l.ap l.al).mul_right
      ((Nat.coprime_primes h2.prime h1.prime).mpr (Ne.symm hne)))
    rw [Nat.cast_mul,he y hy]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hi : Set.InjOn f ↑S := by
    intro y hy z hz e
    have heq := he _ hy
    rw [e,he _ hz] at heq
    have hb := l.bp
    have hdt := h2.prime.pos
    have hh := mul_left_cancel₀ (by positivity : (β:ℤ)*x.2.1 ≠ 0) heq
    have hD := (mem_filter.mp hy).2.1.trans (mem_filter.mp hz).2.1.symm
    obtain ⟨hD1,hD2⟩ := Prod.mk.inj hD
    exact Prod.ext (Prod.ext hD1 (by unfold f at e; omega)) (Prod.ext hD2 (by omega))
  have hsmall (y) (hy : y ∈ S) : (f y).natAbs ≤ M := by
    have := (h.Gmem (m y hy)).hi
    have := (h.Gmem hx).hi
    unfold f; omega
  have hc := Lattice.card_multiples h2.prime.pos hsmall hd hi
  have hwm : x.2.1 ≤ W*x.2.1 := Nat.le_mul_of_pos_left _ r.pos
  have hh : S.card ≤ 3*W := by
    apply Nat.le_of_mul_le_mul_left _ h2.prime.pos
    nlinarith only [hc,h2.lo,hwm]
  exact_mod_cast hh

omit [NeZero L] in
lemma off_support (hl : M^6 < L) (w : ℤ → Twin → ℂ) :
    (A.off α β w).Support L M (3*W) := by
  constructor
  · intro x hx
    have hx' := (mem_filter.mp hx).1
    exact mem_product.mpr ⟨mem_range.mpr (h.Dmem hx').hi,mem_range.mpr (h.Dmem' hx').hi⟩
  · intro x hx y hy
    refine lt_of_le_of_lt ((Int.natAbs_sub_le _ _).trans
      (Nat.add_le_add (h.drift_size l (mem_filter.mp hx).1)
        (h.drift_size l (mem_filter.mp hy).1))) ?_
    refine lt_of_le_of_lt (le_trans (b:=8*W^2*M^3) ?_ r.size3) hl
    have ht : W*M^2 ≤ W^2*M^3 := Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      (Nat.pow_le_pow_right r.mpos (by decide))
    linarith only [ht, Nat.zero_le (W*M^2)]
  · intro x hx
    exact h.solve_count r l hx

end Valid
end EG05
end
