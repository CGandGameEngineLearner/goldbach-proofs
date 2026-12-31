import Conjectures.TriangleLogSaving.Eg05.Band

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05

variable {M W α β : ℕ} {x : Twin} {v : Vec} {A : Side} {U : Band}

def dup (M p q : ℕ) := if p = q then M else 1
def loss (M : ℕ) (x : Twin) := dup M x.1.1 x.2.1 * dup M x.1.2 x.2.2
def gridExtra (x : Twin) := Lattice.extra x.1.1 x.2.1 * Lattice.extra x.1.2 x.2.2

lemma Fit.wt2_le (h : Fit U M W) (r : Span M W) {p} (hp : p ∈ U.base) :
    ‖wt2 p‖ ≤ (W:ℝ)^2 := by
  rw [wt2,norm_mul,sq]
  exact mul_le_mul ((h.baseD hp).mass r) ((h.baseG hp).mass r) (norm_nonneg _) (by positivity)

lemma Fit.wt3_le (h : Fit U M W) (r : Span M W) {p} (hp : p ∈ U.terms) :
    ‖wt3 p‖ ≤ (W:ℝ)^3 := by
  rw [wt3,norm_mul,pow_succ]
  exact mul_le_mul (h.wt2_le r (mem_product.mp hp).1)
    ((h.f _ (mem_product.mp hp).2).mass r) (norm_nonneg _) (by positivity)

lemma Sized.dup_extra {p q} (hq : Sized M W q) (r : Span M W) :
    M ≤ W*dup M p q*Lattice.extra p q := by
  unfold dup Lattice.extra
  split
  · rw [mul_one]
    exact Nat.le_mul_of_pos_left _ r.pos
  · rw [mul_one]; exact hq.lo.le

lemma Sized.dup_pos {p q} (hq : Sized M W q) : 0 < dup M p q := by
  unfold dup
  split
  · exact hq.prime.pos.trans hq.hi
  · exact Nat.zero_lt_one

structure PairSize (W α β : ℕ) : Prop where
  ap : 0 < α
  bp : 0 < β
  al : α ≤ W
  bl : β ≤ W

def Side.sol (A : Side) (α β : ℕ) (h : ℤ) (x : Twin) :=
  A.vecs.filter fun v => line α β x v h = 0

namespace Valid

variable (h : Valid A M W)
include h

lemma twinCard : A.twins.card ≤ M^4 := by
  rw [Side.twins,card_product,show (4:ℕ) = 2+2 by decide,pow_add]
  exact Nat.mul_le_mul h.left.baseCard h.right.baseCard

lemma Bmem (hv : v ∈ A.vecs) : Sized M W v.1 := h.anchor _ (mem_product.mp hv).1
lemma Fmem (hv : v ∈ A.vecs) : Sized M W v.2.1 :=
  h.left.f _ (mem_product.mp (mem_product.mp hv).2).1
lemma Fmem' (hv : v ∈ A.vecs) : Sized M W v.2.2 :=
  h.right.f _ (mem_product.mp (mem_product.mp hv).2).2

lemma Dmem (hx : x ∈ A.twins) : Sized M W x.1.1 := h.left.baseD (mem_product.mp hx).1
lemma Gmem (hx : x ∈ A.twins) : Sized M W x.1.2 := h.left.baseG (mem_product.mp hx).1
lemma Dmem' (hx : x ∈ A.twins) : Sized M W x.2.1 := h.right.baseD (mem_product.mp hx).2
lemma Gmem' (hx : x ∈ A.twins) : Sized M W x.2.2 := h.right.baseG (mem_product.mp hx).2

lemma wt_vec (r : Span M W) (hv : v ∈ A.vecs) : ‖wtv v‖ ≤ (W:ℝ)^3 := by
  rw [wtv,norm_mul,norm_mul,pow_succ,sq]
  exact mul_le_mul (mul_le_mul ((h.Bmem hv).mass r) ((h.Fmem hv).mass r)
    (norm_nonneg _) (by positivity)) ((h.Fmem' hv).mass r) (norm_nonneg _) (by positivity)

lemma wt_twin (r : Span M W) (hx : x ∈ A.twins) : ‖wtx x‖ ≤ (W:ℝ)^4 := by
  rw [wtx,norm_mul,show (4:ℕ) = 2+2 by decide,pow_add]
  exact mul_le_mul (h.left.wt2_le r (mem_product.mp hx).1)
    (h.right.wt2_le r (mem_product.mp hx).2) (norm_nonneg _) (by positivity)

lemma b_cop_d (hx : x ∈ A.twins) (hv : v ∈ A.vecs) : v.1.Coprime x.1.1 :=
  ((Nat.coprime_primes (h.Dmem hx).prime (h.Bmem hv).prime).mpr
    (h.db _ (mem_union_left _ (mem_product.mp (mem_product.mp hx).1).1)
      _ (mem_union_left _ (mem_product.mp hv).1))).symm

lemma b_cop_g (hx : x ∈ A.twins) (hv : v ∈ A.vecs) : v.1.Coprime x.1.2 :=
  ((Nat.coprime_primes (h.Gmem hx).prime (h.Bmem hv).prime).mpr
    (h.gb _ (mem_union_left _ (mem_product.mp (mem_product.mp hx).1).2)
      _ (mem_union_left _ (mem_product.mp hv).1))).symm

lemma b_cop_f (hv : v ∈ A.vecs) : v.1.Coprime v.2.1 :=
  (Nat.coprime_primes (h.Bmem hv).prime (h.Fmem hv).prime).mpr
    (h.bf _ (mem_product.mp hv).1 _ (mem_union_left _ (mem_product.mp (mem_product.mp hv).2).1))

lemma extra_cop (r : Span M W) (l : PairSize W α β) (hx : x ∈ A.twins) :
    (gridExtra x).Coprime (α*prod2 x.1) := by
  have hd := (h.Dmem hx).prime
  have hg := (h.Gmem hx).prime
  have hd' := h.Dmem' hx
  have hg' := h.Gmem' hx
  apply Nat.Coprime.mul_left
  · exact Lattice.extra_coprime l.ap hd hd'.prime hg (l.al.trans_lt (hd'.big r))
      (h.dg _ (mem_union_right _ (mem_product.mp (mem_product.mp hx).2).1)
        _ (mem_union_left _ (mem_product.mp (mem_product.mp hx).1).2))
  · rw [prod2,mul_comm x.1.1]
    exact Lattice.extra_coprime l.ap hg hg'.prime hd (l.al.trans_lt (hg'.big r))
      (h.dg _ (mem_union_left _ (mem_product.mp (mem_product.mp hx).1).1)
        _ (mem_union_right _ (mem_product.mp (mem_product.mp hx).2).2)).symm

lemma extra_pos (hx : x ∈ A.twins) : 0 < gridExtra x :=
  Nat.mul_pos (Lattice.extra_pos (h.Dmem' hx).prime.pos) (Lattice.extra_pos (h.Gmem' hx).prime.pos)

lemma extra_size (r : Span M W) (hx : x ∈ A.twins) :
    M^2 ≤ W^2*loss M x*gridExtra x := by
  rw [sq]
  refine (Nat.mul_le_mul ((h.Dmem' hx).dup_extra (p:=x.1.1) r)
    ((h.Gmem' hx).dup_extra (p:=x.1.2) r)).trans_eq ?_
  unfold loss gridExtra
  ring

theorem sol_card (r : Span M W) (l : PairSize W α β) (H : ℤ) (hx : x ∈ A.twins) :
    (A.sol α β H x).card ≤ 5*W^2*loss M x := by
  obtain ⟨B,hB,hb⟩ := h.narrow
  let S := A.sol α β H x
  have hs (v) (hv : v ∈ S) := (mem_filter.mp hv).1
  have h1 (v) (hv : v ∈ S) : B < 2*v.1 ∧ v.1 ≤ B :=
    hb _ (mem_union_left _ (mem_product.mp (hs v hv)).1)
  have h2 (v) (hv : v ∈ S) : v.2.1 ≤ B := (hb _ (mem_union_right _
    (mem_union_left _ (mem_product.mp (mem_product.mp (hs v hv)).2).1))).2
  have hd : gridExtra x ∣ β*prod2 x.2 := dvd_mul_of_dvd_right
    (Nat.mul_dvd_mul (Lattice.extra_dvd _ _) (Lattice.extra_dvd _ _)) _
  have hp := Nat.mul_pos l.bp (h.right.prod2_pos (mem_product.mp hx).2)
  have ht := Lattice.triples (S:=S) (H:=H) Prod.fst (fun v => v.2.1) (fun v => v.2.2)
    (h.extra_pos hx) hd hp (h.extra_cop r l hx)
    (fun v hv => sub_eq_zero.mp (mem_filter.mp hv).2) h1 h2
    (fun v hv => h.b_cop_f (hs v hv))
    (fun v _ v' _ e f g => Prod.ext e (Prod.ext f g))
  apply Nat.le_of_mul_le_mul_left _ (h.extra_pos hx)
  have hh := (Nat.pow_le_pow_left hB 2).trans (h.extra_size r hx)
  have h3 : 1 ≤ W^2 * loss M x := Nat.mul_pos (pow_pos r.pos _) (Nat.mul_pos
    (h.Dmem' hx).dup_pos (h.Gmem' hx).dup_pos)
  refine ht.trans ?_
  nlinarith only [Nat.mul_le_mul_left 4 hh, Nat.mul_le_mul_right (gridExtra x) h3]

lemma drift_ne (r : Span M W) (l : PairSize W α β) {H : ℤ} (hh : H ≠ 0)
    (hx : x ∈ A.twins) (hv : v ∈ A.sol α β H x) : drift α β x ≠ 0 := by
  obtain ⟨hw,he⟩ := mem_filter.mp hv
  obtain ⟨B,_,hb⟩ := h.narrow
  have hu := hb _ (mem_union_left _ (mem_product.mp hw).1)
  have hf := hb _ (mem_union_right _ (mem_union_left _ (mem_product.mp (mem_product.mp hw).2).1))
  have hg := hb _ (mem_union_right _ (mem_union_right _ (mem_product.mp (mem_product.mp hw).2).2))
  have hcop := ((h.Bmem hw).coprime r l.ap l.al).mul_right
    ((h.b_cop_d hx hw).mul_right (h.b_cop_g hx hw))
  have hn := Lattice.nonzero_difference hh (h.Bmem hw).prime.pos hf hg hu.1 hcop
    (B:=β*prod2 x.2) (sub_eq_zero.mp he)
  exact sub_ne_zero.mpr (by exact_mod_cast hn)

lemma first_dvd (hx : x ∈ A.twins) {H : ℤ} (hv : v ∈ A.sol α β H x)
    (he : x.1.1 = x.2.1) : (x.1.1 : ℤ) ∣ H :=
  Lattice.collision_dvd (A:=α*prod2 x.1) (B:=β*prod2 x.2) (f:=v.2.1) (g:=v.2.2)
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    (dvd_mul_of_dvd_right (by rw [he]; exact dvd_mul_right _ _) _)
    (h.b_cop_d hx (mem_filter.mp hv).1).symm (sub_eq_zero.mp (mem_filter.mp hv).2)

lemma second_dvd (hx : x ∈ A.twins) {H : ℤ} (hv : v ∈ A.sol α β H x)
    (he : x.1.2 = x.2.2) : (x.1.2 : ℤ) ∣ H :=
  Lattice.collision_dvd (A:=α*prod2 x.1) (B:=β*prod2 x.2) (f:=v.2.1) (g:=v.2.2)
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    (dvd_mul_of_dvd_right (by rw [he]; exact dvd_mul_left _ _) _)
    (h.b_cop_g hx (mem_filter.mp hv).1).symm (sub_eq_zero.mp (mem_filter.mp hv).2)

end Valid
end EG05
end
