import Mathlib

namespace PairedGerms
open Polynomial IntermediateField
noncomputable section
variable {K : Type} [Field K]

abbrev ι := algebraMap (Polynomial K) (RatFunc K)
abbrev c := algebraMap K (RatFunc K)
abbrev t := (RatFunc.X : RatFunc K)

/-- A rational function with a prescribed value at the origin. -/
def AtZero (r : RatFunc K) (a : K) : Prop :=
  ∃ p q : Polynomial K, q.eval 0 ≠ 0 ∧ p.eval 0 = a * q.eval 0 ∧ r = ι p / ι q

variable {r s : RatFunc K} {a b : K}

lemma nonzero {p : Polynomial K} (hp : p.eval 0 ≠ 0) : ι p ≠ 0 :=
  RatFunc.algebraMap_ne_zero fun h => hp (by rw [h, eval_zero])

lemma AtZero.const (a : K) : AtZero (c a) a := by
  refine ⟨C a, 1, by simp, by simp, ?_⟩
  simp [ι, c, RatFunc.algebraMap_eq_C]

lemma AtZero.var : AtZero (K := K) t 0 := by
  exact ⟨X, 1, by simp, by simp, by simp [ι,t]⟩

lemma AtZero.poly (p : Polynomial K) : AtZero (ι p) (p.eval 0) :=
  ⟨p, 1, by simp, by simp, by simp⟩

lemma AtZero.unique (h : AtZero r a) (g : AtZero r b) : a = b := by
  obtain ⟨p,q,hq,hp,rfl⟩ := h
  obtain ⟨m,n,hn,hm,e⟩ := g
  have he : p*n = m*q := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (nonzero hq) (nonzero hn)).mp e
  have h' := congrArg (Polynomial.eval 0) he
  rw [eval_mul, eval_mul, hp, hm, mul_assoc, mul_assoc, mul_comm (n.eval 0)] at h'
  exact mul_right_cancel₀ (mul_ne_zero hq hn) h'

lemma AtZero.nz (h : AtZero r a) (ha : a ≠ 0) : r ≠ 0 := fun e =>
  ha (h.unique (by simpa [e] using AtZero.const (0:K)))

lemma AtZero.plus (h : AtZero r a) (g : AtZero s b) : AtZero (r+s) (a+b) := by
  obtain ⟨p,q,hq,hp,rfl⟩ := h
  obtain ⟨m,n,hn,hm,rfl⟩ := g
  refine ⟨p*n+q*m,q*n, by rw [eval_mul]; exact mul_ne_zero hq hn, ?_, ?_⟩
  · simp only [eval_add, eval_mul, hp, hm]
    ring
  · rw [div_add_div _ _ (nonzero hq) (nonzero hn), map_add, map_mul, map_mul, map_mul]

lemma AtZero.times (h : AtZero r a) (g : AtZero s b) : AtZero (r*s) (a*b) := by
  obtain ⟨p,q,hq,hp,rfl⟩ := h
  obtain ⟨m,n,hn,hm,rfl⟩ := g
  refine ⟨p*m,q*n, by rw [eval_mul]; exact mul_ne_zero hq hn, ?_, ?_⟩
  · simp only [eval_mul, hp, hm]
    ring
  · rw [div_mul_div_comm, map_mul, map_mul]

lemma AtZero.recip (h : AtZero r a) (ha : a ≠ 0) : AtZero r⁻¹ a⁻¹ := by
  obtain ⟨p,q,hq,hp,rfl⟩ := h
  exact ⟨q,p,hp.symm ▸ mul_ne_zero ha hq, by rw [hp, inv_mul_cancel_left₀ ha], inv_div _ _⟩

def Reg (r : RatFunc K) := ∃ a, AtZero r a

lemma AtZero.reg (h : AtZero r a) : Reg r := ⟨_,h⟩

lemma Reg.plus (h : Reg r) (g : Reg s) : Reg (r+s) :=
  (h.choose_spec.plus g.choose_spec).reg

lemma Reg.times (h : Reg r) (g : Reg s) : Reg (r*s) :=
  (h.choose_spec.times g.choose_spec).reg

lemma Reg.minus (h : Reg r) (g : Reg s) : Reg (r-s) := by
  simpa [sub_eq_add_neg] using h.plus ((AtZero.const (-1 : K)).reg.times g)

lemma Reg.power (h : Reg r) (n : ℕ) : Reg (r^n) := by
  induction n with
  | zero => simpa using (AtZero.const (1:K)).reg
  | succ n ih => rw [pow_succ]; exact ih.times h

lemma multiple {p : Polynomial K} {n : ℕ} (hr : Reg r)
    (h : ι p = t^n * r) : X ^ n ∣ p := by
  obtain ⟨a,u,v,hv,_,rfl⟩ := hr
  have hcp : IsCoprime (X : Polynomial K) v := by
    apply prime_X.coprime_iff_not_dvd.mpr
    intro e
    exact hv (by simpa [Polynomial.IsRoot] using
      (Polynomial.dvd_iff_isRoot (a := (0:K)) (p := v)).mp (by simpa using e))
  have he : p * v = X^n * u := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul, map_pow, RatFunc.algebraMap_X]
    rw [← mul_div_assoc] at h
    exact (eq_div_iff (nonzero hv)).mp h
  exact hcp.pow_left.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right _ _)

def Normal (d : RatFunc K) := ∃ z, Reg z ∧ d = t + t^3 * z

lemma Normal.factor (h : Normal r) : ∃ z, Reg z ∧ r = t * z := by
  obtain ⟨w,hw,e⟩ := h
  exact ⟨1+t^2*w, Reg.plus (by simpa using (AtZero.const (1:K)).reg)
    ((AtZero.var.reg.power 2).times hw), by rw [e]; ring⟩

lemma Normal.ne (h : Normal r) : r ≠ 0 := by
  obtain ⟨z,⟨b,hb⟩,e⟩ := h
  rw [e, show t + t^3*z = t*(1+t*(t*z)) by ring]
  refine mul_ne_zero (RatFunc.X_ne_zero (K := K)) ?_
  refine AtZero.nz ?_ (one_ne_zero (α := K))
  simpa using (AtZero.const (1:K)).plus (AtZero.var.times (AtZero.var.times hb))

lemma normal_of_jet (r : RatFunc K) (b : K) (h : r.denom.eval 0 ≠ 0)
    (hd : X^3 ∣ r.num - (C b + X)*r.denom) : Normal (r-c b) := by
  obtain ⟨p,hp⟩ := hd
  refine ⟨ι p * (ι r.denom)⁻¹, (AtZero.poly p).reg.times ((AtZero.poly _).recip h).reg, ?_⟩
  have e := congrArg (ι (K := K)) hp
  simp only [map_sub, map_add, map_mul, map_pow, ι, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at e
  have ez := (div_eq_iff (nonzero h)).mp r.num_div_denom
  change ι r.num = r * ι r.denom at ez
  change ι r.num - (c b + t)*ι r.denom = t^3*ι p at e
  rw [ez] at e
  apply mul_left_cancel₀ (nonzero h)
  field_simp [nonzero h]
  linear_combination e


abbrev Coordinates (K : Type) [Field K] := Fin 2 → RatFunc K

variable {x y : Coordinates K} {u : Fin 2 → K} {i j : Fin 2}
variable {p q m n : RatFunc K}

inductive Pair (x y : Coordinates K) (u : Fin 2 → K) : RatFunc K → RatFunc K → K → Prop
  | scalar (a : K) : Pair x y u (c a) (c a) a
  | coord (l : Fin 2) : Pair x y u (x l) (y l) (u l)
  | plus {p q m n : RatFunc K} {a b : K} : Pair x y u p q a → Pair x y u m n b → Pair x y u (p+m) (q+n) (a+b)
  | times {p q m n : RatFunc K} {a b : K} : Pair x y u p q a → Pair x y u m n b → Pair x y u (p*m) (q*n) (a*b)
  | recip {p q : RatFunc K} {a : K} : Pair x y u p q a → a ≠ 0 → Pair x y u p⁻¹ q⁻¹ a⁻¹

lemma Pair.flip (h : Pair x y u p q a) : Pair y x u q p a := by
  induction h with
  | scalar => exact .scalar _
  | coord => exact .coord _
  | plus _ _ i j => exact .plus i j
  | times _ _ i j => exact .times i j
  | recip _ ha i => exact .recip i ha

lemma Pair.value (h : Pair x y u p q a) (hx : ∀ l, AtZero (x l) (u l)) : AtZero p a := by
  induction h with
  | scalar => exact .const _
  | coord l => exact hx l
  | plus _ _ i j => exact .plus i j
  | times _ _ i j => exact .times i j
  | recip _ ha i => exact .recip i ha

lemma Pair.minus (h : Pair x y u p q a) (g : Pair x y u m n b) :
    Pair x y u (p-m) (q-n) (a-b) := by
  simpa [sub_eq_add_neg] using h.plus ((Pair.scalar (-1)).times g)

lemma Pair.polynomial (x y : Coordinates K) (u : Fin 2 → K) (P : MvPolynomial (Fin 2) K) :
    Pair x y u (MvPolynomial.aeval x P) (MvPolynomial.aeval y P) (MvPolynomial.aeval u P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact .scalar _
  | add _ _ i j => simp only [map_add]; exact .plus i j
  | mul_X _ l i => simp only [map_mul, MvPolynomial.aeval_X]; exact .times i (.coord l)

lemma two_coords (h : i ≠ j) (l : Fin 2) : l = i ∨ l = j := by omega

open MvPolynomial in
lemma linearize (u : Fin 2 → K) (h : i ≠ j) (P : MvPolynomial (Fin 2) K) :
    ∃ A B : MvPolynomial (Fin 2) K, MvPolynomial.aeval u A = MvPolynomial.aeval u (pderiv i P) ∧
      P - MvPolynomial.C (MvPolynomial.aeval u P) =
       (MvPolynomial.X i - MvPolynomial.C (u i)) * A +
       (MvPolynomial.X j - MvPolynomial.C (u j)) * B := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, 0, by simp, by simp⟩
  | add P Q hp hq =>
    obtain ⟨A,B,ha,hp⟩ := hp
    obtain ⟨D,E,hd,hq⟩ := hq
    refine ⟨A+D,B+E,by simp only [map_add,ha,hd], ?_⟩
    rw [map_add, map_add]
    linear_combination hp + hq
  | mul_X P l hp =>
    obtain ⟨A,B,ha,hp⟩ := hp
    rcases two_coords h l with rfl | rfl
    · refine ⟨A * MvPolynomial.X l + MvPolynomial.C (MvPolynomial.aeval u P),
        B * MvPolynomial.X l, by simp only [pderiv_mul, map_mul, map_add, ha]; simp [pderiv_X, mul_comm, add_comm], ?_⟩
      rw [map_mul, MvPolynomial.aeval_X, map_mul]
      linear_combination MvPolynomial.X l * hp
    · refine ⟨A * MvPolynomial.X l, B * MvPolynomial.X l + MvPolynomial.C (MvPolynomial.aeval u P),
        by simp only [pderiv_mul, map_mul, map_add, ha]; simp [pderiv_X, mul_comm, add_comm, Pi.single_eq_of_ne (Ne.symm h)], ?_⟩
      rw [map_mul, MvPolynomial.aeval_X, map_mul]
      linear_combination MvPolynomial.X l * hp

abbrev δ (x : Coordinates K) (u : Fin 2 → K) (j : Fin 2) := x j - c (u j)

structure Branch (x y : Coordinates K) (u : Fin 2 → K) (j : Fin 2) : Prop where
  left : ∀ l, AtZero (x l) (u l)
  right : ∀ l, AtZero (y l) (u l)
  dx : Normal (δ x u j)
  dy : Normal (δ y u j)
  local_coord : ∀ l, ∃ r s b, Pair x y u r s b ∧ δ x u l = δ x u j * r ∧ δ y u l = δ y u j * s

lemma smooth (P : MvPolynomial (Fin 2) K) (h : i ≠ j)
    (hp : MvPolynomial.aeval u P = 0) (hd : MvPolynomial.aeval u (MvPolynomial.pderiv i P) ≠ 0)
    (hx : MvPolynomial.aeval x P = 0) (hy : MvPolynomial.aeval y P = 0)
    (lx : ∀ l, AtZero (x l) (u l)) (ly : ∀ l, AtZero (y l) (u l))
    (nx : Normal (δ x u j)) (ny : Normal (δ y u j)) : Branch x y u j := by
  refine ⟨lx,ly,nx,ny,fun l => ?_⟩
  rcases two_coords h l with rfl | rfl
  · obtain ⟨A,B,ha,e⟩ := linearize u h P
    have hn : MvPolynomial.aeval u A ≠ 0 := ha.symm ▸ hd
    have hh := ((Pair.scalar (-1)).times (Pair.polynomial x y u B)).times
      ((Pair.polynomial x y u A).recip hn)
    refine ⟨_,_,_,hh,?_,?_⟩
    · have z := congrArg (MvPolynomial.aeval x) e
      simp only [map_sub, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        hp, hx, map_zero, sub_zero] at z
      have hn' := ((Pair.polynomial x y u A).value lx).nz hn
      simp only [δ, c, map_neg, map_one]
      field_simp
      linear_combination -z
    · have z := congrArg (MvPolynomial.aeval y) e
      simp only [map_sub, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        hp, hy, map_zero, sub_zero] at z
      have hn' := ((Pair.polynomial y x u A).value ly).nz hn
      simp only [δ, c, map_neg, map_one]
      field_simp
      linear_combination -z
  · exact ⟨_,_,_,.scalar 1,by simp,by simp⟩


namespace Branch
variable (H : Branch x y u j)
include H

lemma flip : Branch y x u j := by
  refine ⟨H.right,H.left,H.dy,H.dx,fun l => ?_⟩
  obtain ⟨r,s,d,hr,he,hf⟩ := H.local_coord l
  exact ⟨s,r,d,hr.flip,hf,he⟩

/-- The maximal ideal at the branch is generated by the free coordinate. -/
lemma strip (h : Pair x y u p q a) :
    ∃ r s b, Pair x y u r s b ∧ p - c a = δ x u j * r ∧ q - c a = δ y u j * s := by
  induction h with
  | scalar a => exact ⟨_,_,_,.scalar 0,by simp,by simp⟩
  | coord l => exact H.local_coord l
  | plus h g ih ig =>
    obtain ⟨r,s,b,v,hx,hy⟩ := ih
    obtain ⟨m,n,d,w,gx,gy⟩ := ig
    refine ⟨_,_,_,.plus v w,?_,?_⟩
    · rw [map_add]; linear_combination hx + gx
    · rw [map_add]; linear_combination hy + gy
  | @times p q m n a b h g ih ig =>
    obtain ⟨r,s,b',v,hx,hy⟩ := ih
    obtain ⟨k,l,d,w,gx,gy⟩ := ig
    refine ⟨_,_,_, (v.times g).plus ((Pair.scalar a).times w),?_,?_⟩
    · rw [map_mul]; linear_combination m*hx + c a*gx
    · rw [map_mul]; linear_combination n*hy + c a*gy
  | @recip p q a h ha ih =>
    obtain ⟨r,s,b,v,hx,hy⟩ := ih
    refine ⟨_,_,_,(((Pair.scalar (-1)).times v).times (h.recip ha)).times (.scalar a⁻¹),?_,?_⟩
    · have hp := (h.value H.left).nz ha
      have ha' := (AtZero.const a).nz ha
      rw [map_neg,map_one,map_inv₀]
      field_simp
      linear_combination -hx
    · have hq := (h.flip.value H.right).nz ha
      have ha' := (AtZero.const a).nz ha
      rw [map_neg,map_one,map_inv₀]
      field_simp
      linear_combination -hy

lemma stripZero (h : Pair x y u p q a) (ha : a = 0) :
    ∃ r s b, Pair x y u r s b ∧ p = δ x u j * r ∧ q = δ y u j * s := by
  simpa [ha] using H.strip h

lemma jet (n : ℕ) (hn : n ≤ 3) (h : Pair x y u p q a) :
    ∃ w, Reg w ∧ p - q = t^n * w := by
  induction n generalizing p q a with
  | zero =>
    exact ⟨_, (h.value H.left).reg.minus (h.flip.value H.right).reg, by simp⟩
  | succ n ih =>
    obtain ⟨r,s,b,v,hx,hy⟩ := H.strip h
    obtain ⟨z,hz,e⟩ := ih (by omega) v
    obtain ⟨k,hk,ek⟩ := H.dx.factor
    obtain ⟨l,hl,el⟩ := H.dx
    obtain ⟨m,hm,em⟩ := H.dy
    have ht : (t : RatFunc K)^3 = t^(n+1) * t^(3-(n+1)) := by
      rw [← pow_add, Nat.add_sub_of_le hn]
    refine ⟨k*z + t^(3-(n+1))*(l-m)*s, (hk.times hz).plus
      (((AtZero.var.reg.power _).times (hl.minus hm)).times (v.flip.value H.right).reg), ?_⟩
    calc p - q = δ x u j * (r-s) + (δ x u j - δ y u j)*s := by linear_combination hx - hy
         _ = _ := by
          rw [e, show δ x u j - δ y u j = t^3 * (l-m) by rw [el,em]; ring, ek, ht, pow_succ]
          ring

lemma powers (h : Pair x y u p q a) (hp : p = 0) (n : ℕ) :
    ∃ w, Reg w ∧ q = t^n * w := by
  induction n generalizing p q a with
  | zero => exact ⟨_, (h.flip.value H.right).reg, by simp⟩
  | succ n ih =>
    have ha : a = 0 := by by_contra hn; exact (h.value H.left).nz hn hp
    obtain ⟨r,s,b,v,hx,hy⟩ := H.stripZero h ha
    obtain ⟨z,hz,e⟩ := ih v ((mul_eq_zero.mp (hx.symm.trans hp)).resolve_left H.dx.ne)
    obtain ⟨l,hl,el⟩ := H.dy.factor
    exact ⟨l*z,hl.times hz,by rw [hy,e,el,pow_succ]; ring⟩

omit H in
lemma separated (q : RatFunc K) (h : ∀ n : ℕ, ∃ w, Reg w ∧ q = t^n * w) : q = 0 := by
  by_contra hn
  obtain ⟨w,hw,he⟩ := h (q.num.natDegree+1)
  have e : ι q.num = t^(q.num.natDegree+1)*(w * ι q.denom) := by
    have e := (div_eq_iff (RatFunc.algebraMap_ne_zero q.denom_ne_zero)).mp q.num_div_denom
    exact e.trans (by conv => lhs; lhs; rw [he]
                      rw [mul_assoc])
  have hd := Polynomial.natDegree_le_of_dvd (multiple (hw.times (AtZero.poly _).reg) e)
    (RatFunc.num_ne_zero hn)
  simp at hd

lemma unique (h : Pair x y u p q a) (g : Pair x y u p n b) : q = n := by
  exact sub_eq_zero.mp (separated _ (H.powers (h.minus g) (sub_self _)))

end Branch


def Linked (x y : Coordinates K) (u : Fin 2 → K) (p : RatFunc K) :=
  ∃ q a, Pair x y u p q a

lemma Linked.plus (hp : Linked x y u p) (hm : Linked x y u m) : Linked x y u (p+m) := by
  obtain ⟨_,_,v⟩ := hp
  obtain ⟨_,_,w⟩ := hm
  exact ⟨_,_,v.plus w⟩

lemma Linked.times (hp : Linked x y u p) (hm : Linked x y u m) : Linked x y u (p*m) := by
  obtain ⟨_,_,v⟩ := hp
  obtain ⟨_,_,w⟩ := hm
  exact ⟨_,_,v.times w⟩

lemma Linked.const (a : K) : Linked x y u (c a) := ⟨_,_,.scalar _⟩

lemma Linked.one : Linked x y u 1 := by simpa using Linked.const (x := x) (y := y) (u := u) 1

lemma clear (y : Coordinates K) (u : Fin 2 → K) (hp : p ∈ adjoin K (Set.range x)) :
    ∃ d : RatFunc K, d ≠ 0 ∧ Linked x y u d ∧ Linked x y u (p*d) := by
  induction hp using IntermediateField.adjoin_induction with
  | mem p h =>
    obtain ⟨l,rfl⟩ := h
    exact ⟨1,one_ne_zero,.one,by rw [mul_one]; exact ⟨_,_,.coord l⟩⟩
  | algebraMap a => exact ⟨1,one_ne_zero,.one,by rw [mul_one]; exact Linked.const a⟩
  | add p q _ _ ih ig =>
    obtain ⟨d,hd,v,w⟩ := ih
    obtain ⟨e,he,g,h⟩ := ig
    exact ⟨d*e,mul_ne_zero hd he,v.times g,by
      rw [show (p+q)*(d*e)=p*d*e+q*e*d by ring]; exact (w.times g).plus (h.times v)⟩
  | mul p q _ _ ih ig =>
    obtain ⟨d,hd,v,w⟩ := ih
    obtain ⟨e,he,g,h⟩ := ig
    exact ⟨d*e,mul_ne_zero hd he,v.times g,by rw [mul_mul_mul_comm]; exact w.times h⟩
  | inv p _ ih =>
    by_cases hp : p = 0
    · exact ⟨1,one_ne_zero,.one,by simp [hp]; simpa using
        (Linked.const (x := x) (y := y) (u := u) 0)⟩
    obtain ⟨d,hd,v,w⟩ := ih
    exact ⟨p*d,mul_ne_zero hp hd,w, by rw [inv_mul_cancel_left₀ hp]; exact v⟩

namespace Branch

variable (H : Branch x y u j)
include H

/-- Cancel a common vanishing factor until the denominator is a unit. -/
lemma saturate {z : RatFunc K} (hz : AtZero z 0) (hg : z ∈ adjoin K (Set.range x)) :
    Linked x y u z := by
  by_contra hf
  have aux (n : ℕ) (d : RatFunc K) (hd : d ≠ 0) (v : Linked x y u d) (w : Linked x y u (z*d)) :
      ∃ b, Reg b ∧ d = t^n*b := by
    induction n generalizing d with
    | zero =>
      obtain ⟨_,_,v⟩ := v
      exact ⟨_,(v.value H.left).reg, by simp⟩
    | succ n ih =>
      obtain ⟨q,a,v⟩ := v
      obtain ⟨r,b,w⟩ := w
      have ha : a = 0 := by
        by_contra ha
        apply hf
        exact ⟨_,_,by simpa [hd] using w.times (v.recip ha)⟩
      have hb : b = 0 := by simpa using (w.value H.left).unique (hz.times (v.value H.left))
      obtain ⟨l,m,k,vl,e,_⟩ := H.stripZero v ha
      obtain ⟨p',q',b',wp,g,_⟩ := H.stripZero w hb
      have hl : l ≠ 0 := by intro h; apply hd; rw [e,h,mul_zero]
      have ep : z*l = p' := by
        apply mul_left_cancel₀ H.dx.ne
        rw [← g,e]
        ring
      obtain ⟨s,hs,es⟩ := ih l hl ⟨m,k,vl⟩ (by rw [ep]; exact ⟨q',b',wp⟩)
      obtain ⟨r,hr,er⟩ := H.dx.factor
      exact ⟨r*s,hr.times hs,by rw [e,es,er,pow_succ]; ring⟩
  obtain ⟨d,hd,v,w⟩ := clear y u hg
  exact hd (separated d (fun n => aux n d hd v w))

omit H in
lemma transfer_poly (h : Pair x y u t r a) (P : Polynomial K) :
    ∃ b, Pair x y u (ι P) (aeval r P) b := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨_,v⟩ := hp
    obtain ⟨_,w⟩ := hq
    rw [map_add,map_add]
    exact ⟨_,v.plus w⟩
  | monomial n b =>
    have pow : Pair x y u (t^n) (r^n) (a^n) := by
      induction n with
      | zero => simpa using Pair.scalar (x := x) (y := y) (u := u) (1:K)
      | succ n ih => simp only [pow_succ]; exact ih.times h
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,aeval_C,aeval_X]
    simp only [ι,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
    exact ⟨_,(Pair.scalar b).times pow⟩

lemma transfer (h : Pair x y u t r a) (l : Fin 2) :
    y l = aeval r (x l).num / aeval r (x l).denom := by
  obtain ⟨b,v⟩ := transfer_poly h (x l).num
  obtain ⟨d,w⟩ := transfer_poly h (x l).denom
  have hn := RatFunc.algebraMap_ne_zero (x l).denom_ne_zero
  have hn' : aeval r (x l).denom ≠ 0 := by
    intro e
    rw [e] at w
    apply hn
    apply H.flip.unique w.flip (a := d) (b := 0)
    simpa using Pair.scalar (x := y) (y := x) (u := u) (0:K)
  apply (eq_div_iff hn').mpr
  have e := (div_eq_iff hn).mp (x l).num_div_denom
  have g := (Pair.coord (x := x) (y := y) (u := u) l).times w
  rw [e] at v
  exact H.unique g v


lemma rigid (hr : Pair x y u t r a) (hg : adjoin K (Set.range y) = ⊤) : r = t := by
  have he : adjoin K {r} = ⊤ := by
    apply top_unique
    rw [← hg]
    apply adjoin_le_iff.mpr
    rintro _ ⟨l,rfl⟩
    exact (mem_adjoin_simple_iff K _).mpr ⟨_,_, H.transfer hr l⟩
  have hdeg := RatFunc.finrank_eq_max_natDegree r
  rw [he, IntermediateField.finrank_top] at hdeg
  obtain ⟨hp,hq⟩ := max_le_iff.mp hdeg.symm.le
  obtain ⟨w,hw,e⟩ := H.jet 3 le_rfl hr
  have hdn := RatFunc.algebraMap_ne_zero r.denom_ne_zero
  have hd : ι r.num = r * ι r.denom := (div_eq_iff hdn).mp r.num_div_denom
  have hz : X^3 ∣ X * r.denom - r.num := by
    apply multiple (hw.times (AtZero.poly r.denom).reg)
    rw [map_sub,map_mul,show ι (X : Polynomial K) = t from RatFunc.algebraMap_X,
      hd,← sub_mul,e,mul_assoc]
  have hz' : X * r.denom - r.num = 0 := by
    by_contra hn
    have hdg := (natDegree_le_of_dvd hz hn).trans (natDegree_sub_le _ _)
    rw [natDegree_X_pow,natDegree_X_mul r.denom_ne_zero] at hdg
    omega
  apply mul_right_cancel₀ hdn
  rw [← hd,sub_eq_zero.mp hz' |>.symm, map_mul, RatFunc.algebraMap_X]

theorem equality (hx : adjoin K (Set.range x) = ⊤) (hy : adjoin K (Set.range y) = ⊤) :
    x = y := by
  obtain ⟨r,a,h⟩ := H.saturate AtZero.var (by rw [hx]; trivial)
  have e := H.rigid h hy
  subst r
  funext l
  exact (by simpa only [t,RatFunc.aeval_X_left_eq_algebraMap,RatFunc.num_div_denom] using
    (H.transfer h l).symm)

end Branch
end

lemma base_change {K L : Type} [Field K] [Field L] (f : K →+* L) (u : Fin 2 → K)
    (P : MvPolynomial (Fin 2) K) : MvPolynomial.aeval (fun l => f (u l)) (MvPolynomial.map f P) =
      f (MvPolynomial.aeval u P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ i j => simp only [map_add, i, j]
  | mul_X _ _ i => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, i]

end PairedGerms

open PairedGerms

theorem Conjectures.CenterManuscripts.FieldParamUnique : (by
  classical
  exact let norm := fun {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) (u : Fin 2 → k) (j : Fin 2) (x : Fin 2 → RatFunc k) => MvPolynomial.aeval x p = 0 ∧ IntermediateField.adjoin k (Set.range x) = ⊤ ∧ (∀ a, (x a).denom.eval 0 ≠ 0 ∧ (x a).num.eval 0 = u a * (x a).denom.eval 0) ∧ (Polynomial.X : Polynomial k)^3 ∣ (x j).num - (Polynomial.C (u j) + Polynomial.X) * (x j).denom; ∀ (K : Type) [Field K] [NumberField K] (h : MvPolynomial (Fin 2) K), let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) h; Irreducible f → ∀ (u : Fin 2 → K) (i j : Fin 2), i ≠ j → MvPolynomial.aeval u h = 0 → MvPolynomial.aeval u (MvPolynomial.pderiv i h) ≠ 0 → ∀ x y, norm f (fun a => algebraMap K L (u a)) j x → norm f (fun a => algebraMap K L (u a)) j y → x = y) := by
  intro norm K _ _ h L f _ u i j hij hu hi x y hx hy
  obtain ⟨hx,gx,lx,nx⟩ := hx
  obtain ⟨hy,gy,ly,ny⟩ := hy
  let v := fun l => algebraMap K L (u l)
  have hv : MvPolynomial.aeval v f = 0 := by
    unfold v f
    rw [base_change,hu,map_zero]
  have hv' : MvPolynomial.aeval v (MvPolynomial.pderiv i f) ≠ 0 := by
    unfold v f
    rw [MvPolynomial.pderiv_map,base_change]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hi
  have H := smooth f hij hv hv' hx hy
    (fun l => ⟨_,_,(lx l).1,(lx l).2,(x l).num_div_denom.symm⟩)
    (fun l => ⟨_,_,(ly l).1,(ly l).2,(y l).num_div_denom.symm⟩)
    (normal_of_jet (x j) _ (lx j).1 nx) (normal_of_jet (y j) _ (ly j).1 ny)
  exact H.equality gx gy
