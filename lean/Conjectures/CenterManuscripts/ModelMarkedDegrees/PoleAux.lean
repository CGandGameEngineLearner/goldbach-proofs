import Conjectures.CenterManuscripts.ModelMarkedDegrees.PlaneAux

-- 59069df5ee / FieldParamUnique
section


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

end

-- 59069df5ee / FieldParamNormalize
section



namespace PointedGenerator

noncomputable section
open MvPolynomial IntermediateField
variable {K : Type} [Field K]
abbrev A (K : Type) [Field K] := MvPolynomial (Fin 2) K

variable {P : A K} {u : Fin 2 → K} {x : Fin 2 → RatFunc K} {i j : Fin 2}

/-- A nonmaximal prime containing the plane equation is the curve ideal. -/
lemma curve_ideal (hp : Irreducible P) {I : Ideal (A K)} (hi : I.IsPrime) (hpi : P ∈ I)
    {M : Ideal (A K)} (hm : M.IsPrime) (hlt : I < M) : I = Ideal.span {P} := by
  let J := Ideal.span ({P} : Set (A K))
  have hj : J.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have hJ : (⊥ : Ideal (A K)) < J := bot_lt_iff_ne_bot.mpr
    (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)
  have hji : J ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpi)
  by_contra hn
  have ha := Ideal.height_add_one_le_of_lt_of_isPrime hJ
  have hb := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hji (Ne.symm hn))
  have hc := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have bound : (3 : ℕ∞) ≤ M.height := by
    calc
      _ = (0 : ℕ∞) + 1 + 1 + 1 := by norm_num
      _ ≤ (⊥ : Ideal (A K)).height + 1 + 1 + 1 := by gcongr; exact bot_le
      _ ≤ _ := by grw [ha, hb, hc]
  have dim := (WithBot.coe_le_coe.mpr bound).trans
    (Ideal.height_le_ringKrullDim_of_isPrime (I := M))
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField K), Nat.card_fin] at dim
  norm_num at dim

lemma kernel [IsAlgClosed K] (hp : Irreducible P) (hx : aeval x P = 0)
    (hn : ¬ (IsAlgebraic K (x 0) ∧ IsAlgebraic K (x 1))) :
    RingHom.ker (aeval x : A K →ₐ[K] RatFunc K) = Ideal.span {P} := by
  let I := RingHom.ker (aeval x : A K →ₐ[K] RatFunc K)
  have hi : I.IsPrime := RingHom.ker_isPrime _
  obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal I hi.ne_top
  refine curve_ideal hp hi (RingHom.mem_ker.mpr hx) hm.isPrime (lt_of_le_of_ne hle ?_)
  intro he
  obtain ⟨v,hv⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hm
  have ha (l : Fin 2) : IsAlgebraic K (x l) := by
    have h : X l - C (v l) ∈ I := by
      unfold I
      rw [he,hv,mem_vanishingIdeal_singleton_iff]
      simp
    have hh := RingHom.mem_ker.mp h
    rw [map_sub, aeval_X, aeval_C] at hh
    rw [sub_eq_zero.mp hh]
    exact isAlgebraic_algebraMap _
  exact hn ⟨ha 0,ha 1⟩

/-- Functions of the generic point defined at the marked point, with residue. -/
def Value (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (r : RatFunc K) (a : K) : Prop :=
  ∃ p q : A K, aeval u q ≠ 0 ∧ aeval u p = a * aeval u q ∧
    aeval x p = r * aeval x q

def Compatible (x : Fin 2 → RatFunc K) (u : Fin 2 → K) : Prop :=
  ∀ p : A K, aeval x p = 0 → aeval u p = 0

variable {r s : RatFunc K} {a b : K}

lemma Value.poly (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (p : A K) :
    Value x u (aeval x p) (aeval u p) :=
  ⟨p,1,by simp,by simp,by simp⟩

lemma Value.coord (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (l : Fin 2) :
    Value x u (x l) (u l) := by simpa using Value.poly x u (X l)

lemma Value.const (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (a : K) :
    Value x u (algebraMap _ _ a) a := by simpa using Value.poly x u (C a)

lemma Value.zero : Value x u 0 0 := by simpa using Value.const x u 0

lemma Value.one : Value x u 1 1 := by simpa using Value.const x u 1

lemma Value.plus (h : Value x u r a) (g : Value x u s b) : Value x u (r+s) (a+b) := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  obtain ⟨m,n,hn,hm,hf⟩ := g
  refine ⟨p*n+q*m,q*n,by rw [map_mul]; exact mul_ne_zero hq hn,?_,?_⟩
  · simp only [map_add,map_mul,hp,hm]
    ring
  · simp only [map_add,map_mul,he,hf]
    ring

lemma Value.times (h : Value x u r a) (g : Value x u s b) : Value x u (r*s) (a*b) := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  obtain ⟨m,n,hn,hm,hf⟩ := g
  refine ⟨p*m,q*n,by rw [map_mul]; exact mul_ne_zero hq hn,?_,?_⟩
  · simp only [map_mul,hp,hm]
    ring
  · simp only [map_mul,he,hf]
    ring

lemma Value.minus (h : Value x u r a) (g : Value x u s b) : Value x u (r-s) (a-b) := by
  simpa [sub_eq_add_neg] using h.plus ((Value.const x u (-1)).times g)

lemma Value.nz (h : Value x u r a) (hc : Compatible x u) (ha : a ≠ 0) : r ≠ 0 := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  rintro rfl
  rw [zero_mul] at he
  exact mul_ne_zero ha hq (hp.symm.trans (hc p he))

lemma Value.unique (h : Value x u r a) (g : Value x u r b) (hc : Compatible x u) : a = b := by
  by_contra hn
  exact (h.minus g).nz hc (sub_ne_zero.mpr hn) (sub_self _)

lemma Value.recip (h : Value x u r a) (hc : Compatible x u) (ha : a ≠ 0) :
    Value x u r⁻¹ a⁻¹ := by
  have hr := h.nz hc ha
  obtain ⟨p,q,hq,hp,he⟩ := h
  refine ⟨q,p,by rw [hp]; exact mul_ne_zero ha hq,?_,?_⟩
  · rw [hp,inv_mul_cancel_left₀ ha]
  · rw [he,inv_mul_cancel_left₀ hr]

lemma Value.power (h : Value x u r a) (n : ℕ) : Value x u (r^n) (a^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .one
  | succ _ ih => simp only [pow_succ]; exact ih.times h

lemma Value.aeval_poly (h : Value x u r a) (p : Polynomial K) :
    Value x u (Polynomial.aeval r p) (p.eval a) := by
  induction p using Polynomial.induction_on' with
  | add _ _ i j => rw [map_add,Polynomial.eval_add]; exact i.plus j
  | monomial n d =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact (Value.const x u d).times (h.power n)


abbrev c := algebraMap K (RatFunc K)

structure Center (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (d : RatFunc K) : Prop where
  compat : Compatible x u
  van : Value x u d 0
  nz : d ≠ 0
  strip : ∀ {r a}, Value x u r a → ∃ z b, Value x u z b ∧ r - c a = d*z

lemma center [IsAlgClosed K] (hp : Irreducible P) (hx : aeval x P = 0)
    (hn : ¬ (IsAlgebraic K (x 0) ∧ IsAlgebraic K (x 1))) (hu : aeval u P = 0)
    (hij : i ≠ j) (hi : aeval u (pderiv i P) ≠ 0) : Center x u (x j - c (u j)) := by
  have hc : Compatible x u := by
    intro p h
    have hg : p ∈ RingHom.ker (aeval x : A K →ₐ[K] RatFunc K) := RingHom.mem_ker.mpr h
    rw [kernel hp hx hn] at hg
    obtain ⟨q,eq⟩ := Ideal.mem_span_singleton.mp hg
    rw [eq,map_mul,hu,zero_mul]
  obtain ⟨A,B,ha,e⟩ := PairedGerms.linearize u hij P
  have hv : aeval u A ≠ 0 := ha.symm ▸ hi
  have hA := Value.poly x u A
  have hB := Value.poly x u B
  have hw := ((Value.const x u (-1)).times hB).times (hA.recip hc hv)
  let d := x j - c (u j)
  have hd : Value x u d 0 := by
    simpa [d,c] using (Value.coord x u j).minus (Value.const x u (u j))
  have he : x i - c (u i) = d*(c (-1)*aeval x B*(aeval x A)⁻¹) := by
    have e' := congrArg (aeval x) e
    simp only [map_sub,map_add,map_mul,aeval_C,aeval_X,hx,hu,map_zero,sub_zero] at e'
    have hn' := hA.nz hc hv
    simp only [d,c,map_neg,map_one]
    field_simp
    linear_combination -e'
  have hz : d ≠ 0 := by
    intro h
    have hr (l : Fin 2) : IsAlgebraic K (x l) := by
      have hh : x l = c (u l) := by
        rcases PairedGerms.two_coords hij l with rfl | rfl
        · rw [h,zero_mul] at he
          exact sub_eq_zero.mp he
        · exact sub_eq_zero.mp h
      rw [hh]
      exact isAlgebraic_algebraMap _
    exact hn ⟨hr 0,hr 1⟩
  have split (p : PointedGenerator.A K) :
      ∃ s b, Value x u s b ∧ aeval x p - c (aeval u p) = d*s := by
    obtain ⟨D,E,_,ef⟩ := PairedGerms.linearize u hij p
    refine ⟨_,_, (hw.times (Value.poly x u D)).plus (Value.poly x u E),?_⟩
    have z := congrArg (aeval x) ef
    simp only [map_sub,map_add,map_mul,aeval_C,aeval_X] at z
    rw [z,he,mul_assoc,← mul_add]
  refine ⟨hc,hd,hz,?_⟩
  rintro r a ⟨p,q,hq,hp,hr⟩
  obtain ⟨s,b,hs,es⟩ := split p
  obtain ⟨t,z,ht,et⟩ := split q
  refine ⟨_,_, (hs.minus ((Value.const x u a).times ht)).times ((Value.poly x u q).recip hc hq),?_⟩
  have hq' := (Value.poly x u q).nz hc hq
  rw [hp,map_mul] at es
  change r - c a = d*((s-c a*t)*(aeval x q)⁻¹)
  field_simp
  linear_combination es - c a * et - hr


variable {d : RatFunc K}
def Deep (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (d r : RatFunc K) : Prop :=
  ∀ n : ℕ, ∃ s b, Value x u s b ∧ r = d^n*s

def Order (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (d r : RatFunc K) : Prop :=
  ∃ n : ℕ, ∃ s b, Value x u s b ∧ b ≠ 0 ∧ r = d^n*s

lemma deep_zero : Deep x u d 0 := fun n => ⟨0,0,.zero,by simp⟩

lemma Order.times (h : Order x u d r) (g : Order x u d s) : Order x u d (r*s) := by
  obtain ⟨n,t,b,ht,hb,rfl⟩ := h
  obtain ⟨m,v,a,hv,ha,rfl⟩ := g
  exact ⟨n+m,t*v,b*a,ht.times hv,mul_ne_zero hb ha,by rw [pow_add]; ring⟩

/-- An ideal formed by polynomials whose images vanish to every order. -/
def flat (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (d : RatFunc K) : Ideal (A K) := by
  refine ⟨⟨⟨{p | Deep x u d (aeval x p)}, ?_⟩, ?_⟩, ?_⟩
  · intro p q hp hq n
    obtain ⟨s,a,hs,hp⟩ := hp n
    obtain ⟨t,b,ht,hq⟩ := hq n
    exact ⟨_,_,hs.plus ht,by rw [map_add,hp,hq,mul_add]⟩
  · change Deep x u d (aeval x 0)
    rw [map_zero]
    exact deep_zero
  · intro p q hq n
    obtain ⟨t,b,ht,hq⟩ := hq n
    exact ⟨_,_,(Value.poly x u p).times ht,by rw [smul_eq_mul,map_mul,hq]; ring⟩

namespace Center
variable (H : Center x u d)
include H

lemma finite_order (v : Value x u r a) (hn : ¬ Deep x u d r) : Order x u d r := by
  by_contra hf
  apply hn
  intro n
  induction n generalizing r a with
  | zero => exact ⟨r,a,v,by simp⟩
  | succ n ih =>
    have ha : a = 0 := by
      by_contra h
      exact hf ⟨0,r,a,v,h,by simp⟩
    obtain ⟨s,b,hs,e⟩ := H.strip v
    rw [ha,map_zero,sub_zero] at e
    have hn' : ¬ Deep x u d s := by
      intro hh
      apply hn
      intro n
      obtain ⟨t,c,ht,g⟩ := hh n
      exact ⟨_,_,H.van.times ht,by rw [e,g]; ring⟩
    have hf' : ¬ Order x u d s := by
      rintro ⟨m,t,c,ht,hc,g⟩
      exact hf ⟨m+1,t,c,ht,hc,by rw [e,g,pow_succ]; ring⟩
    obtain ⟨t,c,ht,g⟩ := ih hs hn' hf'
    exact ⟨t,c,ht,by rw [e,g,pow_succ]; ring⟩

lemma exclusive (hr : Order x u d r) (hf : Deep x u d r) : False := by
  obtain ⟨n,s,b,hs,hb,e⟩ := hr
  obtain ⟨t,a,ht,g⟩ := hf (n+1)
  rw [e,pow_succ,mul_assoc] at g
  have h := mul_left_cancel₀ (pow_ne_zero n H.nz) g
  rw [h] at hs
  exact hb (by simpa using hs.unique (H.van.times ht) H.compat)

lemma prime : (flat x u d).IsPrime := by
  constructor
  · intro hh
    have hf : (1 : A K) ∈ flat x u d := by rw [hh]; trivial
    change Deep x u d (aeval x 1) at hf
    rw [map_one] at hf
    exact H.exclusive ⟨0,1,1,.one,one_ne_zero,by simp⟩ hf
  · intro p q hpq
    by_contra! hh
    change Deep x u d (aeval x (p*q)) at hpq
    rw [map_mul] at hpq
    exact H.exclusive ((H.finite_order (Value.poly x u p) hh.1).times
      (H.finite_order (Value.poly x u q) hh.2)) hpq

lemma ideal_eq (hp : Irreducible P) (hx : aeval x P = 0)
    (hd : d = x j - c (u j)) : flat x u d = Ideal.span {P} := by
  have hm : (RingHom.ker (aeval u : A K →ₐ[K] K)).IsPrime := RingHom.ker_isPrime _
  refine curve_ideal hp H.prime ?_ hm (lt_of_le_not_ge ?_ ?_)
  · change Deep x u d (aeval x P)
    rw [hx]
    exact deep_zero
  · intro p h
    obtain ⟨s,b,v,e⟩ := h 1
    rw [pow_one] at e
    have vv := Value.poly x u p
    rw [e] at vv
    exact RingHom.mem_ker.mpr (by simpa using vv.unique (H.van.times v) H.compat)
  · intro h
    have hg := h (show X j - C (u j) ∈ RingHom.ker (aeval u : A K →ₐ[K] K) from
      RingHom.mem_ker.mpr (by simp))
    change Deep x u d (aeval x (X j - C (u j))) at hg
    rw [map_sub,aeval_X,aeval_C,← hd] at hg
    exact H.exclusive ⟨1,1,1,.one,one_ne_zero,by simp⟩ hg


lemma local_fraction (hp : Irreducible P) (hx : aeval x P = 0)
    (hd : d = x j - c (u j)) {z : RatFunc K} (hz : z ∈ adjoin K (Set.range x)) :
    (∃ b, Value x u z b) ∨ (∃ b, Value x u z⁻¹ b) := by
  by_cases h : z = 0
  · exact Or.inl ⟨0,h.symm ▸ Value.zero⟩
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_range_iff K x _).mp hz
  have aux (p : A K) (hn : aeval x p ≠ 0) : Order x u d (aeval x p) := by
    apply H.finite_order (Value.poly x u p)
    intro h
    change p ∈ flat x u d at h
    rw [H.ideal_eq hp hx hd] at h
    obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp h
    exact hn (by rw [map_mul,hx,zero_mul])
  obtain ⟨n,s,b,v,hb,e⟩ := aux p (by intro e; exact h (by rw [e,zero_div]))
  obtain ⟨m,t,a,w,ha,g⟩ := aux q (by intro e; exact h (by rw [e,div_zero]))
  have cancel {n m : ℕ} (hle : m ≤ n) {s t a b} (v : Value x u s b) (w : Value x u t a)
      (ha : a ≠ 0) : ∃ c, Value x u ((d^n*s)/(d^m*t)) c := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pow_add,mul_assoc,mul_div_mul_left _ _ (pow_ne_zero m H.nz),div_eq_mul_inv]
    exact ⟨_, ((H.van.power k).times v).times (w.recip H.compat ha)⟩
  rw [e,g,inv_div]
  rcases le_total m n with hm|hn
  · exact Or.inl (cancel hm v w ha)
  · exact Or.inr (cancel hn w v hb)

omit H in
lemma invert (z : RatFunc K) : adjoin K {z⁻¹} = adjoin K {z} := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr ((adjoin K {z}).inv_mem (mem_adjoin_simple_self K z))
  · apply adjoin_simple_le_iff.mpr
    simpa using (adjoin K {z⁻¹}).inv_mem (mem_adjoin_simple_self K z⁻¹)

lemma generator (hp : Irreducible P) (hx : aeval x P = 0) (hd : d = x j - c (u j)) :
    ∃ z, Value x u z 0 ∧ adjoin K (Set.range x) = adjoin K {z} := by
  let E := adjoin K (Set.range x)
  let g := RatFunc.Luroth.generator E
  have hg : E = adjoin K {g} := RatFunc.Luroth.eq_adjoin_generator
  have mem : g ∈ E := hg.symm ▸ mem_adjoin_simple_self K g
  have aux : ∃ t b, Value x u t b ∧ E = adjoin K {t} := by
    rcases H.local_fraction hp hx hd mem with ⟨b,v⟩|⟨b,v⟩
    · exact ⟨g,b,v,hg⟩
    · exact ⟨_,_,v,hg.trans (invert g).symm⟩
  obtain ⟨t,b,v,he⟩ := aux
  refine ⟨t+c (-b), by simpa using v.plus (Value.const x u (-b)), ?_⟩
  exact he.trans (adjoin_simple_add_algebraMap t (-b)).symm

lemma transcendental (hd : d = x j - c (u j)) {z : RatFunc K}
    (he : adjoin K (Set.range x) = adjoin K {z}) : Transcendental K z := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨b,hb⟩
  have hm : d ∈ adjoin K (Set.range x) := by
    rw [hd]
    exact (adjoin K (Set.range x)).sub_mem (subset_adjoin K _ ⟨j,rfl⟩)
      ((adjoin K (Set.range x)).algebraMap_mem _)
  rw [he,hb,← RatFunc.algebraMap_eq_C,adjoin_simple_eq_bot_iff.mpr
    ((⊥ : IntermediateField K (RatFunc K)).algebraMap_mem b)] at hm
  obtain ⟨a,ha⟩ := mem_bot.mp hm
  have vv := Value.const x u a
  rw [ha] at vv
  exact H.nz (by rw [← ha,vv.unique H.van H.compat,map_zero])

end Center


variable {z : RatFunc K}

def substGen (z : RatFunc K) (hz : Transcendental K z) : RatFunc K →ₐ[K] RatFunc K :=
  (adjoin K {z}).val.comp (RatFunc.algEquivOfTranscendental z hz).toAlgHom

lemma subst_X (hz : Transcendental K z) : substGen z hz RatFunc.X = z :=
  RatFunc.algEquivOfTranscendental_X z hz

lemma subst_poly (hz : Transcendental K z) (p : Polynomial K) :
    substGen z hz (algebraMap (Polynomial K) (RatFunc K) p) = Polynomial.aeval z p := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algHom_apply, subst_X]

lemma subst_range (hz : Transcendental K z) :
    Set.range (substGen z hz) = (adjoin K {z} : Set (RatFunc K)) := by
  ext s
  constructor
  · rintro ⟨r,rfl⟩
    exact (RatFunc.algEquivOfTranscendental z hz r).property
  · intro h
    obtain ⟨r,e⟩ := (RatFunc.algEquivOfTranscendental z hz).surjective ⟨s,h⟩
    exact ⟨r, congrArg Subtype.val e⟩

lemma Value.mem (h : Value x u r a) (hc : Compatible x u) :
    r ∈ adjoin K (Set.range x) := by
  obtain ⟨p,q,hq,_,he⟩ := h
  have hq' : aeval x q ≠ 0 := fun e => hq (hc q e)
  exact (mem_adjoin_range_iff K x _).mpr ⟨p,q,(eq_div_iff hq').mpr he.symm⟩

lemma regular (hc : Compatible x u) (hz : Transcendental K z) (vz : Value x u z 0)
    (v : Value x u (substGen z hz r) a) :
    r.denom.eval 0 ≠ 0 ∧ r.num.eval 0 = a * r.denom.eval 0 := by
  have hdn := RatFunc.algebraMap_ne_zero r.denom_ne_zero
  have he := congrArg (substGen z hz) ((div_eq_iff hdn).mp r.num_div_denom)
  rw [map_mul,subst_poly,subst_poly] at he
  have vv := vz.aeval_poly r.num
  rw [he] at vv
  have h := vv.unique (v.times (vz.aeval_poly r.denom)) hc
  refine ⟨?_,h⟩
  intro hn
  have hn' : r.num.eval 0 = 0 := by rw [h,hn,mul_zero]
  exact (r.isCoprime_num_denom.map (Polynomial.evalRingHom 0)).ne_zero_or_ne_zero.elim
    (fun g => g hn') (fun g => g hn)

lemma vanishes (hc : Compatible x u) (hz : Transcendental K z) (vz : Value x u z 0)
    (v : Value x u r 0) (hm : r ∈ adjoin K {z}) :
    ∃ s a, Value x u s a ∧ r = z*s := by
  rw [← SetLike.mem_coe, ← subst_range hz] at hm
  obtain ⟨q,rfl⟩ := hm
  obtain ⟨hd,hn⟩ := regular hc hz vz v
  rw [zero_mul] at hn
  have h : Polynomial.X ∣ q.num := by
    simpa using (Polynomial.dvd_iff_isRoot (p := q.num) (a := (0:K))).mpr hn
  obtain ⟨p,hp⟩ := h
  refine ⟨_,_,(vz.aeval_poly p).times ((vz.aeval_poly q.denom).recip hc hd),?_⟩
  have e : substGen z hz q = Polynomial.aeval z q.num / Polynomial.aeval z q.denom :=
    RatFunc.algEquivOfTranscendental_apply z hz q
  rw [e,hp,map_mul,Polynomial.aeval_X,div_eq_mul_inv,mul_assoc]

lemma mobius (z : RatFunc K) (a b : K) (ha : a ≠ 0) (hn : c a + c b*z ≠ 0) :
    adjoin K {z} = adjoin K {z / (c a+c b*z)} := by
  let w := z / (c a+c b*z)
  let E := adjoin K {w}
  have hw := mem_adjoin_simple_self K w
  have ha' : c a ≠ 0 := (map_ne_zero_iff (c (K := K)) (c (K := K)).injective).mpr ha
  have e : 1 - c b*w = c a / (c a+c b*z) := by
    unfold w
    field_simp
    ring
  have hz : z = c a * w / (1 - c b*w) := by
    rw [e]
    unfold w
    field_simp
    rw [mul_div_cancel_right₀ _ (by rwa [mul_comm z])]
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr
    change z ∈ E
    rw [hz]
    exact E.div_mem (E.mul_mem (E.algebraMap_mem a) hw)
      (E.sub_mem E.one_mem (E.mul_mem (E.algebraMap_mem b) hw))
  · apply adjoin_simple_le_iff.mpr
    let F := adjoin K {z}
    have h := mem_adjoin_simple_self K z
    exact F.div_mem h (F.add_mem (F.algebraMap_mem a) (F.mul_mem (F.algebraMap_mem b) h))

lemma normalize (H : Center x u d) (hd : d = x j - c (u j))
    (vz : Value x u z 0) (he : adjoin K (Set.range x) = adjoin K {z}) :
    ∃ w, Value x u w 0 ∧ adjoin K (Set.range x) = adjoin K {w} ∧
      ∃ s a, Value x u s a ∧ d - w = w^3*s := by
  have hz := H.transcendental hd he
  obtain ⟨v,a,hv,ez⟩ := H.strip vz
  rw [map_zero,sub_zero] at ez
  obtain ⟨t,b,ht,ev⟩ := H.strip hv
  obtain ⟨l,k,hl,et⟩ := H.strip ht
  obtain ⟨m,n,hm,em⟩ := vanishes H.compat hz vz H.van (he ▸ H.van.mem H.compat)
  have one : v*m = 1 := by
    apply mul_left_cancel₀ H.nz
    rw [← mul_assoc,← ez,← em,mul_one]
  have ha : a ≠ 0 := by
    have g := hv.times hm
    rw [one] at g
    exact left_ne_zero_of_mul (by rw [g.unique .one H.compat]; exact one_ne_zero)
  let B := b/a
  let D := c a+c B*z
  have vd : Value x u D a := by
    simpa [D,c] using (Value.const x u a).plus ((Value.const x u B).times vz)
  have nd := vd.nz H.compat ha
  let w := z/D
  have vw : Value x u w 0 := by
    simpa [w,div_eq_mul_inv] using vz.times (vd.recip H.compat ha)
  have ew := he.trans (mobius z a B ha nd)
  refine ⟨w,vw,ew,?_⟩
  obtain ⟨r,p,vr,er⟩ := vanishes H.compat (H.transcendental hd ew) vw H.van
    (ew ▸ H.van.mem H.compat)
  have Hb : c B * c a = c b := by rw [← map_mul,show B*a = b from div_mul_cancel₀ b ha]
  have e : d - w = d^3*((c B*t-l)*D⁻¹) := by
    unfold w
    apply mul_right_cancel₀ nd
    rw [sub_mul,div_mul_cancel₀ _ nd,mul_assoc,mul_assoc,inv_mul_cancel₀ nd,mul_one]
    unfold D
    linear_combination (d*c B-1)*ez + (d^2*c B-d)*ev - d^2*et + d^2*Hb
  exact ⟨_,_, (vr.power 3).times (((Value.const x u B).times ht).minus hl |>.times
    (vd.recip H.compat ha)), by rw [e,er,mul_pow]; ring⟩


lemma jet {p s : RatFunc K} (a : K) (hs : PairedGerms.Reg s)
    (e : p - c a - RatFunc.X = RatFunc.X^3*s) :
    Polynomial.X^3 ∣ p.num - (Polynomial.C a + Polynomial.X)*p.denom := by
  apply PairedGerms.multiple (hs.times (PairedGerms.AtZero.poly p.denom).reg)
  have hdn := RatFunc.algebraMap_ne_zero p.denom_ne_zero
  have eh := (div_eq_iff hdn).mp p.num_div_denom
  simp only [PairedGerms.ι, PairedGerms.t, map_sub, map_mul, map_add,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X, eh]
  change p * PairedGerms.ι p.denom - (c a + RatFunc.X)*PairedGerms.ι p.denom =
    RatFunc.X^3*(s*PairedGerms.ι p.denom)
  linear_combination PairedGerms.ι p.denom * e

theorem pointed [IsAlgClosed K] (hp : Irreducible P) (hx : aeval x P = 0)
    (hn : ¬ (IsAlgebraic K (x 0) ∧ IsAlgebraic K (x 1))) (hu : aeval u P = 0)
    (hij : i ≠ j) (hi : aeval u (pderiv i P) ≠ 0) :
    ∃ y : Fin 2 → RatFunc K, aeval y P = 0 ∧ adjoin K (Set.range y) = ⊤ ∧
      (∀ l, (y l).denom.eval 0 ≠ 0 ∧ (y l).num.eval 0 = u l * (y l).denom.eval 0) ∧
      Polynomial.X^3 ∣ (y j).num - (Polynomial.C (u j) + Polynomial.X)*(y j).denom := by
  have H := center hp hx hn hu hij hi
  obtain ⟨z,vz,he⟩ := H.generator hp hx (j := j) rfl
  obtain ⟨w,vw,ew,s,b,vs,es⟩ := normalize H (j := j) rfl vz he
  have hw := H.transcendental (j := j) rfl ew
  let e := substGen w hw
  have hr : ∀ t ∈ adjoin K (Set.range x), ∃ r, e r = t := by
    intro t ht
    change t ∈ Set.range (substGen w hw)
    rw [subst_range, ← ew]
    exact ht
  choose y hy using fun l => hr (x l) (subset_adjoin K _ ⟨l,rfl⟩)
  refine ⟨y,?_,?_,?_,?_⟩
  · apply (show Function.Injective e from e.injective)
    rw [← AlgHom.comp_apply,comp_aeval,funext hy,hx,map_zero]
  · apply IntermediateField.map_injective e
    have he' : e ∘ y = x := funext hy
    rw [adjoin_map,← Set.range_comp,he',ew,← RatFunc.adjoin_X,adjoin_map,Set.image_singleton]
    rw [show e RatFunc.X = w from subst_X hw]
  · intro l
    apply regular H.compat hw vw
    rw [show substGen w hw (y l) = x l from hy l]
    exact Value.coord _ _ _
  · obtain ⟨q,rfl⟩ := hr s (vs.mem H.compat)
    obtain ⟨hd,hq⟩ := regular H.compat hw vw vs
    have hq' : PairedGerms.AtZero q b := ⟨_,_,hd,hq,q.num_div_denom.symm⟩
    apply jet _ hq'.reg
    apply (show Function.Injective e from e.injective)
    rw [map_sub,map_sub,hy,show c (u j) = algebraMap K (RatFunc K) (u j) from rfl,
      e.commutes,show e RatFunc.X = w from subst_X hw,map_mul,map_pow,show e RatFunc.X = w from subst_X hw]
    exact es

end
end PointedGenerator

theorem Conjectures.CenterManuscripts.FieldParamNormalize : (by
  classical
  exact let family := fun {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) (x : Fin 2 → RatFunc k) => MvPolynomial.aeval x p = 0 ∧ ¬ (IsAlgebraic k (x 0) ∧ IsAlgebraic k (x 1)); let norm := fun {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) (u : Fin 2 → k) (j : Fin 2) (x : Fin 2 → RatFunc k) => MvPolynomial.aeval x p = 0 ∧ IntermediateField.adjoin k (Set.range x) = ⊤ ∧ (∀ a, (x a).denom.eval 0 ≠ 0 ∧ (x a).num.eval 0 = u a * (x a).denom.eval 0) ∧ (Polynomial.X : Polynomial k)^3 ∣ (x j).num - (Polynomial.C (u j) + Polynomial.X) * (x j).denom; ∀ (K : Type) [Field K] [NumberField K] (h : MvPolynomial (Fin 2) K), let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) h; Irreducible f → ∀ (u : Fin 2 → K) (i j : Fin 2), i ≠ j → MvPolynomial.aeval u h = 0 → MvPolynomial.aeval u (MvPolynomial.pderiv i h) ≠ 0 → (∃ y, family f y) → ∃ x, norm f (fun a => algebraMap K L (u a)) j x) := by
  intro family norm K _ _ h L f hf u i j hij hu hi hpar
  obtain ⟨x,hx,hn⟩ := hpar
  let v := fun l => algebraMap K L (u l)
  have hv : MvPolynomial.aeval v f = 0 := by
    unfold v f
    rw [PairedGerms.base_change,hu,map_zero]
  have hv' : MvPolynomial.aeval v (MvPolynomial.pderiv i f) ≠ 0 := by
    unfold v f
    rw [MvPolynomial.pderiv_map,PairedGerms.base_change]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hi
  exact PointedGenerator.pointed hf hx hn hv hij hv'

end

-- 59069df5ee / FieldPoleCubicGenerators
section



open Conjectures.CenterManuscripts.PlaneHighAux Polynomial

namespace PoleFiltration

abbrev Place (K F : Type) [Field K] [Field F] [Algebra K F] :=
  {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ z : F, z ∈ v ∨ z⁻¹ ∈ v}

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem dimension [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] : dimensionOne K F := by
  have base : IsTranscendenceBasis K (fun _ : Unit => (RatFunc.X : RatFunc K)) := by
    refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
      ⟨algebraicIndependent_unique_type_iff.mpr RatFunc.transcendental_X, ?_⟩
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, Set.range_const, RatFunc.adjoin_X]
    infer_instance
  intro x ht z
  have ind : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have h := (ind.isTranscendenceBasis_of_trdeg_le_of_finite
    (base.algebraMap_comp (A := F)).cardinalMk_eq_trdeg.ge).isAlgebraic_field
  rw [Set.range_const] at h
  exact h.1 z

variable (v : Place K F)

def away (x : F) := ∀ w : Place K F, w ≠ v → x ∈ w.1

theorem zeroChart (z : F) : regular K 0 z ↔ IsAlgebraic K z := by
  have e : Algebra.adjoin K ({0} : Set F) = ⊥ :=
    bot_unique (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (zero_mem _)))
  rw [regular_adjoin]
  suffices ∀ A : Subalgebra K F, A = ⊥ → (IsIntegral A z ↔ IsAlgebraic K z) from this _ e
  rintro _ rfl
  refine ⟨fun h => Subalgebra.isAlgebraic_of_isAlgebraic_bot h.isAlgebraic, fun h => ?_⟩
  exact h.isIntegral.tower_top

theorem everywhere {z : F} (h : ∀ w : Place K F, z ∈ w.1) : IsAlgebraic K z := by
  apply (zeroChart _).mp
  intro W hW _
  let A : Subalgebra K F := { W.toSubring with algebraMap_mem' := hW }
  by_cases hA : A = ⊤
  · change z ∈ A
    rw [hA]
    trivial
  exact h ⟨A,hA,W.mem_or_inv_mem⟩

theorem regularConst {z : F} (h : IsAlgebraic K z) : z ∈ v.1 :=
  (zeroChart _).mpr h ⟨v.1.toSubring,v.2.2⟩ v.1.algebraMap_mem v.1.zero_mem

theorem residue (φ : v.1 →ₐ[K] K) (z : F) (hz : z ∈ v.1) :
    ∃ c : K, z = algebraMap K F c ∨ (z - algebraMap K F c)⁻¹ ∉ v.1 := by
  let u : v.1 := ⟨z,hz⟩
  refine ⟨φ u, or_iff_not_imp_left.mpr fun h hi => ?_⟩
  have e : (u - algebraMap K v.1 (φ u)) * (⟨_,hi⟩ : v.1) = 1 :=
    Subtype.ext (mul_inv_cancel₀ (sub_ne_zero.mpr h))
  apply_fun φ at e
  simp at e

theorem constants (φ : v.1 →ₐ[K] K) {z : F} (ha : away v z) (hz : z ∈ v.1) :
    ∃ c : K, z = algebraMap K F c := by
  classical
  have h := everywhere (z := z) fun w => if e : w = v then e.symm ▸ hz else ha w e
  obtain ⟨c,hc⟩ := residue v φ z hz
  exact ⟨c,hc.resolve_right fun h' => h' (regularConst v (h.sub (isAlgebraic_algebraMap c)).inv)⟩

def bound (t : F) (n : ℕ) (x : F) := x / t^n ∈ v.1

theorem up {t x : F} (ht : t ∉ v.1) {n} (h : bound v t n x) (m : ℕ) :
    bound v t (n+m) x := by
  have hi := (v.2.2 t).resolve_left ht
  unfold bound
  rw [pow_add, ← div_div,div_eq_mul_inv,← inv_pow]
  exact v.1.mul_mem h (v.1.pow_mem hi _)

theorem clear {t x : F} (ht : t ∉ v.1) (hx : Transcendental K x)
    (ha : away v x) (n : ℕ) (hb : bound v t n x)
    (dim : dimensionOne K F) (z : F) :
    ∃ p : K[X], aeval x p ≠ 0 ∧ away v (aeval x p*z) ∧
      ∃ m : ℕ, bound v t m (aeval x p*z) := by
  obtain ⟨p,hp,hz⟩ := clear_over dim hx z
  refine ⟨p,hp,fun w hw => hz ⟨w.1.toSubring,w.2.2⟩ w.1.algebraMap_mem (ha w hw),?_⟩
  have base : ∀ a ∈ v.1, ∃ k, bound v t k a := fun a h => ⟨0,by simpa [bound]⟩
  let W : ValuationSubring F :=
    { add_mem' := by
        rintro a b ⟨k,hk⟩ ⟨j,hj⟩
        refine ⟨k+j,?_⟩
        rw [bound,add_div]
        exact v.1.add_mem (up v ht hk j) (by rw [add_comm k];exact up v ht hj k)
      carrier := {a | ∃ k, bound v t k a}
      zero_mem' := base _ v.1.zero_mem
      one_mem' := base _ v.1.one_mem
      neg_mem' := by
        rintro a ⟨k,hk⟩
        exact ⟨k,by rw [bound,neg_div]; exact v.1.neg_mem hk⟩
      mul_mem' := by
        rintro a b ⟨k,hk⟩ ⟨j,hj⟩
        exact ⟨k+j,by rw [bound,pow_add,← div_mul_div_comm];exact v.1.mul_mem hk hj⟩
      mem_or_inv_mem' := fun a => (v.2.2 a).imp (base a) (base a⁻¹) }
  exact hz W (fun b => base _ (v.1.algebraMap_mem b)) ⟨n,hb⟩

def uniform (t : F) := t ∉ v.1 ∧ ∀ z ∈ v.1, z⁻¹ ∉ v.1 → z*t ∈ v.1

theorem peel {t : F} (ht : uniform v t) {n : ℕ} {x : F}
    (hb : bound v t (n+1) x) (c : K)
    (hc : x / t^(n+1) = algebraMap K F c ∨ (x / t^(n+1) - algebraMap K F c)⁻¹ ∉ v.1) :
    bound v t n (x - algebraMap K F c * t^(n+1)) := by
  have h0 : t ≠ 0 := fun h => ht.1 (h.symm ▸ v.1.zero_mem)
  rw [bound,show (x - algebraMap K F c * t^(n+1)) / t^n =
    (x/t^(n+1) - algebraMap K F c)*t by field_simp;ring]
  rcases hc with he|he
  · simp [he]
  exact ht.2 _ (v.1.sub_mem hb (v.1.algebraMap_mem _)) he

variable {v}

theorem subB {t x y : F} {n : ℕ} (h : bound v t n x) (k : bound v t n y) :
    bound v t n (x-y) := by rw [bound,sub_div]; exact v.1.sub_mem h k

theorem mulB {t x y : F} {m n : ℕ} (h : bound v t m x) (k : bound v t n y) :
    bound v t (m+n) (x*y) := by
  rw [bound,pow_add,← div_mul_div_comm]
  exact v.1.mul_mem h k

theorem scalB {t x : F} {n : ℕ} (c : K) (h : bound v t n x) :
    bound v t n (algebraMap K F c*x) := by
  rw [bound,mul_div_assoc]
  exact v.1.mul_mem (v.1.algebraMap_mem _) h

structure Lead (v : Place K F) (t : F) (n : ℕ) (x : F) : Prop where
  outside : away v x
  growth : bound v t (n+1) x
  lower : bound v t n (x - t^(n+1))

variable {t x y : F} {m n : ℕ}

theorem fromPole (ht : uniform v t) (a : away v x)
    (b : bound v t (m+1) x) (c : x = t^(m+1) ∨ (x/t^(m+1)-1)⁻¹ ∉ v.1) :
    Lead v t m x := by
  have h0 : t ≠ 0 := fun e => ht.1 (e.symm ▸ v.1.zero_mem)
  refine ⟨a,b,?_⟩
  have e := peel v ht b 1 (by
    rw [map_one]; exact c.imp_left fun h => by rw [h, div_self (pow_ne_zero _ h0)])
  simpa only [map_one,one_mul] using e

theorem Lead.times (u : Lead v t m x) (w : Lead v t n y) (ht : uniform v t) :
    Lead v t (m+n+1) (x*y) := by
  have h0 : t ≠ 0 := fun e => ht.1 (e.symm ▸ v.1.zero_mem)
  refine ⟨fun r hr => r.1.mul_mem (u.outside r hr) (w.outside r hr),?_,?_⟩
  · rw [show m+n+1+1=m+1+(n+1) by omega]
    exact mulB u.growth w.growth
  have bt : bound v t (n+1) (t^(n+1)) := by
    rw [bound,div_self (pow_ne_zero _ h0)]
    exact v.1.one_mem
  have a := mulB u.growth w.lower
  have b := mulB u.lower bt
  rw [show m+1+n=m+n+1 by omega] at a
  rw [show m+(n+1)=m+n+1 by omega] at b
  rw [show x*y-t^(m+n+1+1) = x*(y-t^(n+1))+(x-t^(m+1))*t^(n+1) by ring,
    bound,add_div]
  exact v.1.add_mem a b

theorem reduce (φ : v.1 →ₐ[K] K) (ht : uniform v t)
    (u : Lead v t n x) (a : away v y) (b : bound v t (n+1) y) :
    ∃ c : K, away v (y-algebraMap K F c*x) ∧ bound v t n (y-algebraMap K F c*x) := by
  obtain ⟨c,hc⟩ := residue v φ _ b
  refine ⟨c,fun r hr => r.1.sub_mem (a r hr)
    (r.1.mul_mem (r.1.algebraMap_mem _) (u.outside r hr)),?_⟩
  rw [show y-algebraMap K F c*x = (y-algebraMap K F c*t^(n+1)) -
    algebraMap K F c*(x-t^(n+1)) by ring]
  exact subB (peel v ht b c hc) (scalB c u.lower)

def Gap (v : Place K F) (t : F) := ∀ z, away v z → z-t ∉ v.1

theorem simple (ht : uniform v t) {z : F} (h : z-t ∈ v.1) :
    z / t^1 ∈ v.1 ∧ (z = t^1 ∨ (z / t^1 - 1)⁻¹ ∉ v.1) := by
  have ht0 : t ≠ 0 := fun e => ht.1 (e.symm ▸ v.1.zero_mem)
  have hi := (v.2.2 t).resolve_left ht.1
  rw [pow_one]
  constructor
  · rw [show z/t = (z-t)*t⁻¹ + 1 by field_simp;ring]
    exact v.1.add_mem (v.1.mul_mem h hi) v.1.one_mem
  by_cases he : z=t
  · exact .inl he
  right
  intro hin
  have ne := sub_ne_zero.mpr he
  have e : (z-t)*(z/t - 1)⁻¹ = t := by
    rw [show z/t - 1 = (z-t)/t by field_simp]
    field_simp
  exact ht.1 (e ▸ v.1.mul_mem h hin)

theorem first (φ : v.1 →ₐ[K] K) (ht : uniform v t) (g : Gap v t)
    (a : away v x) (b : bound v t 1 x) : ∃ c : K, x = algebraMap K F c := by
  obtain ⟨c,hc⟩ := residue v φ _ b
  have e : x - algebraMap K F c*t ∈ v.1 := by simpa [bound] using peel v ht (n:=0) b c hc
  by_cases h : c=0
  · exact constants v φ a (by simpa [h] using e)
  exfalso
  apply g (algebraMap K F c⁻¹ * x) (fun w hw => w.1.mul_mem (w.1.algebraMap_mem _) (a w hw))
  have aux := v.1.mul_mem (v.1.algebraMap_mem c⁻¹) e
  rwa [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ h,map_one,one_mul] at aux

noncomputable def form (x y : F) (p q : K[X]) := aeval x p + aeval x q * y

theorem basis (ht : uniform v t) (u : Lead v t 1 x) (w : Lead v t 2 y) (k : ℕ) :
    ∃ p q : K[X], Lead v t (k+1) (form x y p q) := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨X,0,by simpa [form]⟩
  | one => exact ⟨0,1,by simpa [form]⟩
  | more k ih _ =>
    obtain ⟨p,q,h⟩ := ih
    refine ⟨p*X,q*X,?_⟩
    rw [show form x y (p*X) (q*X) = form x y p q * x by simp [form];ring]
    exact h.times u ht

theorem expansion (φ : v.1 →ₐ[K] K) (ht : uniform v t) (g : Gap v t)
    (u : Lead v t 1 x) (w : Lead v t 2 y)
    (k : ℕ) {z : F} (a : away v z) (b : bound v t (k+1) z) :
    ∃ p q : K[X], z = form x y p q := by
  induction k generalizing z with
  | zero =>
    obtain ⟨c,rfl⟩ := first φ ht g a b
    exact ⟨C c,0,by simp [form]⟩
  | succ k ih =>
    obtain ⟨p,q,h⟩ := basis ht u w k
    obtain ⟨c,ha,hb⟩ := reduce φ ht h a b
    obtain ⟨r,s,hr⟩ := ih ha hb
    exact ⟨r+C c*p,s+C c*q,by simp [form] at hr ⊢; linear_combination hr⟩

theorem relation (φ : v.1 →ₐ[K] K) (ht : uniform v t) (g : Gap v t)
    (u : Lead v t 1 x) (w : Lead v t 2 y) :
    ∃ a b c d e : K, y^2 + algebraMap K F a*x*y + algebraMap K F b*y =
      x^3 + algebraMap K F c*x^2 + algebraMap K F d*x + algebraMap K F e := by
  have x2 := u.times u ht
  have x3 := x2.times u ht
  have y2 := w.times w ht
  have b6 : bound v t 5 (y*y - x*x*x) := by
    simpa only [sub_sub_sub_cancel_right] using subB y2.lower x3.lower
  have a6 : away v (y*y - x*x*x) :=
    fun r hr => r.1.sub_mem (y2.outside r hr) (x3.outside r hr)
  obtain ⟨a,a5,b5⟩ := reduce φ ht (u.times w ht) a6 b6
  obtain ⟨c,a4,b4⟩ := reduce φ ht x2 a5 b5
  obtain ⟨b,a3,b3⟩ := reduce φ ht w a4 b4
  obtain ⟨d,a2,b2⟩ := reduce φ ht u a3 b3
  obtain ⟨e,he⟩ := first φ ht g a2 b2
  refine ⟨-a,-b,c,d,e,?_⟩
  rw [map_neg,map_neg]
  linear_combination he

end PoleFiltration

open PoleFiltration

theorem Conjectures.CenterManuscripts.FieldPoleCubicGenerators : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; let genus := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank K (A ⧸ B.comap A.subtype); let localParam := fun {K F : Type} [Field K] [Field F] [Algebra K F] (v : V K F) (t : F) => t ∉ v.1 ∧ ∀ z : F, z ∈ v.1 → z⁻¹ ∉ v.1 → z*t ∈ v.1; let pole := fun {K F : Type} [Field K] [Field F] [Algebra K F] (v : V K F) (t : F) (n : ℕ) (x : F) => (∀ w : V K F, w ≠ v → x ∈ w.1) ∧ x / t^n ∈ v.1 ∧ (x = t^n ∨ (x / t^n - 1)⁻¹ ∉ v.1); ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], ∀ v ∈ R K F, ∀ t : F, localParam v t → ¬ (∃ x : F, pole v t 1 x) → ∀ x y : F, pole v t 2 x → pole v t 3 y → Transcendental K x ∧ (∀ z : F, ∃ p q r : Polynomial K, Polynomial.aeval x r ≠ 0 ∧ z * Polynomial.aeval x r = Polynomial.aeval x p + Polynomial.aeval x q * y) ∧ ∃ a b c d e : K, y^2 + algebraMap K F a*x*y + algebraMap K F b*y = x^3 + algebraMap K F c*x^2 + algebraMap K F d*x + algebraMap K F e) := by
  intro P R g loc pole K F _ _ _ _ _ _ _ v hv t ht hgap x y hx hy
  obtain ⟨φ⟩ := (show Nonempty (v.1 →ₐ[K] K) from hv)
  have h : uniform v t := ht
  have G : Gap v t := fun z a b => hgap ⟨z,a,simple h b⟩
  have u : Lead v t 1 x := fromPole h hx.1 hx.2.1 hx.2.2
  have w : Lead v t 2 y := fromPole h hy.1 hy.2.1 hy.2.2
  have tr : Transcendental K x := by
    intro ha
    have b : bound v t 1 x := up v h.1 (n:=0) (by
      simpa [bound] using regularConst v ha) 1
    have h0 : t ≠ 0 := fun e => h.1 (e.symm ▸ v.1.zero_mem)
    have no := subB b u.lower
    rw [bound,sub_sub_cancel,pow_one,show t^(1+1)/t=t by field_simp] at no
    exact h.1 no
  refine ⟨tr,fun z => ?_,relation φ h G u w⟩
  obtain ⟨r,hr,a,n,b⟩ := clear v h.1 tr u.outside 2 u.growth dimension z
  obtain ⟨p,q,e⟩ := expansion φ h G u w n a (up v h.1 b 1)
  exact ⟨p,q,r,hr,(mul_comm _ _).trans e⟩

end

-- 59069df5ee / PlaceUniformizerInverse
section

namespace ModelPlace
open IsDedekindDomain
variable {F : Type} [Field F]

/-- Any nontrivial valuation overring of a Dedekind model is the local
    valuation ring at its centre. -/
theorem center (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A F]
    [IsFractionRing A F] (V : ValuationSubring F) (nt : V ≠ ⊤)
    (incl : ∀ x : A, algebraMap A F x ∈ V) :
    ∃ v : HeightOneSpectrum A, V = (v.valuation F).valuationSubring := by
  let i : A →+* V := (algebraMap A F).codRestrict V incl
  let P := Ideal.comap i (IsLocalRing.maximalIdeal V)
  have invert (a : A) (h : a ∉ P) : (algebraMap A F a)⁻¹ ∈ V := by
    have u : IsUnit (i a) := of_not_not h
    obtain ⟨z,hz⟩ := u.exists_right_inv
    have eq : algebraMap A F a * z.val = 1 := congrArg Subtype.val hz
    rw [← eq_inv_of_mul_eq_one_right eq]
    exact z.property
  have hP : P ≠ ⊥ := by
    intro z
    apply nt
    apply top_unique
    intro x _
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective A x
    have nn : b ∉ P := by simpa [z] using nonZeroDivisors.ne_zero hb
    rw [div_eq_mul_inv]
    exact V.toSubring.mul_mem (incl a) (invert b nn)
  let v : HeightOneSpectrum A := ⟨P,inferInstance,hP⟩
  have le : v.valuationSubringAtPrime F ≤ V := by
    intro x hx
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
      Valuation.mem_valuationSubring_iff] at hx
    obtain ⟨a,b,e⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
    have nz : algebraMap A F b.val ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp
      (nonZeroDivisors.ne_zero (v.asIdeal.primeCompl_le_nonZeroDivisors b.property))
    rw [(eq_div_iff nz).mpr e,div_eq_mul_inv]
    exact V.toSubring.mul_mem (incl a) (invert b.val b.property)
  exact ⟨v,(ValuationSubring.eq_of_le_of_ne_top _ le nt).symm.trans
    v.valuationSubringAtPrime_eq_valuationSubring⟩

lemma parameter (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A F]
    [IsFractionRing A F] (V : ValuationSubring F) (nt : V ≠ ⊤)
    (incl : ∀ x : A, algebraMap A F x ∈ V) :
    ∃ t : F, t ∉ V ∧ ∀ z ∈ V, z⁻¹ ∉ V → z*t ∈ V := by
  obtain ⟨v,rfl⟩ := center A V nt incl
  obtain ⟨π,hπ⟩ := v.valuation_exists_uniformizer F
  refine ⟨π⁻¹,?_,?_⟩
  · rw [Valuation.mem_valuationSubring_iff,map_inv₀,hπ,WithZero.exp_neg,inv_inv,
      ← WithZero.exp_zero,WithZero.exp_le_exp]
    decide
  intro z _ hz
  rw [Valuation.mem_valuationSubring_iff,map_inv₀] at hz
  rw [Valuation.mem_valuationSubring_iff,map_mul,map_inv₀,hπ,WithZero.exp_neg,inv_inv]
  have hn : v.valuation F z ≠ 0 := by intro e; simp [e] at hz
  rw [← WithZero.exp_log hn,← WithZero.exp_add,← WithZero.exp_zero,
    WithZero.exp_le_exp]
  rw [← WithZero.exp_log hn,← WithZero.exp_neg,← WithZero.exp_zero,
    WithZero.exp_le_exp] at hz
  omega

end ModelPlace


namespace ModelPlace

theorem finiteCover (A K : Type) [CommRing A] [IsDedekindDomain A]
    [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    [Algebra A F] [IsScalarTower A K F] (V : ValuationSubring F)
    (nt : V ≠ ⊤) (incl : ∀ x : A, algebraMap A F x ∈ V) :
    ∃ t : F, t ∉ V ∧ ∀ z ∈ V, z⁻¹ ∉ V → z*t ∈ V := by
  let C := integralClosure A F
  have : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain A K F C
  have : IsFractionRing C F :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K F C
  apply parameter C V nt
  intro x
  let i : A →+* V := (algebraMap A F).codRestrict V incl
  let : Algebra A V := i.toAlgebra
  have : IsScalarTower A V F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h : IsIntegral V x.val := IsIntegral.tower_top (R := A) x.property
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  change x.val ∈ V
  rw [← hy]
  exact y.property

lemma extend (A K : Type) [CommRing A] [IsDedekindDomain A]
    [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    (V : ValuationSubring F) (nt : V ≠ ⊤)
    (incl : ∀ x : A, algebraMap K F (algebraMap A K x) ∈ V) :
    ∃ t : F, t ∉ V ∧ ∀ z ∈ V, z⁻¹ ∉ V → z*t ∈ V := by
  let : Algebra A F := ((algebraMap K F).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact finiteCover A K V nt incl

theorem affineChart (K : Type) [Field K] [Algebra ℚ K] [CharZero K]
    {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    [Algebra ℚ F] [IsScalarTower ℚ K F] (V : ValuationSubring F)
    (nt : V ≠ ⊤) (R : Subalgebra ℚ F) (inc : ∀ x ∈ R, x ∈ V)
    (b : K) (gen : IntermediateField.adjoin ℚ ({b} : Set K) = ⊤)
    (hb : algebraMap K F b ∈ R) :
    ∃ t : F, t ∉ V ∧ ∀ z ∈ V, z⁻¹ ∉ V → z*t ∈ V := by
  let A := Algebra.adjoin ℚ ({b} : Set K)
  have : IsPrincipalIdealRing A := by
    unfold A
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective _ (Polynomial.aeval (R := ℚ) b).rangeRestrict_surjective
  have : IsFractionRing A K := by
    apply IsFractionRing.of_field
    intro z
    have hz : z ∈ IntermediateField.adjoin ℚ ({b} : Set K) := by rw [gen]; trivial
    obtain ⟨x,hx,y,hy,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,e⟩
  apply extend A K V nt
  have le : A ≤ R.comap (IsScalarTower.toAlgHom ℚ K F) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hb)
  exact fun x => inc _ (le x.property)

end ModelPlace

theorem Conjectures.CenterManuscripts.PlaceUniformizerInverse : (by
  classical
  exact let V := fun (F : Type) [Field F] [Algebra ℚ F] => {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (F : Type) [Field F] [Algebra ℚ F] => {v : V F | Nonempty (↥v.1 →ₐ[ℚ] ℚ)}; let genus := fun (F : Type) [Field F] [Algebra ℚ F] => let A := Submodule.span ℚ {f : V F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span ℚ {f : V F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank ℚ (A ⧸ B.comap A.subtype); let localParam := fun {F : Type} [Field F] [Algebra ℚ F] (v : V F) (t : F) => t ∉ v.1 ∧ ∀ z : F, z ∈ v.1 → z⁻¹ ∉ v.1 → z*t ∈ v.1; ∀ (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F], ∀ v ∈ R F, ∃ t : F, localParam v t) := by
  classical
  intro V R genus localParam F _ _ _ _ _ v _
  let W : ValuationSubring F := ⟨v.1.toSubring,v.2.2⟩
  have nt : W ≠ ⊤ := by
    intro h
    apply v.2.1
    apply top_unique
    intro z _
    change z ∈ W
    rw [h]
    trivial
  let X : RatFunc ℚ := RatFunc.X
  have gen : IntermediateField.adjoin ℚ ({X} : Set (RatFunc ℚ)) = ⊤ := by
    let std (K : Type) [Field K] := (inferInstance : Algebra K (RatFunc K))
    have aux (a : Algebra ℚ (RatFunc ℚ)) :
        @IntermediateField.adjoin ℚ _ (RatFunc ℚ) _ a {X} = ⊤ := by
      rw [Subsingleton.elim a (std ℚ)]
      exact RatFunc.adjoin_X (K := ℚ)
    exact aux _
  rcases v.2.2 (algebraMap (RatFunc ℚ) F X) with h|h
  · exact ModelPlace.affineChart _ W nt v.1 (fun _ hz => hz) X gen h
  have gen' : IntermediateField.adjoin ℚ ({X⁻¹} : Set (RatFunc ℚ)) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have a := (IntermediateField.adjoin ℚ ({X⁻¹} : Set (RatFunc ℚ))).inv_mem
      (IntermediateField.mem_adjoin_simple_self ℚ X⁻¹)
    rwa [inv_inv] at a
  exact ModelPlace.affineChart _ W nt v.1 (fun _ hz => hz) X⁻¹ gen' (by rwa [map_inv₀])

end

-- 59069df5ee / FieldPlaceFinitePoles
section




open IsDedekindDomain

namespace FinitePoleCharts

/- Over an affine chart every proper valuation ring is accounted for by
   the integral closure. Its centre must lie in the support of x. -/
theorem overModel (A K : Type) [CommRing A] [IsDedekindDomain A]
    [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    [Algebra A F] [IsScalarTower A K F] (x : F) :
    {W : ValuationSubring F | W ≠ ⊤ ∧ (∀ a : A, algebraMap A F a ∈ W) ∧ x ∉ W}.Finite := by
  let C := integralClosure A F
  have : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain A K F C
  have : IsFractionRing C F :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K F C
  apply ((HeightOneSpectrum.Support.finite C x).image
    (fun v => (v.valuation F).valuationSubring)).subset
  rintro W ⟨nt, incl, hx⟩
  have extIncl (a : C) : algebraMap C F a ∈ W := by
    let i : A →+* W := (algebraMap A F).codRestrict W incl
    let : Algebra A W := i.toAlgebra
    have : IsScalarTower A W F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hi : IsIntegral W a.val := IsIntegral.tower_top (R := A) a.property
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
    change a.val ∈ W
    rw [← hy]
    exact y.property
  obtain ⟨v,hv⟩ := ModelPlace.center C W nt extIncl
  refine ⟨v, ?_, hv.symm⟩
  rw [hv, Valuation.mem_valuationSubring_iff] at hx
  exact lt_of_not_ge hx

theorem overBase (A L : Type) [CommRing A] [IsDedekindDomain A]
    [Field L] [CharZero L] [Algebra A L] [IsFractionRing A L]
    {F : Type} [Field F] [Algebra L F] [FiniteDimensional L F] (x : F) :
    {W : ValuationSubring F | W ≠ ⊤ ∧ (∀ a : A, algebraMap L F (algebraMap A L a) ∈ W)
      ∧ x ∉ W}.Finite := by
  let : Algebra A F := ((algebraMap L F).comp (algebraMap A L)).toAlgebra
  have : IsScalarTower A L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact overModel A L x

theorem chart (K L : Type) [Field K] [Field L] [CharZero L] [Algebra K L]
    {F : Type} [Field F] [Algebra L F] [FiniteDimensional L F]
    [Algebra K F] [IsScalarTower K L F]
    (b : L) (gen : IntermediateField.adjoin K ({b} : Set L) = ⊤) (x : F) :
    {W : ValuationSubring F | W ≠ ⊤ ∧ (∀ k : K, algebraMap K F k ∈ W) ∧
      algebraMap L F b ∈ W ∧ x ∉ W}.Finite := by
  let A := Algebra.adjoin K ({b} : Set L)
  have : IsPrincipalIdealRing A := by
    unfold A
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective _ (Polynomial.aeval (R := K) b).rangeRestrict_surjective
  have : IsFractionRing A L := by
    apply IsFractionRing.of_field
    intro z
    have hz : z ∈ IntermediateField.adjoin K ({b} : Set L) := by rw [gen]; trivial
    obtain ⟨s,hs,t,ht,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨s,hs⟩,⟨t,ht⟩,e⟩
  apply (overBase A L x).subset
  rintro W ⟨nt, hK, hb, hx⟩
  let R : Subalgebra K F := { W.toSubring with algebraMap_mem' := hK }
  have le : A ≤ R.comap (IsScalarTower.toAlgHom K L F) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hb)
  exact ⟨nt, fun a => le a.property, hx⟩

end FinitePoleCharts

theorem Conjectures.CenterManuscripts.FieldPlaceFinitePoles : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], ∀ x : F, {w : V K F | x ∉ w.1}.Finite) := by
  classical
  intro V K F _ _ _ _ _ _ _ x
  let w : V K F → ValuationSubring F := fun v => ⟨v.1.toSubring, v.2.2⟩
  have inj : Function.Injective w := by
    intro u v h
    apply Subtype.ext
    ext z
    change z ∈ w u ↔ z ∈ w v
    rw [h]
  let X := (RatFunc.X : RatFunc K)
  have gen : IntermediateField.adjoin K ({X} : Set (RatFunc K)) = ⊤ :=
    RatFunc.adjoin_X (K := K)
  have gen' : IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K)) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have h := (IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K))).inv_mem
      (IntermediateField.mem_adjoin_simple_self K X⁻¹)
    rwa [inv_inv] at h
  apply Set.Finite.of_finite_image (f := w) _ inj.injOn
  apply ((FinitePoleCharts.chart K _ X gen x).union
    (FinitePoleCharts.chart K _ X⁻¹ gen' x)).subset
  rintro _ ⟨v,hx,rfl⟩
  have nt : w v ≠ ⊤ := by
    intro h
    apply v.2.1
    apply top_unique
    intro y _
    change y ∈ w v
    rw [h]
    trivial
  rcases v.2.2 (algebraMap (RatFunc K) F X) with h | h
  · exact Or.inl ⟨nt, v.1.algebraMap_mem, h, hx⟩
  · exact Or.inr ⟨nt, v.1.algebraMap_mem, by rw [map_inv₀]; exact h, hx⟩

end

-- 59069df5ee / FieldPolePrincipalParts
section



/- A two-chart proof. Interpolate principal parts on each affine chart. The
difference is regular where the charts overlap. After a power of the coordinate
clears the missing fibre, finite generation of the normalization leaves only
finitely many Laurent monomials modulo functions regular on either chart. -/
namespace CurveParts
open ModelPlace IsDedekindDomain

section Affine

variable {C F : Type} [CommRing C] [IsDedekindDomain C]
  [Field F] [Algebra C F] [IsFractionRing C F]

theorem kill (p : HeightOneSpectrum C) (x : F) :
    ∃ n : ℕ, ∀ a ∈ p.asIdeal ^ n,
      algebraMap C F a * x ∈ (p.valuation F).valuationSubring := by
  let u := p.valuation F x
  refine ⟨u.log.toNat,fun a ha => ?_⟩
  rw [Valuation.mem_valuationSubring_iff,map_mul,p.valuation_of_algebraMap]
  have b := (p.intValuation_le_pow_iff_mem a _).mpr ha
  change p.intValuation a * u ≤ 1
  refine (mul_le_mul_left b u).trans ?_
  by_cases he : u = 0
  · simp [he]
  calc
    _ = WithZero.exp (-(u.log.toNat : ℤ) + u.log) := by
      rw [WithZero.exp_add, WithZero.exp_log he]
    _ ≤ WithZero.exp (0 : ℤ) := WithZero.exp_le_exp.mpr (by omega)
    _ = 1 := WithZero.exp_zero

/-- A multiplier which preserves the class at p and zeroes it at q. -/
theorem separate (p q : HeightOneSpectrum C) (hpq : p ≠ q) (x : F) :
    ∃ a : C, x - algebraMap C F a*x ∈ (p.valuation F).valuationSubring ∧
      algebraMap C F a*x ∈ (q.valuation F).valuationSubring := by
  obtain ⟨m,hm⟩ := kill p x
  obtain ⟨n,hn⟩ := kill q x
  have h : (1:C) ∈ p.asIdeal^m ⊔ q.asIdeal^n := by
    rw [Ideal.isCoprime_iff_sup_eq.mp (p.isCoprime_pow_of_ne q hpq m n)]
    exact Submodule.mem_top
  obtain ⟨d,hd,a,ha,hda⟩ := Submodule.mem_sup.mp h
  refine ⟨a,?_,hn a ha⟩
  simpa [show d = 1-a by rw [← hda,add_sub_cancel_right],sub_mul] using hm d hd

theorem localPart (p : HeightOneSpectrum C) (x : F) :
    ∃ y : F, x-y ∈ (p.valuation F).valuationSubring ∧
      ∀ q : HeightOneSpectrum C, q ≠ p → y ∈ (q.valuation F).valuationSubring := by
  classical
  have adjust (s : Finset (HeightOneSpectrum C)) :
      ∃ a : C, x - algebraMap C F a*x ∈ (p.valuation F).valuationSubring ∧
        ∀ q ∈ s, q ≠ p → algebraMap C F a*x ∈ (q.valuation F).valuationSubring := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | @insert q s _ ih =>
      obtain ⟨a,ha,good⟩ := ih
      by_cases hq : q = p
      · exact ⟨a,ha,by simpa [hq] using good⟩
      obtain ⟨b,hb,hq'⟩ := separate p q (Ne.symm hq) x
      have reg (r : HeightOneSpectrum C) (z : C) :
          algebraMap C F z ∈ (r.valuation F).valuationSubring :=
        (Valuation.mem_valuationSubring_iff _ _).mpr (r.valuation_le_one z)
      refine ⟨a*b,?_,?_⟩
      · rw [map_mul,show x-algebraMap C F a*algebraMap C F b*x =
          (x-algebraMap C F a*x)+algebraMap C F a*(x-algebraMap C F b*x) by ring]
        exact (p.valuation F).valuationSubring.toSubring.add_mem ha
          ((p.valuation F).valuationSubring.toSubring.mul_mem (reg p a) hb)
      intro r hr ne
      rw [map_mul,mul_assoc]
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact (r.valuation F).valuationSubring.toSubring.mul_mem (reg r a) hq'
      rw [mul_left_comm]
      exact (r.valuation F).valuationSubring.toSubring.mul_mem (reg r b) (good r hr ne)
  obtain ⟨a,ha,good⟩ := adjust (HeightOneSpectrum.Support.finite C x).toFinset
  refine ⟨_,ha,fun q hq => ?_⟩
  by_cases h : 1 < q.valuation F x
  · exact good q ((Set.Finite.mem_toFinset _).mpr h) hq
  rw [Valuation.mem_valuationSubring_iff,map_mul]
  exact (mul_le_mul_left (q.valuation_le_one a) _).trans (by rw [one_mul];exact not_lt.mp h)

end Affine

variable {K F : Type} [Field K] [Field F] [Algebra K F]

abbrev Places (K F : Type) [Field K] [Field F] [Algebra K F] :=
  {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}

def placeVal (v : Places K F) : ValuationSubring F := ⟨v.1.toSubring,v.2.2⟩

theorem nt (v : Places K F) : placeVal v ≠ ⊤ := by
  intro h
  apply v.2.1
  apply top_unique
  intro x _
  change x ∈ placeVal v
  rw [h]
  trivial

theorem valInj : Function.Injective (placeVal (K:=K) (F:=F)) := by
  intro v w h
  exact Subtype.ext (Subalgebra.ext fun z => show z ∈ placeVal v ↔ z ∈ placeVal w from h ▸ Iff.rfl)

def reg (K : Type) [Field K] [Algebra K F] (t : F) : Subalgebra K F :=
  { add_mem' := fun ha hb v h => v.1.add_mem (ha v h) (hb v h)
    carrier := {z | ∀ v : Places K F, t ∈ v.1 → z ∈ v.1}
    zero_mem' := fun v _ => v.1.zero_mem
    one_mem' := fun v _ => v.1.one_mem
    mul_mem' := fun ha hb v h => v.1.mul_mem (ha v h) (hb v h)
    algebraMap_mem' := fun c v _ => v.1.algebraMap_mem c }

theorem reg_iff {t z : F} : z ∈ reg K t ↔ ∀ v : Places K F, t ∈ v.1 → z ∈ v.1 := Iff.rfl

def Approx (K : Type) [Field K] [Algebra K F] (t : F) :=
  ∀ v : Places K F, t ∈ v.1 → ∀ x : F, ∃ y : F,
    x-y ∈ v.1 ∧ ∀ w : Places K F, t ∈ w.1 → w ≠ v → y ∈ w.1

def Generates (K : Type) [Field K] [Algebra K F] (t : F) :=
  ∃ s : Finset F, (∀ z ∈ s, z ∈ reg K t) ∧ ∀ M : Submodule K F,
    (∀ z ∈ M, t*z ∈ M) → (∀ z ∈ s, z ∈ M) → ∀ z ∈ reg K t, z ∈ M

/-- Local representatives exist by separating the two centres on the
normalization. No choice of local parameters or residue fields is needed. -/
theorem approxBy (C : Type) [CommRing C] [IsDedekindDomain C]
    [Algebra C F] [IsFractionRing C F] (t : F)
    (inc : ∀ z : C, algebraMap C F z ∈ reg K t) : Approx K t := by
  intro v hv x
  obtain ⟨p,hp⟩ := center C (placeVal v) (nt v) (fun z => reg_iff.mp (inc z) v hv)
  obtain ⟨y,h1,h2⟩ := localPart p x
  refine ⟨y,?_,fun w hw ne => ?_⟩
  · change x-y ∈ placeVal v
    rwa [hp]
  obtain ⟨q,hq⟩ := center C (placeVal w) (nt w) (fun z => reg_iff.mp (inc z) w hw)
  change y ∈ placeVal w
  rw [hq]
  exact h2 q fun e => ne (valInj (hq.trans (e ▸ hp.symm)))

/-- Membership in the normalized affine model can be tested at all
nontrivial valuation rings on the chart. -/
theorem affineReg (C : Type) [CommRing C] [IsDedekindDomain C]
    [Algebra C F] [IsFractionRing C F] {t x : F}
    (inc : ∀ W : ValuationSubring F, (∀ c : C, algebraMap C F c ∈ W) →
       (∀ k : K, algebraMap K F k ∈ W) ∧ t ∈ W)
    (hx : x ∈ reg K t) : ∃ z : C, algebraMap C F z = x := by
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one F x
  intro p
  let W := (p.valuation F).valuationSubring
  obtain ⟨hK,ht⟩ := inc W fun c => (Valuation.mem_valuationSubring_iff _ _).mpr (p.valuation_le_one c)
  let A : Subalgebra K F := {W.toSubring with algebraMap_mem' := hK}
  rw [← Valuation.mem_valuationSubring_iff]
  change x ∈ A
  by_cases e : A = ⊤
  · rw [e];trivial
  exact reg_iff.mp hx ⟨A,e,W.mem_or_inv_mem⟩ ht

theorem stable {L : Type} [Field L] [Algebra K L] [Algebra L F] [IsScalarTower K L F]
    {b : L} (M : Submodule K F) (hM : ∀ z ∈ M, algebraMap L F b * z ∈ M)
    {a : L} (ha : a ∈ Algebra.adjoin K ({b} : Set L)) :
    ∀ z ∈ M, algebraMap L F a * z ∈ M := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => rwa [Set.mem_singleton_iff.mp ha]
  | algebraMap k =>
    intro z hz
    rw [← IsScalarTower.algebraMap_apply K L F,← Algebra.smul_def]
    exact M.smul_mem _ hz
  | add a b _ _ h g =>
    intro z hz
    rw [map_add,add_mul]
    exact M.add_mem (h z hz) (g z hz)
  | mul a b _ _ h g =>
    intro z hz
    rw [map_mul,mul_assoc]
    exact h _ (g z hz)

theorem affine {L : Type} [Field L] [CharZero L] [Algebra K L]
    [Algebra L F] [FiniteDimensional L F] [IsScalarTower K L F]
    (b : L) (gen : IntermediateField.adjoin K ({b} : Set L) = ⊤) :
    Approx K (algebraMap L F b) ∧ Generates K (algebraMap L F b) := by
  classical
  let A := Algebra.adjoin K ({b} : Set L)
  have : IsPrincipalIdealRing A := by
    unfold A
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective _ (Polynomial.aeval (R := K) b).rangeRestrict_surjective
  have : IsFractionRing A L := by
    apply IsFractionRing.of_field
    intro z
    have hz : z ∈ IntermediateField.adjoin K ({b} : Set L) := by rw [gen];trivial
    obtain ⟨x,hx,y,hy,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,e⟩
  have : IsScalarTower A L F := inferInstance
  let C := integralClosure A F
  have : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain A L F C
  have : IsFractionRing C F := IsIntegralClosure.isFractionRing_of_finite_extension A L F C
  have : Module.Finite A C := IsIntegralClosure.finite A L F C
  have inside (z : C) : algebraMap C F z ∈ reg K (algebraMap L F b) := by
    rw [reg_iff]
    intro v hv
    have le : A ≤ v.1.comap (IsScalarTower.toAlgHom K L F) :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hv)
    let V := placeVal v
    let i : A →+* V := (algebraMap A F).codRestrict V (fun a => le a.property)
    let : Algebra A V := i.toAlgebra
    have : IsScalarTower A V F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h : IsIntegral V z.val := IsIntegral.tower_top (R := A) z.property
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
    change z.val ∈ V
    rw [← hy]
    exact y.property
  refine ⟨approxBy C _ inside, ?_⟩
  obtain ⟨s,hs⟩ := (Module.Finite.fg_top (R := A) (M := C))
  refine ⟨s.image (algebraMap C F),?_,?_⟩
  · intro z hz
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hz
    exact inside c
  intro M hM hG z hz
  have base (W : ValuationSubring F) (h : ∀ c : C, algebraMap C F c ∈ W) :
      (∀ k : K, algebraMap K F k ∈ W) ∧ algebraMap L F b ∈ W := by
    have a (r : A) : algebraMap L F r.val ∈ W := by
      change algebraMap A F r ∈ W
      rw [IsScalarTower.algebraMap_apply A C F]
      exact h _
    refine ⟨fun k => ?_,a ⟨b,Algebra.subset_adjoin (Set.mem_singleton b)⟩⟩
    rw [IsScalarTower.algebraMap_apply K L F]
    exact a ⟨_,A.algebraMap_mem k⟩
  obtain ⟨c,rfl⟩ := affineReg C base hz
  clear hz
  have hc : c ∈ Submodule.span A (↑s : Set C) := by rw [hs]; trivial
  induction hc using Submodule.span_induction with
  | mem y hy => exact hG _ (Finset.mem_image_of_mem _ hy)
  | zero => simp
  | add x y _ _ hx hy => exact M.add_mem hx hy
  | smul r x _ hx =>
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A C F]
    exact stable M hM r.property _ hx

def parts (K F : Type) [Field K] [Field F] [Algebra K F] :=
  {f : Places K F → F | {v | f v ∉ v.1}.Finite}

theorem interpolate {t : F} (h : Approx K t) (f : Places K F → F) (hf : f ∈ parts K F) :
    ∃ c : F, ∀ v : Places K F, t ∈ v.1 → f v - c ∈ v.1 := by
  classical
  have hf' : {v | f v ∉ v.1}.Finite := hf
  let s := hf'.toFinset
  have split (v : Places K F) : ∃ c : F, (t ∈ v.1 → f v - c ∈ v.1) ∧
      ∀ w : Places K F, t ∈ w.1 → w ≠ v → c ∈ w.1 := by
    by_cases e : t ∈ v.1
    · obtain ⟨c,b,g⟩ := h v e (f v)
      exact ⟨c,fun _ => b,g⟩
    exact ⟨0,fun he => (e he).elim,fun w _ _ => w.1.zero_mem⟩
  choose g good away using split
  refine ⟨∑ v ∈ s, g v,fun v hv => ?_⟩
  by_cases e : v ∈ s
  · rw [← Finset.add_sum_erase s g e,← sub_sub]
    exact v.1.sub_mem (good v hv) (v.1.sum_mem fun w hw =>
      away w v hv (Finset.mem_erase.mp hw).1.symm)
  have fv : f v ∈ v.1 := by simpa [s] using e
  exact v.1.sub_mem fv (v.1.sum_mem fun w hw => away w v hv fun he => e (he.symm ▸ hw))

def Overlap (K : Type) [Field K] [Algebra K F] (t z : F) :=
  ∀ v : Places K F, t ∈ v.1 → t⁻¹ ∈ v.1 → z ∈ v.1

/-- Inverting t in a valuation ring again gives a valuation ring.
Hence any element regular on the overlap has a local power denominator. -/
theorem localPower {t z : F} (ht : t ≠ 0) (hz : Overlap K t z) (v : Places K F)
    (hv : t ∈ v.1) : ∃ n : ℕ, t^n*z ∈ v.1 := by
  have base (a : F) (h : a ∈ v.1) : ∃ n : ℕ, t^n*a ∈ v.1 := ⟨0,by simpa⟩
  have up {n : ℕ} {a : F} (h : t^n*a ∈ v.1) (m : ℕ) : t^(m+n)*a ∈ v.1 := by
    rw [pow_add,mul_assoc]
    exact v.1.mul_mem (v.1.pow_mem hv m) h
  let R : Subalgebra K F :=
    { add_mem' := by
        rintro a b ⟨n,h⟩ ⟨m,k⟩
        exact ⟨n+m,by rw [mul_add];exact v.1.add_mem (by rw [add_comm]; exact up h m) (up k n)⟩
      carrier := {a | ∃ n : ℕ, t^n*a ∈ v.1}
      zero_mem' := base _ v.1.zero_mem
      one_mem' := base _ v.1.one_mem
      mul_mem' := by
        rintro a b ⟨n,h⟩ ⟨m,k⟩
        exact ⟨n+m,by rw [pow_add,mul_mul_mul_comm]; exact v.1.mul_mem h k⟩
      algebraMap_mem' := fun a => base _ (v.1.algebraMap_mem a) }
  change z ∈ R
  by_cases e : R = ⊤
  · rw [e];trivial
  let w : Places K F := ⟨R,e,fun a => (v.2.2 a).imp (base a) (base a⁻¹)⟩
  exact hz w (base t hv) ⟨1,by simp [ht]⟩

theorem clearPower (poles : ∀ x : F, {v : Places K F | x ∉ v.1}.Finite)
    {t z : F} (ht : t ≠ 0) (hz : Overlap K t z) :
    ∃ n : ℕ, ∀ m ≥ n, t^m*z ∈ reg K t := by
  classical
  have bound (v : Places K F) : ∃ n : ℕ, t ∈ v.1 → t^n*z ∈ v.1 := by
    by_cases hv : t ∈ v.1
    · obtain ⟨n,h⟩ := localPower ht hz v hv
      exact ⟨n,fun _ => h⟩
    exact ⟨0,fun h => (hv h).elim⟩
  choose b hb using bound
  let s := (poles z).toFinset
  refine ⟨s.sup b,fun m hm => reg_iff.mpr fun v hv => ?_⟩
  by_cases he : z ∈ v.1
  · exact v.1.mul_mem (v.1.pow_mem hv _) he
  have mem : v ∈ s := (poles z).mem_toFinset.mpr he
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ((Finset.le_sup mem).trans hm : b v ≤ m)
  rw [add_comm,pow_add,mul_assoc]
  exact v.1.mul_mem (v.1.pow_mem hv _) (hb v hv)

/-- Only finitely many negative shifts of the chosen module generators
survive after quotienting by the two rings of regular functions. -/
theorem finiteWindow (poles : ∀ x : F, {v : Places K F | x ∉ v.1}.Finite)
    {t : F} (ht : t ≠ 0) (hg : Generates K t) :
    ∃ s : Finset F, ∀ M : Submodule K F, (∀ z ∈ s, z ∈ M) →
      (∀ z ∈ reg K t, z ∈ M) → (∀ z ∈ reg K t⁻¹, z ∈ M) →
      ∀ z, Overlap K t z → z ∈ M := by
  classical
  obtain ⟨s,hs,gen⟩ := hg
  have cap (a : F) (ha : a ∈ s) : ∃ n : ℕ, ∀ m ≥ n, t⁻¹^m*a ∈ reg K t⁻¹ :=
    clearPower poles (inv_ne_zero ht) fun v _ hv =>
      reg_iff.mp (hs a ha) v (by rwa [inv_inv] at hv)
  choose! b hb using cap
  let shifts (a : F) := (Finset.range (b a)).image fun n => t⁻¹^n*a
  refine ⟨s.biUnion shifts,fun M hm hl hr z hz => ?_⟩
  let N : Submodule K F :=
    { add_mem' := by
        rintro a c ⟨ha,h⟩ ⟨hc,k⟩
        exact ⟨add_mem ha hc,fun n => by rw [mul_add];exact M.add_mem (h n) (k n)⟩
      carrier := {a | a ∈ reg K t ∧ ∀ n : ℕ, t⁻¹^n*a ∈ M}
      zero_mem' := ⟨zero_mem _,by simp⟩
      smul_mem' := by
        rintro c a ⟨ha,h⟩
        exact ⟨(reg K t).smul_mem ha c,fun n => by rw [mul_smul_comm];exact M.smul_mem _ (h n)⟩ }
  have stableN (a : F) (ha : a ∈ N) : t*a ∈ N := by
    have e : t*a ∈ reg K t := (reg K t).mul_mem (reg_iff.mpr fun _ h => h) ha.1
    refine ⟨e,fun n => ?_⟩
    cases n with
    | zero => simpa using hl _ e
    | succ n =>
      rw [pow_succ,mul_assoc,inv_mul_cancel_left₀ ht]
      exact ha.2 n
  have inc (a : F) (ha : a ∈ s) : a ∈ N := by
    refine ⟨hs a ha,fun n => ?_⟩
    rcases lt_or_ge n (b a) with h|h
    · exact hm _ (Finset.mem_biUnion.mpr ⟨a,ha,
        Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr h,rfl⟩⟩)
    exact hr _ (hb a ha n h)
  obtain ⟨n,hn⟩ := clearPower poles ht hz
  have e := (gen N stableN inc _ (hn n le_rfl)).2 n
  rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero n ht)] at e

theorem finiteSupport {f : Places K F → F} (hf : f ∈ Submodule.span K (parts K F)) :
    {v | f v ∉ v.1}.Finite := by
  induction hf using Submodule.span_induction with
  | mem _ h => exact h
  | zero => simp
  | add f g _ _ hf hg =>
    apply (hf.union hg).subset
    intro v h
    by_contra n
    exact h (v.1.add_mem (by by_contra e;exact n (.inl e)) (by by_contra e;exact n (.inr e)))
  | smul a f _ hf =>
    apply hf.subset
    intro v h e
    exact h (v.1.smul_mem e a)

theorem twoCharts (poles : ∀ x : F, {v : Places K F | x ∉ v.1}.Finite)
    {t : F} (ht : t ≠ 0) (hl : Approx K t) (hr : Approx K t⁻¹) (hg : Generates K t) :
    let A := Submodule.span K (parts K F)
    let B := Submodule.span K {f : Places K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}
    FiniteDimensional K (A ⧸ B.comap A.subtype) := by
  classical
  intro A B
  let N := B.comap A.subtype
  let put : F →ₗ[K] A :=
    { toFun := fun z => ⟨fun v => if t ∈ v.1 then 0 else z, by
        apply Submodule.subset_span
        apply (poles t).subset
        intro v h he
        exact h (by simp [he])⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext v
        change (if t ∈ v.1 then 0 else a+b) = (if t ∈ v.1 then 0 else a) + (if t ∈ v.1 then 0 else b)
        split <;> simp
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext v
        change (if t ∈ v.1 then 0 else c • a) = c • (if t ∈ v.1 then 0 else a)
        split <;> simp }
  let π := N.mkQ.comp put
  have zero (a : A) (c : F) (h : ∀ v, a.val v - c ∈ v.1) : N.mkQ a = 0 :=
    (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.mem_comap.mpr
      (Submodule.subset_span (show a.val ∈ {f : Places K F → F | ∃ c : F, ∀ v, f v-c ∈ v.1} from ⟨c,h⟩)))
  have put_at (x : F) (v : Places K F) : (put x).val v = if t ∈ v.1 then 0 else x := rfl
  obtain ⟨s,hs⟩ := finiteWindow poles ht hg
  let M := Submodule.span K (↑(s.image π) : Set (A ⧸ N))
  have ml (z : F) (hz : z ∈ reg K t) : π z ∈ M := by
    have h : π z = 0 := by
      apply zero _ z
      intro v
      rw [put_at]
      split
      · simpa using v.1.neg_mem (reg_iff.mp hz v ‹_›)
      simp
    rw [h]
    exact M.zero_mem
  have mr (z : F) (hz : z ∈ reg K t⁻¹) : π z ∈ M := by
    have h : π z = 0 := by
      apply zero _ 0
      intro v
      rw [put_at,sub_zero]
      split
      · exact v.1.zero_mem
      exact reg_iff.mp hz v ((v.2.2 t).resolve_left ‹_›)
    rw [h]
    exact M.zero_mem
  have image : ∀ z, Overlap K t z → π z ∈ M :=
    hs (M.comap π) (fun z h => Submodule.subset_span (Finset.mem_image_of_mem π h)) ml mr
  apply Module.Finite.of_fg_top
  refine ⟨s.image π,top_unique ?_⟩
  intro y _
  obtain ⟨a,rfl⟩ := N.mkQ_surjective y
  have ha : a.val ∈ parts K F := finiteSupport a.property
  obtain ⟨c,hc⟩ := interpolate hl _ ha
  obtain ⟨d,hd⟩ := interpolate hr _ ha
  have hov : Overlap K t (d-c) := by
    intro v h k
    simpa using v.1.sub_mem (hc v h) (hd v k)
  have eq : N.mkQ a = π (d-c) := by
    apply sub_eq_zero.mp
    change N.mkQ a - N.mkQ (put (d-c)) = 0
    rw [← map_sub]
    apply zero _ c
    intro v
    change a.val v - (put (d-c)).val v - c ∈ v.1
    rw [put_at]
    split
    · rw [sub_zero]; exact hc v ‹_›
    rw [show a.val v - (d-c) - c = a.val v - d by abel]
    exact hd v ((v.2.2 t).resolve_left ‹_›)
  rw [eq]
  exact image _ hov

end CurveParts

theorem Conjectures.CenterManuscripts.FieldPolePrincipalParts : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; let genus := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank K (A ⧸ B.comap A.subtype); ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; FiniteDimensional K (A ⧸ B.comap A.subtype)) := by
  intro V R g K F _ _ _ _ _ _ _
  let X : RatFunc K := RatFunc.X
  have gen : IntermediateField.adjoin K ({X} : Set (RatFunc K)) = ⊤ := RatFunc.adjoin_X
  have inv : IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K)) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have a := (IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K))).inv_mem
      (IntermediateField.mem_adjoin_simple_self K X⁻¹)
    rwa [inv_inv] at a
  obtain ⟨hl,hg⟩ := CurveParts.affine (F := F) X gen
  have hr := (CurveParts.affine (F := F) X⁻¹ inv).1
  rw [map_inv₀] at hr
  exact CurveParts.twoCharts (Conjectures.CenterManuscripts.FieldPlaceFinitePoles K F)
    ((map_ne_zero_iff _ (algebraMap (RatFunc K) F).injective).mpr RatFunc.X_ne_zero) hl hr hg

end

-- 59069df5ee / PointedBirationalGenus
section







/- The generic point gives an embedding into the elliptic function field.
We descend linear relations in the space of principal parts by tracing
only a finite intermediate field of coefficients and corrections. -/
namespace CurveDescent
noncomputable section
open MvPolynomial IntermediateField Conjectures.CenterManuscripts.PlaneHighAux PoleFiltration
variable {K F M L : Type} [Field K] [Field F] [Field M] [Field L] [Algebra K F]

abbrev A (K : Type) [Field K] := MvPolynomial (Fin 2) K
variable {P : A K} {x : Fin 2 → F}

lemma irreducible_of_abs [Algebra K L] (h : Irreducible (MvPolynomial.map (algebraMap K L) P)) :
    Irreducible P := by
  let f := algebraMap K L
  have : IsLocalHom (MvPolynomial.map (σ := Fin 2) f) := by
    constructor
    intro q hu
    simp only [MvPolynomial.isUnit_iff,coeff_map,isNilpotent_iff_eq_zero,isUnit_iff_ne_zero,
      map_eq_zero_iff _ f.injective,ne_eq] at hu ⊢
    exact hu
  exact Irreducible.of_map (f := MvPolynomial.map f) h

lemma kernel (hp : Irreducible P) (hx : aeval x P = 0)
    (hn : ¬ (IsAlgebraic K (x 0) ∧ IsAlgebraic K (x 1))) :
    RingHom.ker (aeval x : A K →ₐ[K] F) = Ideal.span {P} := by
  let I := RingHom.ker (aeval x : A K →ₐ[K] F)
  have hi : I.IsPrime := RingHom.ker_isPrime _
  obtain ⟨M,hm,hle⟩ := Ideal.exists_le_maximal I hi.ne_top
  refine PointedGenerator.curve_ideal hp hi (RingHom.mem_ker.mpr hx) hm.isPrime
    (lt_of_le_of_ne hle ?_)
  intro he
  obtain ⟨v,hv⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure K) hm
  have ha (l : Fin 2) : IsAlgebraic K (x l) := by
    obtain ⟨q,hq,eq⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K) (v l))
    have h : Polynomial.aeval (X l) q ∈ I := by
      unfold I
      rw [he,hv,mem_vanishingIdeal_singleton_iff, ← Polynomial.aeval_algHom_apply,aeval_X]
      exact eq
    have hh := RingHom.mem_ker.mp h
    rw [← Polynomial.aeval_algHom_apply,aeval_X] at hh
    exact ⟨q,hq,hh⟩
  exact hn ⟨ha 0,ha 1⟩



lemma embedding [Algebra K M] {y : Fin 2 → M}
    (hk : RingHom.ker (aeval x : A K →ₐ[K] F) = RingHom.ker (aeval y : A K →ₐ[K] M))
    (hg : IntermediateField.adjoin K (Set.range x) = ⊤) :
    Nonempty (F →ₐ[K] M) := by
  let f := (aeval x : A K →ₐ[K] F)
  let g := (aeval y : A K →ₐ[K] M)
  have : IsFractionRing f.range F := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p,q,h⟩ := (mem_adjoin_range_iff K x z).mp (by rw [hg]; trivial)
    exact ⟨f.rangeRestrict p,f.rangeRestrict q,h⟩
  have eq : RingHom.ker f.rangeRestrict = RingHom.ker g.rangeRestrict := by
    rw [AlgHom.ker_rangeRestrict,AlgHom.ker_rangeRestrict]
    exact hk
  have he : Nonempty (f.range ≃ₐ[K] g.range) := by
    let a := Ideal.quotientKerAlgEquivOfSurjective f.rangeRestrict_surjective
    let b := Ideal.quotientKerAlgEquivOfSurjective g.rangeRestrict_surjective
    suffices hh : Nonempty ((A K ⧸ RingHom.ker f.rangeRestrict) ≃ₐ[K] g.range) from
      ⟨a.symm.trans hh.some⟩
    rw [eq]
    exact ⟨b⟩
  obtain ⟨e⟩ := he
  exact ⟨IsFractionRing.liftAlgHom (g := g.range.val.comp e.toAlgHom)
    (Subtype.val_injective.comp e.injective)⟩

section Descent
variable [Algebra K M] [Algebra F M] [IsScalarTower K F M] [CharZero K]

/-- For arbitrary integral charts, independence descends against
an algebraic scalar even when the ambient extension is not finite. -/
lemma trace_relation (R S : Type) [CommRing R] [CommRing S] [Algebra R F] [Algebra S F]
    [Algebra R M] [Algebra S M] [IsScalarTower R F M] [IsScalarTower S F M]
    (v : Place K F) (φ : v.1 →ₐ[K] K) {z w : F}
    (hi : independentClasses R S K z w) {k : M} (hk : IsIntegral K k)
    (h : decomposes R S (algebraMap F M z + k * algebraMap F M w)) : False := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  let T : Set M := {a,b,k}
  let N := IntermediateField.adjoin F T
  have hT : ∀ x ∈ T, IsIntegral F x := by
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro x (rfl|rfl|rfl)
    · exact ha.tower_top
    · exact hb.tower_top
    · exact hk.tower_top
  have : FiniteDimensional F N := finiteDimensional_adjoin hT
  let a' : N := ⟨a,subset_adjoin F T (by simp [T])⟩
  let b' : N := ⟨b,subset_adjoin F T (by simp [T])⟩
  let k' : N := ⟨k,subset_adjoin F T (by simp [T])⟩
  have : IsScalarTower R N M := IsScalarTower.of_algebraMap_eq fun x =>
    by rw [IsScalarTower.algebraMap_apply R F N x,← IsScalarTower.algebraMap_apply F N M,
      ← IsScalarTower.algebraMap_apply R F M]
  have : IsScalarTower S N M := IsScalarTower.of_algebraMap_eq fun x =>
    by rw [IsScalarTower.algebraMap_apply S F N x,← IsScalarTower.algebraMap_apply F N M,
      ← IsScalarTower.algebraMap_apply S F M]
  have : IsScalarTower K N M := IsScalarTower.of_algebraMap_eq fun x =>
    by rw [IsScalarTower.algebraMap_apply K F N x,← IsScalarTower.algebraMap_apply F N M,
      ← IsScalarTower.algebraMap_apply K F M]
  have ha' : IsIntegral R a' := IsIntegral.tower_bot (algebraMap N M).injective ha
  have hb' : IsIntegral S b' := IsIntegral.tower_bot (algebraMap N M).injective hb
  have hk' : IsIntegral K k' := IsIntegral.tower_bot (algebraMap N M).injective hk
  have e : algebraMap F N z + w • k' = a' + b' := by
    rw [Algebra.smul_def,mul_comm]
    exact Subtype.ext he
  have hd := decomposes_trace R S (F := F)
    (show decomposes R S (algebraMap F N z + w • k') from ⟨a',b',ha',hb',e⟩)
  have hc := (Algebra.isIntegral_trace (L := F) hk').isAlgebraic
  obtain ⟨c,hc⟩ := constants v φ (fun u _ => regularConst u hc) (regularConst v hc)
  rw [map_add,Algebra.trace_algebraMap,map_smul,hc,smul_eq_mul,mul_comm w,
      ← Algebra.smul_def,← Nat.cast_smul_eq_nsmul K] at hd
  exact (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (hi _ _ hd).1
end Descent

section Constants
variable [Algebra K M] [Algebra K L] [Algebra L M] [IsScalarTower K L M]
    [Algebra.IsAlgebraic K L]

lemma base_change (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [Algebra.IsAlgebraic K L] (u z : M) :
    regular K u z ↔ regular L u z := by
  constructor
  · intro h V hL
    apply h V
    intro c
    rw [IsScalarTower.algebraMap_apply K L M]
    exact hL _
  intro h V hK
  apply h V
  intro c
  exact (zeroChart _).mpr (IsAlgebraic.restrictScalars K (isAlgebraic_algebraMap c))
    V hK V.zero_mem

variable [CharZero K] [Algebra F M] [IsScalarTower K F M]
lemma independent_lift (L : Type) [Field L] [Algebra K L] [Algebra L M]
    [IsScalarTower K L M] [Algebra.IsAlgebraic K L] (v : Place K F) (φ : v.1 →ₐ[K] K)
    {t z w : F} (hi : independentClasses (chart K t) (chart K t⁻¹) K z w) :
    independentClasses (chart L (algebraMap F M t)) (chart L (algebraMap F M t)⁻¹)
      L (algebraMap F M z) (algebraMap F M w) := by
  let j := algebraMap F M
  let : Algebra (chart K t) M := (j.comp (algebraMap (chart K t) F)).toAlgebra
  let : Algebra (chart K t⁻¹) M := (j.comp (algebraMap (chart K t⁻¹) F)).toAlgebra
  have : IsScalarTower (chart K t) F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (chart K t⁻¹) F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have oneWay (z w : F) (hi : independentClasses (chart K t) (chart K t⁻¹) K z w)
      (c d : L) (h : correctable L (j t) (c • j z + d • j w)) : c = 0 := by
    by_contra hc
    have e := correctable_smul h c⁻¹
    rw [smul_add,inv_smul_smul₀ hc,smul_smul,Algebra.smul_def] at e
    obtain ⟨b,hb,ha⟩ := e
    have hk : IsIntegral K (algebraMap L M (c⁻¹*d)) :=
      (IsAlgebraic.restrictScalars K (isAlgebraic_algebraMap _)).isIntegral
    apply trace_relation _ _ v φ hi hk
    rw [← map_inv₀] at hb
    exact ⟨_,b,pull_integral t ((regular_iff K _ _).mp ((base_change K L _ _).mpr ha)),
      pull_integral t⁻¹ ((regular_iff K _ _).mp ((base_change K L _ _).mpr hb)),
      (sub_add_cancel _ b).symm⟩
  intro c d h
  have hd := (correctable_iff L (j t) _).mpr h
  refine ⟨oneWay _ _ hi c d hd,oneWay w z ?_ d c (by rwa [add_comm])⟩
  intro r s hrs
  rw [add_comm] at hrs
  exact (hi _ _ hrs).symm
end Constants

lemma elliptic [CharZero K]
    (v : Place K F) (φ : v.1 →ₐ[K] K) (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [Algebra L M] [Algebra K M] [IsScalarTower K L M] (e : F →ₐ[K] M)
    (bound : ∀ {u a b : M}, u ≠ 0 → overlap L u a → overlap L u b →
      ¬ independentClasses (chart L u) (chart L u⁻¹) L a b) :
    ¬ obstructionCert K F := by
  let : Algebra F M := e.toRingHom.toAlgebra
  have : IsScalarTower K F M :=
    IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
  rintro ⟨t,z,w,ht,hz,hw,hi⟩
  have extend (a : F) (ha : overlap K t a) : overlap L (e t) (e a) := by
    obtain ⟨n,h,g⟩ := overlap_map e ha
    exact ⟨n,(base_change K L _ _).mp h,(base_change K L _ _).mp g⟩
  exact bound ((map_ne_zero_iff _ e.injective).mpr ht.ne_zero)
    (extend z hz) (extend w hw) (independent_lift (M := M) L v φ hi)

open CurveParts

lemma globally {t z : F} (hz : z ∈ reg K t) : regular K t z := by
  intro V hK ht
  let U : Subalgebra K F := { V.toSubring with algebraMap_mem' := hK }
  by_cases he : U = ⊤
  · change z ∈ U
    rw [he];trivial
  exact reg_iff.mp hz ⟨U,he,V.mem_or_inv_mem'⟩ ht

lemma to_overlap (poles : ∀ x : F, {v : Places K F | x ∉ v.1}.Finite)
    {t z : F} (ht : t ≠ 0) (hz : Overlap K t z) : overlap K t z := by
  have hz' : Overlap K t⁻¹ z := fun v h h' => hz v (by rwa [inv_inv] at h') h
  obtain ⟨m,hm⟩ := clearPower poles ht hz
  obtain ⟨n,hn⟩ := clearPower poles (inv_ne_zero ht) hz'
  exact ⟨max m n,globally (hm _ (le_max_left ..)),
    by rw [← inv_pow];exact globally (hn _ (le_max_right ..))⟩

theorem genus_le_one (poles : ∀ x : F, {v : Places K F | x ∉ v.1}.Finite)
    {t : F} (ht : t ≠ 0) (hl : Approx K t) (hr : Approx K t⁻¹) (hg : Generates K t)
    (htr : Transcendental K t) (hn : ¬obstructionCert K F) :
    let A := Submodule.span K (parts K F)
    let B := Submodule.span K {f : Places K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}
    Module.finrank K (A ⧸ B.comap A.subtype) ≤ 1 := by
  classical
  intro A B
  let N := B.comap A.subtype
  let put : F →ₗ[K] A :=
    { toFun := fun z => ⟨fun v => if t ∈ v.1 then 0 else z, by
        apply Submodule.subset_span
        apply (poles t).subset
        intro v h he
        exact h (by simp [he])⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext v
        change (if t ∈ v.1 then 0 else a+b) = (if t ∈ v.1 then 0 else a) + (if t ∈ v.1 then 0 else b)
        split <;> simp
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext v
        change (if t ∈ v.1 then 0 else c • a) = c • (if t ∈ v.1 then 0 else a)
        split <;> simp }
  let π := N.mkQ.comp put
  have zero (a : A) (c : F) (h : ∀ v, a.val v - c ∈ v.1) : N.mkQ a = 0 :=
    (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.mem_comap.mpr
      (Submodule.subset_span (show a.val ∈ {f : Places K F → F | ∃ c : F, ∀ v, f v-c ∈ v.1} from ⟨c,h⟩)))
  have put_at (x : F) (v : Places K F) : (put x).val v = if t ∈ v.1 then 0 else x := rfl
  have kill_correctable (z : F) (h : correctable K t z) : π z = 0 := by
    obtain ⟨b,hb,ha⟩ := h
    apply zero _ (z-b)
    intro v
    rw [put_at]
    split
    · rw [zero_sub]
      exact v.1.neg_mem (ha (placeVal v) v.1.algebraMap_mem ‹_›)
    rw [sub_sub_cancel]
    exact hb (placeVal v) v.1.algebraMap_mem ((v.2.2 t).resolve_left ‹_›)
  have reach (y : A ⧸ N) : ∃ z, overlap K t z ∧ π z = y := by
    obtain ⟨a,rfl⟩ := N.mkQ_surjective y
    have ha : a.val ∈ parts K F := finiteSupport a.property
    obtain ⟨c,hc⟩ := interpolate hl _ ha
    obtain ⟨d,hd⟩ := interpolate hr _ ha
    have hov : Overlap K t (d-c) := by
      intro v h k
      simpa using v.1.sub_mem (hc v h) (hd v k)
    have eq : N.mkQ a = π (d-c) := by
      apply sub_eq_zero.mp
      change N.mkQ a - N.mkQ (put (d-c)) = 0
      rw [← map_sub]
      apply zero _ c
      intro v
      change a.val v - (put (d-c)).val v - c ∈ v.1
      rw [put_at]
      split
      · rw [sub_zero]; exact hc v ‹_›
      rw [show a.val v - (d-c) - c = a.val v - d by abel]
      exact hd v ((v.2.2 t).resolve_left ‹_›)
    exact ⟨_,to_overlap poles ht hov,eq.symm⟩
  have : FiniteDimensional K (A ⧸ N) := twoCharts poles ht hl hr hg
  apply finrank_le_one_iff.mpr
  by_cases h : ∀ y : A ⧸ N, y = 0
  · exact ⟨0,fun w => ⟨0,by rw [zero_smul,h w]⟩⟩
  push Not at h
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,hz,rfl⟩ := reach y
  refine ⟨π z,fun y => ?_⟩
  obtain ⟨w,hw,rfl⟩ := reach y
  have hzw : ¬independentClasses (chart K t) (chart K t⁻¹) K z w :=
    fun h => hn ⟨t,z,w,htr,hz,hw,h⟩
  obtain ⟨c,hc⟩ := second_part (fun h => hy (kill_correctable _ h)) hzw
  have eq := kill_correctable _ hc
  rw [map_add,map_smul] at eq
  exact ⟨-c,by rw [neg_smul,neg_eq_iff_add_eq_zero];exact eq⟩

omit [Field F] in
lemma pair_set (a b : F) : Set.range ![a,b] = ({a,b} : Set F) := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl|h)
    · exact ⟨0,rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨1,rfl⟩


lemma transfer [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L] [Algebra L M]
    (v : Place K F) (φ : v.1 →ₐ[K] K)
    {x y : F} (hx : aeval ![x,y] P = 0) (hn : ¬ (IsAlgebraic K x ∧ IsAlgebraic K y))
    (hg : IntermediateField.adjoin K ({x,y} : Set F) = ⊤)
    (hp : Irreducible (MvPolynomial.map (algebraMap K L) P))
    {r s : M} (hd : aeval ![r,s] (MvPolynomial.map (algebraMap K L) P) = 0 ∧
      ¬ (IsAlgebraic L r ∧ IsAlgebraic L s))
    (bound : ∀ {u a b : M}, u ≠ 0 → overlap L u a → overlap L u b →
      ¬ independentClasses (chart L u) (chart L u⁻¹) L a b) :
    ¬ obstructionCert K F := by
  let : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hr : MvPolynomial.aeval ![r,s] P = 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap L]
    exact hd.1
  have hs : ¬ (IsAlgebraic K r ∧ IsAlgebraic K s) :=
    fun h => hd.2 ⟨h.1.extendScalars (algebraMap K L).injective,
      h.2.extendScalars (algebraMap K L).injective⟩
  have irr := irreducible_of_abs (L := L) (P := P) hp
  obtain ⟨e⟩ := embedding ((kernel irr hx hn).trans (kernel irr hr hs).symm)
    (by rw [pair_set];exact hg)
  exact elliptic v φ L e bound

end
end CurveDescent

open CurveDescent Conjectures.CenterManuscripts.PlaneHighAux in
theorem Conjectures.CenterManuscripts.PointedBirationalGenus : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; let genus := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank K (A ⧸ B.comap A.subtype); let Gen := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) (F : Type) [Field F] [Algebra K F] => ∃ x y : F, MvPolynomial.aeval ![x,y] (H a p) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y) ∧ IntermediateField.adjoin K ({x,y} : Set F) = ⊤; ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → ¬ Hi a p → ∀ (F : Type) [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], Gen a p F → (R K F).Nonempty → genus K F ≤ 1) := by
  intro A P pol valid val Z H Abs Sm Par Hi V R genus Gen K _ _ a l _ p hp hh F _ _ _ _ _ hg hv
  obtain ⟨x,y,hx,hn,hg⟩ := hg
  obtain ⟨v,⟨φ⟩⟩ := hv
  let L := AlgebraicClosure K
  change ¬ ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
    MvPolynomial.aeval ![x,y] (MvPolynomial.map (algebraMap K L) (H a p)) = 0 →
    IsAlgebraic L x ∧ IsAlgebraic L y at hh
  simp only [not_forall] at hh
  obtain ⟨E,he,r,s,hd,hnm⟩ := hh
  have hno := transfer (P := H a p) (K := K) (L := L) (M := E.toAffine.FunctionField)
    (x := x) (y := y) (r := r) (s := s) v φ hx hn hg hp ⟨hd,hnm⟩
    (fun ht hz hw => elliptic_obstruction E.toAffine ht hz hw)
  let X : RatFunc K := RatFunc.X
  have gen : IntermediateField.adjoin K ({X} : Set (RatFunc K)) = ⊤ := RatFunc.adjoin_X
  have inv : IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K)) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have a := (IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K))).inv_mem
      (IntermediateField.mem_adjoin_simple_self K X⁻¹)
    rwa [inv_inv] at a
  obtain ⟨hl,hg⟩ := CurveParts.affine (F := F) X gen
  have hr := (CurveParts.affine (F := F) X⁻¹ inv).1
  rw [map_inv₀] at hr
  refine genus_le_one (Conjectures.CenterManuscripts.FieldPlaceFinitePoles K F)
    ((map_ne_zero_iff _ (algebraMap (RatFunc K) F).injective).mpr RatFunc.X_ne_zero) hl hr hg ?_ hno
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc K) F).injective).mpr
    RatFunc.transcendental_X

end

-- 59069df5ee / FieldPoleAlternatives
section



private theorem modelParameter {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] [CharZero K]
    {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    [Algebra k F] [IsScalarTower k K F] (V : ValuationSubring F)
    (nt : V ≠ ⊤) (R : Subalgebra k F) (inc : ∀ x ∈ R, x ∈ V)
    (b : K) (gen : IntermediateField.adjoin k ({b} : Set K) = ⊤)
    (hb : algebraMap K F b ∈ R) :
    ∃ t : F, t ∉ V ∧ ∀ z ∈ V, z⁻¹ ∉ V → z*t ∈ V := by
  let A := Algebra.adjoin k ({b} : Set K)
  have : IsPrincipalIdealRing A := by
    unfold A
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective _ (Polynomial.aeval (R := k) b).rangeRestrict_surjective
  have : IsFractionRing A K := by
    apply IsFractionRing.of_field
    intro z
    have hz : z ∈ IntermediateField.adjoin k ({b} : Set K) := by rw [gen]; trivial
    obtain ⟨x,hx,y,hy,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,e⟩
  apply ModelPlace.extend A K V nt
  have le : A ≤ R.comap (IsScalarTower.toAlgHom k K F) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hb)
  exact fun x => inc _ (le x.property)

/-- If the first omitted term has order at most n, the leading
    coefficient of a pole of order n+1 is unchanged. -/
private lemma leading_residue {K : Type} [Field K] {F : Type} [Field F] [Algebra K F]
    (R : Subalgebra K F) {t x : F} (ht : t ∉ R) (hi : t⁻¹ ∈ R)
    (n : ℕ) (c : K) (hc : c = 0 ∨ n ≠ 0)
    (hx : t^(n+1) - c • t - x ∈ R) :
    x / t^(n+1) ∈ R ∧ (x = t^(n+1) ∨ (x / t^(n+1) - 1)⁻¹ ∉ R) := by
  have nz : t ≠ 0 := fun h => ht (h.symm ▸ R.zero_mem)
  have small : (c • t) / t^n ∈ R := by
    rcases hc with rfl|h
    · simp
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [Algebra.smul_def,pow_succ,mul_div_mul_right _ _ nz,div_eq_mul_inv,← inv_pow]
    exact R.mul_mem (R.algebraMap_mem _) (R.pow_mem hi _)
  let z := (x - t^(n+1)) / t^n
  have mem : z ∈ R := by
    have e : z = -((t^(n+1) - c • t - x) / t^n + (c • t) / t^n) := by
      rw [← add_div,← neg_div]
      unfold z
      congr 1
      abel
    rw [e]
    apply R.neg_mem
    apply R.add_mem _ small
    rw [div_eq_mul_inv,← inv_pow]
    exact R.mul_mem hx (R.pow_mem hi _)
  have eq : x / t^(n+1) - 1 = z * t⁻¹ := by
    unfold z
    field_simp
    ring
  constructor
  · rw [← sub_add_cancel (x / t^(n+1)) 1,eq]
    exact R.add_mem (R.mul_mem mem hi) R.one_mem
  by_cases zz : z = 0
  · left
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp zz).resolve_right (pow_ne_zero _ nz))
  right
  rw [eq]
  intro h
  apply ht
  have e : z * (z * t⁻¹)⁻¹ = t := by field_simp
  exact e ▸ R.mul_mem mem h

theorem Conjectures.CenterManuscripts.FieldPoleAlternatives : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; let genus := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank K (A ⧸ B.comap A.subtype); let localParam := fun {K F : Type} [Field K] [Field F] [Algebra K F] (v : V K F) (t : F) => t ∉ v.1 ∧ ∀ z : F, z ∈ v.1 → z⁻¹ ∉ v.1 → z*t ∈ v.1; let pole := fun {K F : Type} [Field K] [Field F] [Algebra K F] (v : V K F) (t : F) (n : ℕ) (x : F) => (∀ w : V K F, w ≠ v → x ∈ w.1) ∧ x / t^n ∈ v.1 ∧ (x = t^n ∨ (x / t^n - 1)⁻¹ ∉ v.1); (∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; FiniteDimensional K (A ⧸ B.comap A.subtype)) → (∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], ∀ v ∈ R K F, genus K F ≤ 1 → ∃ t : F, localParam v t ∧ ((∃ x : F, pole v t 1 x) ∨ (∃ x y : F, pole v t 2 x ∧ pole v t 3 y)))) := by
  classical
  intro V R genus localParam pole finite K F _ _ _ _ _ _ _ v _ hg
  have par : ∃ t : F, localParam v t := by
    let W : ValuationSubring F := ⟨v.1.toSubring,v.2.2⟩
    have nt : W ≠ ⊤ := by
      intro h
      apply v.2.1
      apply top_unique
      intro z _
      change z ∈ W
      rw [h]
      trivial
    let X : RatFunc K := RatFunc.X
    have gen : IntermediateField.adjoin K ({X} : Set (RatFunc K)) = ⊤ := RatFunc.adjoin_X
    rcases v.2.2 (algebraMap (RatFunc K) F X) with h|h
    · exact modelParameter _ W nt v.1 (fun _ hz => hz) X gen h
    have gen' : IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K)) = ⊤ := by
      apply top_unique
      rw [← gen]
      apply IntermediateField.adjoin_simple_le_iff.mpr
      have a := (IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K))).inv_mem
        (IntermediateField.mem_adjoin_simple_self K X⁻¹)
      rwa [inv_inv] at a
    exact modelParameter _ W nt v.1 (fun _ hz => hz) X⁻¹ gen' (by rwa [map_inv₀])
  obtain ⟨t,ht⟩ := par
  refine ⟨t,ht,?_⟩
  let A := Submodule.span K {f : V K F → F | {w | f w ∉ w.1}.Finite}
  let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ w, f w - c ∈ w.1}
  let M := B.comap A.subtype
  have : FiniteDimensional K (A ⧸ M) := finite K F
  let p (n : ℕ) : A := ⟨fun w => if w = v then t^n else 0, by
    apply Submodule.subset_span
    apply (Set.finite_singleton v).subset
    intro w hw
    by_contra ne
    have h : w ≠ v := ne
    exact hw (by simp [h])⟩
  have descend {f : V K F → F} (h : f ∈ B) : ∃ c : F, ∀ w, f w - c ∈ w.1 := by
    induction h using Submodule.span_induction with
    | mem _ h => exact h
    | zero => exact ⟨0,fun w => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨x,hx⟩ := hf
      obtain ⟨y,hy⟩ := hg
      exact ⟨x+y,fun w => by
        rw [Pi.add_apply,add_sub_add_comm]
        exact w.1.add_mem (hx w) (hy w)⟩
    | smul a f _ hf =>
      obtain ⟨x,hx⟩ := hf
      exact ⟨a • x,fun w => by
        rw [Pi.smul_apply,Algebra.smul_def,Algebra.smul_def,← mul_sub]
        exact w.1.mul_mem (w.1.algebraMap_mem _) (hx w)⟩
  have recover (n : ℕ) (c : K) (hc : c = 0 ∨ n ≠ 0)
      (eq : c • M.mkQ (p 1) = M.mkQ (p (n+1))) : ∃ x, pole v t (n+1) x := by
    have ez : M.mkQ (p (n+1) - c • p 1) = 0 := by
      rw [map_sub,map_smul,eq,sub_self]
    obtain ⟨x,hx⟩ := descend (Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero M).mp ez))
    refine ⟨x,fun w hw => ?_,leading_residue v.1 ht.1 ((v.2.2 t).resolve_left ht.1) n c hc ?_⟩
    · have g := hx w
      change ((if w = v then t^(n+1) else 0) - c • (if w = v then t^1 else 0)) - x ∈ w.1 at g
      simpa [hw,Algebra.smul_def] using g
    · have g := hx v
      change ((if v = v then t^(n+1) else 0) - c • (if v = v then t^1 else 0)) - x ∈ v.1 at g
      simpa using g
  by_cases eq : M.mkQ (p 1) = 0
  · exact .inl (recover 0 0 (.inl rfl) (by rw [zero_smul];exact eq.symm))
  have : Nontrivial (A ⧸ M) := ⟨_,_,eq⟩
  have dim : Module.finrank K (A ⧸ M) = 1 :=
    le_antisymm hg Module.finrank_pos
  have get (n : ℕ) (hn : n ≠ 0) : ∃ x, pole v t (n+1) x := by
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one dim eq (M.mkQ (p (n+1)))
    exact recover n c (.inr hn) hc
  obtain ⟨x,hx⟩ := get 1 (by decide)
  obtain ⟨y,hy⟩ := get 2 (by decide)
  exact .inr ⟨x,y,hx,hy⟩

end
