import Mathlib
import Conjectures.CenterManuscripts.ConicGeneralDecision

/-! Effective integral conics via congruence-preserving Pell descent. -/

namespace IntegralBinary

/-- A witness can be found without a priori bounds on the fundamental unit. -/
def Cert (D M t w : ℤ) : Prop :=
  M = 0 ∨ 0 ≤ -D ∨ D = t*t ∨
    (0 < t-1 ∧ t^2 - D*w^2 = 1 ∧ M ∣ t-1 ∧ M ∣ w)

theorem certificate (D M : ℤ) : ∃ t w, Cert D M t w := by
  by_cases hm : M = 0
  · exact ⟨0,0,Or.inl hm⟩
  by_cases hd : D ≤ 0
  · exact ⟨0,0,Or.inr (Or.inl (by omega))⟩
  by_cases hs : IsSquare D
  · obtain ⟨t,h⟩ := hs
    exact ⟨t,0,Or.inr (Or.inr (Or.inl h))⟩
  obtain ⟨a,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (lt_of_not_ge hd) hs
  let f : ℕ → ℤ × ℤ := fun i => ((a^i).x % M, (a^i).y % M)
  have hf : (Set.range f).Finite := by
    apply ((Set.finite_Ico (0:ℤ) |M|).prod (Set.finite_Ico (0:ℤ) |M|)).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨Int.emod_nonneg _ hm,Int.emod_lt_abs _ hm⟩,
      ⟨Int.emod_nonneg _ hm,Int.emod_lt_abs _ hm⟩⟩
  let _ : Finite (Set.range f) := hf
  obtain ⟨i,j,hij,h⟩ := Finite.exists_ne_map_eq_of_infinite (Set.rangeFactorization f)
  have eq : f i = f j := congrArg Subtype.val h
  clear h
  wlog e : i < j generalizing i j
  · exact this j i hij.symm eq.symm (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt e
  let b := a^i
  let c := a^(k+1)
  have rel : b*c = a^(i+k+1) := by rw [Nat.add_assoc,pow_add]
  have eqx : b.x ≡ (b*c).x [ZMOD M] := by
    rw [rel]
    exact congrArg Prod.fst eq
  have eqy : b.y ≡ (b*c).y [ZMOD M] := by
    rw [rel]
    exact congrArg Prod.snd eq
  have t : 1 ≡ c.x [ZMOD M] := by
    have z := (eqx.mul_left b.x).sub ((eqy.mul_left b.y).mul_left D)
    rw [show b.x*b.x-D*(b.y*b.y)=1 by simpa [sq] using b.prop,
      show b.x*(b*c).x-D*(b.y*(b*c).y)=c.x by
        rw [Pell.Solution₁.x_mul,Pell.Solution₁.y_mul]
        linear_combination c.x*b.prop] at z
    exact z
  have w : 0 ≡ c.y [ZMOD M] := by
    have z := (eqy.mul_left b.x).sub (eqx.mul_left b.y)
    rw [show b.x*b.y-b.y*b.x=0 by ring,
      show b.x*(b*c).y-b.y*(b*c).x=c.y by
        rw [Pell.Solution₁.x_mul,Pell.Solution₁.y_mul]
        linear_combination c.y*b.prop] at z
    exact z
  have px : 0 < c.x := Pell.Solution₁.x_pow_pos (by omega : 0 < a.x) _
  have py : 0 < c.y := Pell.Solution₁.y_pow_succ_pos (by omega : 0 < a.x) hy k
  have pd : 0 < D := by omega
  exact ⟨c.x,c.y,Or.inr (Or.inr (Or.inr ⟨by nlinarith [c.prop,show 0 < D*c.y^2 by positivity],
    c.prop,Int.modEq_iff_dvd.mp t,by simpa using Int.modEq_iff_dvd.mp w⟩))⟩

lemma abs_square (v : ℤ) : |v| ≤ v^2 := by simpa using Int.le_self_sq |v|

lemma contraction {A B v : ℤ} (h : 4*v^2 ≤ A^2)
    (p : v^2 ≤ (A+B)^2) (m : v^2 ≤ (A-B)^2) : v^2 ≤ |A^2-B^2-v^2| := by
  by_contra! hbad
  have aux : |A^2-B^2| < 2*v^2 := by
    rw [abs_lt] at hbad ⊢
    omega
  have l := mul_self_lt_mul_self (abs_nonneg _) aux
  rw [← sq,sq_abs] at l
  nlinarith only [l, mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr m),
    mul_le_mul_of_nonneg_right h (sq_nonneg v),sq_nonneg (v*B),sq_nonneg (v^2)]

theorem norm_reduce {D M t w N u v : ℤ} (hm : M ≠ 0) (hD : D ≠ 0)
    (h : Cert D M t w) (e : u^2-D*v^2=N) :
    ∃ x y : ℤ, x ≡ u [ZMOD M] ∧ y ≡ v [ZMOD M] ∧ x^2-D*y^2=N ∧
      |y| ≤ |M|+|N|+|w^2*N| := by
  rcases h with a|a|a|⟨ht,he,ht',hw⟩
  · contradiction
  · refine ⟨u,v,.refl _,.refl _,e,?_⟩
    have : v^2 ≤ N := by
      have : D ≤ -1 := by omega
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg v)]
    have := abs_square v
    simp only [abs_eq_max_neg] at *; omega
  · have f : (u-t*v)*(u+t*v)=N := by rw [← e,a];ring
    by_cases hn : N = 0
    · have hv : v % M ≡ v [ZMOD M] := Int.emod_emod _ _
      have b : |v % M| ≤ |M| := by
        rw [abs_of_nonneg (Int.emod_nonneg _ hm)]
        exact (Int.emod_lt_abs _ hm).le
      rw [hn,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at f
      rcases f with f|f
      · exact ⟨t*(v % M), v % M, by rw [f];exact hv.mul_left t,hv,by rw [hn,a];ring,by simp only [abs_eq_max_neg] at *; omega⟩
      · exact ⟨-(t*(v % M)),v % M,by rw [f];exact (hv.mul_left t).neg,hv,by rw [hn,a];ring,by simp only [abs_eq_max_neg] at *; omega⟩
    refine ⟨u,v,.refl _,.refl _,e,?_⟩
    have b : |u-t*v| ≤ |N| := Int.le_of_dvd (abs_pos.mpr hn)
      (by rw [← f,abs_mul];exact dvd_mul_right _ _)
    have c : |u+t*v| ≤ |N| := Int.le_of_dvd (abs_pos.mpr hn)
      (by rw [← f,abs_mul];exact dvd_mul_left _ _)
    have d : |v| ≤ |t*v| := by
      rw [abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (by
        have : t ≠ 0 := by intro z; simp [z] at a; contradiction
        rw [abs_eq_max_neg]; omega)
    simp only [abs_eq_max_neg] at *; omega
  let P : ℤ → Prop := fun k => ∃ x y, x ≡ u [ZMOD M] ∧ y ≡ v [ZMOD M] ∧ x^2-D*y^2=N ∧ k=y^2
  obtain ⟨_,⟨x,y,hx,hy,hxy,rfl⟩,least⟩ := Int.exists_least_of_bdd (P := P)
    ⟨0,by rintro z ⟨_,y,_,_,_,rfl⟩; exact sq_nonneg y⟩ ⟨v^2,u,v,.refl _,.refl _,e,rfl⟩
  have minimal (s : ℤ) (hs : s^2 = w^2) (hd : M ∣ s) : y^2 ≤ (t*y+s*x)^2 := by
    have ht₀ : t ≡ 1 [ZMOD M] := (Int.modEq_of_dvd ht').symm
    have hs₀ := Int.modEq_zero_iff_dvd.mpr hd
    refine least _ ⟨t*x+D*(s*y),t*y+s*x,?_,?_,?_,rfl⟩
    · simpa using (ht₀.mul hx).add ((hs₀.mul hy).mul_left D)
    · simpa using (ht₀.mul hy).add (hs₀.mul hx)
    · calc
        _ = (t^2-D*s^2)*(x^2-D*y^2) := by ring
        _ = N := by rw [hs,he,hxy,one_mul]
  have l := contraction (A := t*y) (B := w*x) (v := y)
    (by rw [mul_pow];exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
    (minimal w rfl hw) (by simpa [sub_eq_add_neg] using minimal (-w) (neg_sq _) (dvd_neg.mpr hw))
  rw [show (t*y)^2-(w*x)^2-y^2 = -(w^2*N) by
    linear_combination y^2*he - w^2*hxy,abs_neg] at l
  exact ⟨x,y,hx,hy,hxy,by have := abs_square y; simp only [abs_eq_max_neg] at *;omega⟩


def vrad (A D E H w : ℤ) : ℤ :=
  |A*D| + |E^2-D*H| + |w^2*(E^2-D*H)| + |A*(2*E)| + |H|

def yrad (A E H r : ℤ) : ℤ := |A| + r^2 + |H| + |2*E|

def xrad (b d r s : ℤ) : ℤ := r + |b| *s + |d|

lemma factor_bound {a x : ℤ} (ha : a ≠ 0) : |x| ≤ |a*x| := by
  rw [abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by rw [abs_eq_max_neg]; omega)

lemma reduce_pair {A D E H t w b d v y : ℤ} (ha : A ≠ 0)
    (cert : Cert D (A*D) t w) (hv : A ∣ v-b*y-d) (he : v^2 = D*y^2+2*E*y+H) :
    ∃ V Y, A ∣ V-b*Y-d ∧ V^2 = D*Y^2+2*E*Y+H ∧ |V| ≤ vrad A D E H w ∧
      (D = 0 → E = 0 → |Y| ≤ |A|) := by
  have aux (V Y : ℤ) (hV : V ≡ v [ZMOD A]) (hY : Y ≡ y [ZMOD A]) : A ∣ V-b*Y-d := by
    exact Int.modEq_zero_iff_dvd.mp (((hV.sub (hY.mul_left b)).sub_right d).trans
      (Int.modEq_zero_iff_dvd.mpr hv))
  by_cases hd : D = 0
  · subst D
    simp only [zero_mul,zero_add] at he ⊢
    by_cases hE : E = 0
    · have hy : y % A ≡ y [ZMOD A] := Int.emod_emod _ _
      refine ⟨v,y % A,aux _ _ (.refl _) hy,by simpa [hE] using he,?_,?_⟩
      · have t : v^2 = H := by simpa [hE] using he
        have := abs_square v
        simp only [vrad,abs_eq_max_neg] at *; omega
      · simp only [abs_of_nonneg (Int.emod_nonneg y ha)]
        have := Int.emod_lt_abs y ha
        omega
    let V := v % (A*(2*E))
    have z : A*(2*E) ≠ 0 := by simp [ha,hE]
    have hz : V ≡ v [ZMOD A*(2*E)] := Int.emod_emod _ _
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (hz.symm.pow 2)
    refine ⟨V,y+A*k,aux _ _ (hz.of_dvd (dvd_mul_right _ _))
      (Int.modEq_of_dvd (by ring_nf; simp)),?_,?_,by simp [hE]⟩
    · linear_combination hk+he
    · have le : |V| ≤ |A*(2*E)| := by
        rw [abs_of_nonneg (Int.emod_nonneg _ z)]
        exact (Int.emod_lt_abs _ z).le
      simp only [vrad,abs_eq_max_neg] at *; omega
  have eq : (D*y+E)^2-D*v^2=E^2-D*H := by linear_combination -D*he
  obtain ⟨U,V,hU,hV,hN,hb⟩ := norm_reduce (mul_ne_zero ha hd) hd cert eq
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hU.symm
  let Y := y+A*k
  have ey : U = D*Y+E := by unfold Y;linear_combination hk
  refine ⟨V,Y,aux _ _ (hV.of_dvd (dvd_mul_right _ _)) (Int.modEq_of_dvd ?_),
    ?_,?_,by simp [hd]⟩
  · exact ⟨-k,by unfold Y;ring⟩
  · rw [ey] at hN
    apply mul_left_cancel₀ hd
    linear_combination -hN
  · unfold vrad
    exact (hb.trans (le_add_of_nonneg_right (abs_nonneg _))).trans
      (le_add_of_nonneg_right (abs_nonneg _))

lemma bound_y {A D E H V Y r : ℤ} (h : V^2 = D*Y^2+2*E*Y+H) (hv : |V| ≤ r)
    (h0 : D = 0 → E = 0 → |Y| ≤ |A|) : |Y| ≤ yrad A E H r := by
  have eq : Y * (D*Y+2*E) = V^2-H := by linear_combination -h
  by_cases hz : V^2-H = 0
  · rw [hz,mul_eq_zero] at eq
    have u : |Y| ≤ |A|+|2*E| := by
      rcases eq with rfl|he
      · simp; positivity
      by_cases hd : D = 0
      · have he' : E = 0 := by rw [hd] at he;linarith
        exact (h0 hd he').trans (le_add_of_nonneg_right (abs_nonneg _))
      have j := factor_bound (x:=Y) hd
      rw [show D*Y = -(2*E) by omega,abs_neg] at j
      exact j.trans (le_add_of_nonneg_left (abs_nonneg _))
    unfold yrad
    have := abs_nonneg H
    have := sq_nonneg r
    omega
  have i : |Y| ≤ |V^2-H| :=
    Int.le_of_dvd (abs_pos.mpr hz) (by rw [← eq,abs_mul]; exact dvd_mul_right _ _)
  have j := abs_sub (V^2) H
  have k : V^2 ≤ r^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg V) hv 2
  rw [abs_of_nonneg (sq_nonneg V)] at j
  unfold yrad
  have := abs_nonneg A
  have := abs_nonneg (2*E)
  omega

open ConicPivot

def poly (p : Mat) (x y : ℤ) := A p*x^2+B p*x*y+C p*y^2+D p*x+E p*y+F p
def delta (p : Mat) := B p^2-4*A p*C p
def eps (p : Mat) := B p*D p-2*A p*E p
def eta (p : Mat) := D p^2-4*A p*F p
def feasible (p : Mat) := ∃ x y, poly p x y = 0

def vr (p : Mat) := vrad (2*A p) (delta p) (eps p) (eta p)
def yr (p : Mat) (w : ℤ) := yrad (2*A p) (eps p) (eta p) (vr p w)
def bound (p : Mat) (w : ℤ) :=
  if A p = 0 then |D p| + |E p| * |D p| + |F p|
  else xrad (B p) (D p) (vr p w) (yr p w) + yr p w

theorem square_id (p : Mat) (x y : ℤ) :
    (2*A p*x+B p*y+D p)^2 - (delta p*y^2+2*eps p*y+eta p) = 4*A p*poly p x y := by
  unfold delta eps eta poly;ring

theorem small_quadratic {p : Mat} {t w : ℤ} (ha : A p ≠ 0)
    (cert : Cert (delta p) (2*A p*delta p) t w) (h : feasible p) :
    ∃ x y : ℤ, |x| ≤ bound p w ∧ |y| ≤ bound p w ∧ poly p x y = 0 := by
  obtain ⟨x,y,hxy⟩ := h
  let v := 2*A p*x+B p*y+D p
  have ha' : 2*A p ≠ 0 := by simp [ha]
  have h₁ : 2*A p ∣ v - B p*y - D p := ⟨x,by unfold v;ring⟩
  have h₂ : v^2 = delta p*y^2+2*eps p*y+eta p := by
    apply sub_eq_zero.mp
    unfold v; rw [square_id,hxy,mul_zero]
  obtain ⟨V,Y,⟨X,hX⟩,hY,hV,h₀⟩ := reduce_pair ha' cert h₁ h₂
  have j : |Y| ≤ yr p w := bound_y hY hV h₀
  change |V| ≤ vr p w at hV
  have k : |X| ≤ xrad (B p) (D p) (vr p w) (yr p w) := by
    have r := factor_bound (x:=X) ha'
    rw [← hX] at r
    apply r.trans
    apply (abs_sub _ _).trans
    apply add_le_add_left
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add hV (mul_le_mul_of_nonneg_left j (abs_nonneg _))
  unfold bound
  rw [ite_eq_right ha]
  refine ⟨X,Y,k.trans (le_add_of_nonneg_right ((abs_nonneg _).trans j)),
    j.trans (le_add_of_nonneg_left ((abs_nonneg _).trans k)),?_⟩
  have l := square_id p X Y
  rw [← hX,show V - B p*Y-D p+B p*Y+D p = V by ring,hY,sub_self] at l
  exact (mul_eq_zero.mp l.symm).resolve_left (by simp [ha])

theorem small_linear {p : Mat} (a : A p = 0) (b : B p = 0) (c : C p = 0)
    (d : D p = 0 → E p = 0) (w : ℤ) (h : feasible p) :
    ∃ x y : ℤ, |x| ≤ bound p w ∧ |y| ≤ bound p w ∧ poly p x y = 0 := by
  obtain ⟨x,y,hxy⟩ := h
  simp only [poly,a,b,c,zero_mul,zero_add,bound,ite_true] at hxy ⊢
  by_cases hd : D p = 0
  · refine ⟨0,0,?_,?_,?_⟩ <;> simp [hd,d hd] at hxy ⊢; assumption
  let Y := y % D p
  let X := x+E p*(y/D p)
  have e : D p*X+E p*Y+F p=0 := by
    unfold X Y
    linear_combination hxy + E p * Int.emod_add_mul_ediv y (D p)
  have j : |Y| ≤ |D p| := by
    rw [abs_of_nonneg (Int.emod_nonneg _ hd)]
    exact (Int.emod_lt_abs _ hd).le
  have k : |X| ≤ |E p| * |D p| + |F p| := by
    apply (factor_bound hd).trans
    rw [show D p*X= -(E p*Y+F p) by omega,abs_neg]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left j (abs_nonneg _)) le_rfl
  exact ⟨X,Y,by have := abs_nonneg (D p);omega,
    by have := abs_nonneg (F p); have := mul_nonneg (abs_nonneg (E p)) (abs_nonneg (D p));omega,e⟩


def swapAxes (p : Mat) : Mat := ((C p,B p,A p),E p,D p,F p)
def shear (p : Mat) : Mat :=
  ((A p+B p+C p,B p+2*C p,C p),D p+E p,E p,F p)
def pivot (p : Mat) : Mat :=
  if A p = 0 then
    if C p = 0 then
      if B p = 0 then (if D p = 0 then swapAxes p else p) else shear p
    else swapAxes p
  else p

lemma pivot_feasible (p : Mat) : feasible (pivot p) ↔ feasible p := by
  have hs : feasible (swapAxes p) ↔ feasible p := by
    have eq (x y : ℤ) : poly (swapAxes p) x y = poly p y x := by
      simp [poly,swapAxes,A,B,C,D,E,F];ring
    simp only [feasible,eq]
    exact exists_comm
  have hh : feasible (shear p) ↔ feasible p := by
    have eq (x y : ℤ) : poly (shear p) x y = poly p x (x+y) := by
      simp [poly,shear,A,B,C,D,E,F];ring
    simp only [feasible,eq]
    constructor
    · rintro ⟨x,y,h⟩;exact ⟨x,x+y,h⟩
    · rintro ⟨x,y,h⟩;exact ⟨x,y-x,by rwa [add_sub_cancel]⟩
  unfold pivot
  split_ifs <;> first | assumption | rfl

def regular (p : Mat) := A p = 0 → B p = 0 ∧ C p = 0 ∧ (D p = 0 → E p = 0)

lemma pivot_regular (p : Mat) : regular (pivot p) := by
  have a : A (swapAxes p) = C p := rfl
  have b : B (swapAxes p) = B p := rfl
  have c : C (swapAxes p) = A p := rfl
  have e : E (swapAxes p) = D p := rfl
  have s : A (shear p) = A p+B p+C p := rfl
  unfold regular pivot
  split_ifs <;> simp_all only [zero_add,add_zero] <;> tauto

open Primrec SparseArithmetic ConicSearch

lemma sqP : Primrec (fun x : ℤ => x^2) :=
  (intProd.comp Primrec.id Primrec.id).of_eq (fun x => (sq x).symm)

lemma absP : Primrec (fun x : ℤ => |x|) := by
  apply (diffP.comp (nat_add.comp toNatP negP) (const 0)).of_eq
  intro z
  rw [abs_eq_max_neg]
  omega

lemma pivotP : Primrec pivot := by
  have sw : Primrec swapAxes :=
    (cp.pair (bp.pair ap)).pair (ep.pair (dp.pair fp))
  have sh : Primrec shear :=
    ((sumP.comp (sumP.comp ap bp) cp).pair ((sumP.comp bp (intProd.comp (const 2) cp)).pair cp)).pair
      ((sumP.comp dp ep).pair (ep.pair fp))
  exact Primrec.ite (Primrec.eq.comp ap (const 0))
    (Primrec.ite (Primrec.eq.comp cp (const 0))
      (Primrec.ite (Primrec.eq.comp bp (const 0))
        (Primrec.ite (Primrec.eq.comp dp (const 0)) sw Primrec.id) sh) sw) Primrec.id

lemma deltaP : Primrec delta :=
  subP.comp (sqP.comp bp) (intProd.comp (intProd.comp (const 4) ap) cp)

lemma epsP : Primrec eps :=
  subP.comp (intProd.comp bp dp) (intProd.comp (intProd.comp (const 2) ap) ep)

lemma etaP : Primrec eta :=
  subP.comp (sqP.comp dp) (intProd.comp (intProd.comp (const 4) ap) fp)

lemma natAbsP : Primrec Int.natAbs := by
  exact (toNatP.comp absP).of_eq (fun z => by rw [abs_eq_max_neg]; omega)

lemma dvdP : PrimrecRel (fun a b : ℤ => a ∣ b) := by
  apply (Primrec.eq.comp (nat_mod.comp (natAbsP.comp snd) (natAbsP.comp fst)) (const 0)).of_eq
  rintro ⟨a,b⟩
  exact Nat.dvd_iff_mod_eq_zero.symm.trans Int.natAbs_dvd_natAbs

lemma certP {α : Type} [Primcodable α] {D M t w : α → ℤ}
    (d : Primrec D) (m : Primrec M) (u : Primrec t) (v : Primrec w) :
    PrimrecPred (fun a => Cert (D a) (M a) (t a) (w a)) := by
  have pos : PrimrecPred (fun a => 0 < t a-1) := by
    apply (nat_lt.comp (const 0) (toNatP.comp (subP.comp u (const 1)))).of_eq
    intro i;omega
  have neg : PrimrecPred (fun a => 0 ≤ -D a) := by
    apply (Primrec.eq.comp (toNatP.comp d) (const 0)).of_eq
    intro i;omega
  exact (Primrec.eq.comp m (const 0)).or (neg.or ((Primrec.eq.comp d (intProd.comp u u)).or
    (pos.and ((Primrec.eq.comp (subP.comp (sqP.comp u) (intProd.comp d (sqP.comp v))) (const 1)).and
      ((dvdP.comp m (subP.comp u (const 1))).and (dvdP.comp m v))))))

lemma search : ∃ w : Mat → ℤ, Computable w ∧ ∀ p, ∃ t, Cert (delta p) (2*A p*delta p) t (w p) := by
  classical
  let z := Denumerable.ofNat (ℤ × ℤ)
  let R (p : Mat) (n : ℕ) := Cert (delta p) (2*A p*delta p) (z n).1 (z n).2
  have hz : Primrec z := Primrec.ofNat _
  have pr : PrimrecPred (fun q : Mat × ℕ => R q.1 q.2) :=
    certP (deltaP.comp fst)
      ((intProd.comp (intProd.comp (const 2) ap) deltaP).comp fst)
      (fst.comp (hz.comp snd)) (snd.comp (hz.comp snd))
  have total (p) : ∃ n, R p n := by
    obtain ⟨t,w,h⟩ := certificate (delta p) (2*A p*delta p)
    exact ⟨Encodable.encode (t,w),by simpa only [R,z,Denumerable.ofNat_encode] using h⟩
  have cf := Computable.find (P := R) pr.computablePred total
  exact ⟨fun p => (z (Nat.find (total p))).2,(snd.comp hz).to_comp.comp cf,
    fun p => ⟨_,Nat.find_spec (total p)⟩⟩

lemma boundP : Primrec₂ bound := by
  have g := intProd.comp (const 2) ap
  have u := intProd.comp (const 2) epsP
  have j := subP.comp (sqP.comp epsP) (intProd.comp deltaP etaP)
  have r : Primrec₂ vr :=
    (sumP.comp (sumP.comp (sumP.comp
       (sumP.comp (absP.comp (intProd.comp (g.comp fst) (deltaP.comp fst))) (absP.comp (j.comp fst)))
       (absP.comp (intProd.comp (sqP.comp snd) (j.comp fst))))
       (absP.comp (intProd.comp (g.comp fst) (u.comp fst))))
       (absP.comp (etaP.comp fst))).to₂
  have s : Primrec₂ yr :=
    (sumP.comp (sumP.comp (sumP.comp (absP.comp (g.comp fst)) (sqP.comp (r.comp fst snd)))
       (absP.comp (etaP.comp fst))) (absP.comp (u.comp fst))).to₂
  have l := sumP.comp (sumP.comp (absP.comp dp) (intProd.comp (absP.comp ep) (absP.comp dp)))
      (absP.comp fp)
  exact (Primrec.ite (Primrec.eq.comp (ap.comp fst) (const 0)) (l.comp fst)
    (sumP.comp (sumP.comp (sumP.comp (r.comp fst snd)
      (intProd.comp (absP.comp (bp.comp fst)) (s.comp fst snd)))
      (absP.comp (dp.comp fst))) (s.comp fst snd))).to₂

def checkPair (z : ℤ × ℤ) (p : Mat) := poly p z.1 z.2 = 0
lemma checkPairP : PrimrecRel checkPair := by
  have x : Primrec (fun q : (ℤ × ℤ) × Mat => q.1.1) := fst.comp fst
  have y : Primrec (fun q : (ℤ × ℤ) × Mat => q.1.2) := snd.comp fst
  exact Primrec.eq.comp
    (sumP.comp (sumP.comp (sumP.comp (sumP.comp (sumP.comp
      (intProd.comp (ap.comp snd) (sqP.comp x))
      (intProd.comp (intProd.comp (bp.comp snd) x) y))
      (intProd.comp (cp.comp snd) (sqP.comp y)))
      (intProd.comp (dp.comp snd) x))
      (intProd.comp (ep.comp snd) y)) (fp.comp snd))
    (const 0)

def okBox (q : Mat × ℤ) := let l := segment (bound q.1 q.2); ∃ z ∈ l.product l, checkPair z q.1
lemma okBoxP : PrimrecPred okBox := by
  have r : Primrec (fun p : Mat × ℤ => segment (bound p.1 p.2)) := segP.comp (boundP.comp fst snd)
  exact checkPairP.exists_mem_list.comp (prodP.comp r r) fst

def parse (t : List ℤ) : Mat :=
  ((t[0]?.getD 0,t[1]?.getD 0,t[2]?.getD 0),t[3]?.getD 0,t[4]?.getD 0,t[5]?.getD 0)

theorem parseP : Primrec parse := by
  have r (i : ℕ) : Primrec (fun t : List ℤ => t[i]?.getD 0) :=
    option_getD.comp (list_getElem?.comp Primrec.id (const i)) (const 0)
  exact ((r 0).pair ((r 1).pair (r 2))).pair ((r 3).pair ((r 4).pair (r 5)))

theorem decidable_conic : ComputablePred (fun t => feasible (parse t)) := by
  classical
  obtain ⟨w,cw,hw⟩ := search
  have cp := (pivotP.comp parseP).to_comp
  have j : ComputablePred (fun t => okBox (pivot (parse t),w (pivot (parse t)))) := by
    apply computablePred_iff_computable_decide.mpr
    exact okBoxP.decide.to_comp.comp (cp.pair (cw.comp cp))
  apply j.of_eq
  intro t
  rw [← pivot_feasible]
  have reg := pivot_regular (parse t)
  generalize pivot (parse t) = p at *
  constructor
  · rintro ⟨⟨x,y⟩,_,h⟩
    exact ⟨x,y,h⟩
  intro h
  obtain ⟨t,ct⟩ := hw p
  have b : ∃ x y : ℤ, |x| ≤ bound p (w p) ∧ |y| ≤ bound p (w p) ∧ poly p x y = 0 := by
    by_cases ha : A p = 0
    · obtain ⟨hb,hc,hd⟩ := reg ha
      exact small_linear ha hb hc hd _ h
    exact small_quadratic ha ct h
  obtain ⟨x,y,hx,hy,e⟩ := b
  exact ⟨(x,y), List.mem_product.mpr ⟨memSeg hx,memSeg hy⟩,e⟩

end IntegralBinary

theorem Conjectures.CenterManuscripts.CuspConicAlgorithm : (by
  classical
  exact ComputablePred (fun t : List ℤ => ∃ x y : ℤ, t[0]?.getD 0*x^2 + t[1]?.getD 0*x*y + t[2]?.getD 0*y^2 + t[3]?.getD 0*x + t[4]?.getD 0*y + t[5]?.getD 0 = 0)) := by
  exact IntegralBinary.decidable_conic
