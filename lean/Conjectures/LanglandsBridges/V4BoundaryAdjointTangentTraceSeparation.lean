import Mathlib
import Conjectures.LanglandsBridges.V3OccurLeviTwistCuspCertificate

namespace Adj4
open MvPolynomial
noncomputable section
abbrev Idx (n : ℕ) := Bool × Fin n × Fin n
abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev Pol (k : Type) [Field k] (n : ℕ) := MvPolynomial (Idx n) k
variable {k : Type} [Field k] {n : ℕ}
def co {R : Type} (a b : Mat R n) (q : Idx n) := if q.1 then b q.2.1 q.2.2 else a q.2.1 q.2.2
def vr (k : Type) [Field k] (n : ℕ) (z : Bool) : Mat (Pol k n) n :=
  Matrix.of fun i j => X (z,i,j)
def cm (a : Mat k n) : Mat (Pol k n) n := a.map C
def oper (u : Mat k n) : Derivation k (Pol k n) (Pol k n) :=
  mkDerivation k (co (vr k n false * cm u) (-(cm u * vr k n true)))
def sh (g : (Mat k n)ˣ) : Pol k n →ₐ[k] Pol k n :=
  aeval (co (cm g.val * vr k n false) (vr k n true * cm g.inv))
def pt (g : (Mat k n)ˣ) := co g.val g.inv

lemma opL (u a : Mat k n) (Z : Mat (Pol k n) n) :
    (cm a * Z).map (oper u) = cm a * Z.map (oper u) := by
  ext i j
  simp [Matrix.mul_apply, cm, map_sum, derivation_C, smul_eq_mul]

lemma opR (u a : Mat k n) (Z : Mat (Pol k n) n) :
    (Z * cm a).map (oper u) = Z.map (oper u) * cm a := by
  ext i j
  simp [Matrix.mul_apply, cm, map_sum, derivation_C, smul_eq_mul, mul_comm]

lemma opF (u : Mat k n) :
    (vr k n false).map (oper u) = vr k n false * cm u := by
  ext i j
  simp [vr,oper,mkDerivation_X,co]

lemma opT (u : Mat k n) :
    (vr k n true).map (oper u) = -(cm u * vr k n true) := by
  ext i j
  simp [vr,oper,mkDerivation_X,co]

lemma shF (g : (Mat k n)ˣ) :
    (vr k n false).map (sh g) = cm g.val * vr k n false := by
  ext i j
  simp [vr,sh,co]

lemma shT (g : (Mat k n)ˣ) :
    (vr k n true).map (sh g) = vr k n true * cm g.inv := by
  ext i j
  simp [vr,sh,co]

lemma shC (g : (Mat k n)ˣ) (a : Mat k n) :
    (cm a).map (sh g) = cm a := by
  ext i j
  simp [cm,sh]

lemma shOper (u : Mat k n) (g : (Mat k n)ˣ) (p : Pol k n) :
    oper u (sh g p) = sh g (oper u p) := by
  have h0 : ((vr k n false).map (sh g)).map (oper u) =
      ((vr k n false).map (oper u)).map (sh g) := by
    rw [shF, opL, opF, Matrix.map_mul, shF, shC, mul_assoc]
  have h1 : ((vr k n true).map (sh g)).map (oper u) =
      ((vr k n true).map (oper u)).map (sh g) := by
    rw [shT, opR, opT, Matrix.map_neg, Matrix.map_mul, shT, shC, neg_mul, mul_assoc]
    exact map_neg _
  have hx (q : Idx n) : oper u (sh g (X q)) = sh g (oper u (X q)) := by
    rcases q with ⟨(_|_),i,j⟩
    · exact congrFun (congrFun h0 i) j
    · exact congrFun (congrFun h1 i) j
  induction p using MvPolynomial.induction_on with
  | C c => simp [sh,derivation_C]
  | add p q h e => simp only [map_add, h, e]
  | mul_X p i h => simp only [map_mul, Derivation.leibniz, smul_eq_mul, h, hx, map_add]

lemma evSh (g a : (Mat k n)ˣ) (p : Pol k n) :
    eval (pt a) (sh g p) = eval (pt (g*a)) p := by
  have hh (z : Bool) : (vr k n z).map (eval (pt a)) = if z then a.inv else a.val := by
    ext i j
    cases z <;> simp [vr,pt,co]
  have cc (b : Mat k n) : (cm b).map (eval (pt a)) = b := by
    ext i j
    simp [cm]
  have ff : ((vr k n false).map (sh g)).map (eval (pt a)) = (g*a).val := by
    rw [shF, Matrix.map_mul, cc, hh]
    rfl
  have tt : ((vr k n true).map (sh g)).map (eval (pt a)) = (g*a).inv := by
    rw [shT, Matrix.map_mul, cc, hh]
    rfl
  induction p using MvPolynomial.induction_on with
  | C c => simp [sh]
  | add p q h e => simp only [map_add,h,e]
  | mul_X p i h =>
    rw [map_mul, map_mul, h, map_mul, eval_X]
    congr 1
    rcases i with ⟨(_|_),i,j⟩
    · exact congrFun (congrFun ff i) j
    · exact congrFun (congrFun tt i) j

lemma jetIdentity (u : Mat k n) (p : Pol k n) :
    (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
      (fun q => Polynomial.C (pt (1 : (Mat k n)ˣ) q) +
        Polynomial.X * Polynomial.C (co u (-u) q)) p).coeff 1 =
        eval (pt 1) (oper u p) := by
  let v := pt (1 : (Mat k n)ˣ)
  let T := eval₂Hom (Polynomial.C : k →+* Polynomial k)
      (fun q => Polynomial.C (v q) + Polynomial.X * Polynomial.C (co u (-u) q))
  have cc : (cm u).map (eval v) = u := by ext i j; simp [cm]
  have hh (z : Bool) : (vr k n z).map (eval v) = 1 := by
    ext i j
    cases z <;> simp [vr,v,pt,co]
  have hx (q : Idx n) : eval v (oper u (X q)) = co u (-u) q := by
    have ff : ((vr k n false).map (oper u)).map (eval v) = u := by
      rw [opF, Matrix.map_mul, hh, cc, one_mul]
    have tt : ((vr k n true).map (oper u)).map (eval v) = -u := by
      rw [opT, Matrix.map_neg, Matrix.map_mul, hh, cc, mul_one]
      exact map_neg _
    rcases q with ⟨(_|_),i,j⟩
    · exact congrFun (congrFun ff i) j
    · exact congrFun (congrFun tt i) j
  have tx (q : Idx n) : T (X q) =
      Polynomial.C (v q) + Polynomial.X * Polynomial.C (co u (-u) q) :=
    eval₂Hom_X' _ _ _
  have aux (f : Pol k n) : (T f).coeff 0 = eval v f ∧
      (T f).coeff 1 = eval v (oper u f) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [T,derivation_C]
    | add f g hf hg => simp only [map_add, Polynomial.coeff_add,hf.1,hf.2,hg.1,hg.2,and_self]
    | mul_X f i h =>
      rw [map_mul,tx,mul_add,← mul_assoc]
      constructor
      · rw [Polynomial.coeff_add,Polynomial.coeff_mul_C,Polynomial.coeff_mul_C,
          Polynomial.coeff_mul_X_zero,zero_mul,add_zero,h.1,map_mul,eval_X]
      · rw [Polynomial.coeff_add,Polynomial.coeff_mul_C,Polynomial.coeff_mul_C,
          Polynomial.coeff_mul_X _ 0,h.1,h.2,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
          map_add,map_mul,map_mul,hx,eval_X]
        ring
  exact (aux p).2
end
end Adj4

namespace Adj4

open MvPolynomial in
theorem cut (k : Type) [Field k] (n : ℕ) :
    let I := Fin n
    let M := Matrix I I k
    let J := Bool × I × I
    let coords := fun (a b : M) (q : J) =>
      if q.1 then b q.2.1 q.2.2 else a q.2.1 q.2.2
    ∀ (D : Subgroup Mˣ) (S : Finset Mˣ),
      ∃ q : MvPolynomial J k, MvPolynomial.eval (coords 1 1) q ≠ 0 ∧
        ∀ g : Mˣ, (∃ u ∈ S, ∀ h ∈ D, Commute (u⁻¹*g) h) →
          MvPolynomial.eval (coords g.val g.inv) q ≠ 0 →
          ∀ h ∈ D, Commute g.val h.val := by
  classical
  intro I M J coords D S
  have single (u : Mˣ) : ∃ q : MvPolynomial J k, eval (coords 1 1) q ≠ 0 ∧
      ∀ g : Mˣ, (∀ h ∈ D, Commute (u⁻¹*g) h) → eval (coords g.val g.inv) q ≠ 0 →
        ∀ h ∈ D, Commute g.val h.val := by
    by_cases hu : ∀ h ∈ D, Commute u⁻¹ h
    · refine ⟨1, by rw [map_one]; exact one_ne_zero, ?_⟩
      intro g hg _ h hh
      have he : g * h = h * g := by
        have hleft : u⁻¹ * (g * h) = u⁻¹ * (h * g) := calc
          u⁻¹ * (g * h) = (u⁻¹ * g) * h := (mul_assoc _ _ _).symm
          _ = h * (u⁻¹ * g) := (hg h hh).eq
          _ = (h * u⁻¹) * g := (mul_assoc _ _ _).symm
          _ = (u⁻¹ * h) * g := congrArg (fun r => r * g) (hu h hh).eq.symm
          _ = u⁻¹ * (h * g) := mul_assoc _ _ _
        exact mul_left_cancel hleft
      exact congrArg Units.val he
    obtain ⟨h, hh⟩ := not_forall.mp hu
    obtain ⟨hd, hn⟩ := not_forall.mp hh
    have hex : ∃ i j : I, (u.inv * h.val) i j ≠ (h.val * u.inv) i j := by
      by_contra hneg
      apply hn
      apply Units.ext
      change u.inv * h.val = h.val * u.inv
      ext i j
      exact Classical.byContradiction fun hne => hneg ⟨i,j,hne⟩
    obtain ⟨i,j,hij⟩ := hex
    let p := fun (a b : I) => ∑ t : I, C (u.inv a t) * (X (false,t,b) : MvPolynomial J k)
    let q := (∑ r : I, p i r * C (h.val r j)) - (∑ r : I, C (h.val i r) * p r j)
    have hq (a b : M) : eval (coords a b) q =
        ((u.inv * a) * h.val) i j - (h.val * (u.inv * a)) i j := by
      simp only [q, p, map_sub, map_sum, map_mul, eval_C, eval_X, Matrix.mul_apply]
      rfl
    refine ⟨q, ?_, ?_⟩
    · rw [hq, mul_one]
      exact sub_ne_zero.mpr hij
    · intro g hg hne
      have he : (u.inv * g.val) * h.val = h.val * (u.inv * g.val) :=
        congrArg Units.val (hg h hd).eq
      exact False.elim (hne (by rw [hq, he, sub_self]))
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, by rw [map_one]; exact one_ne_zero, ?_⟩
    rintro g ⟨u,hu,_⟩
    exact False.elim (Finset.notMem_empty u hu)
  | @insert u S _ ih =>
    obtain ⟨q,hq,hqs⟩ := ih
    obtain ⟨p,hp,hpu⟩ := single u
    refine ⟨p * q, by rw [map_mul]; exact mul_ne_zero hp hq, ?_⟩
    rintro g ⟨v,hv,hvg⟩ hne
    rw [map_mul] at hne
    rcases Finset.mem_insert.mp hv with rfl | hvs
    · exact hpu g hvg (left_ne_zero_of_mul hne)
    · exact hqs g ⟨v,hvs,hvg⟩ (right_ne_zero_of_mul hne)

end Adj4

namespace Adj4

theorem differential {k σ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Finite σ]
    (δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k))
    (S : Set (MvPolynomial σ k)) (v : σ → k)
    (hv : ∀ p ∈ S, MvPolynomial.eval v p = 0)
    (hs : ∀ p ∈ S, δ p ∈ Ideal.span S)
    (p : MvPolynomial σ k)
    (h : ∀ x : σ → k, (∀ f ∈ S, MvPolynomial.eval x f = 0) → MvPolynomial.eval x p = 0) :
    MvPolynomial.eval v (δ p) = 0 := by
  classical
  let J := Ideal.span S
  have hzero : v ∈ MvPolynomial.zeroLocus k J := by
    rw [show J = Ideal.span S from rfl, MvPolynomial.zeroLocus_span]
    exact hv
  have hp : p ∈ J.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k)]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro x hx
    exact h x (fun f hf => (MvPolynomial.mem_zeroLocus_iff.mp hx) f (Ideal.subset_span hf))
  have stable (q : MvPolynomial σ k) (hq : q ∈ J) : δ q ∈ J := by
    change q ∈ Submodule.span (MvPolynomial σ k) S at hq
    induction hq using Submodule.span_induction with
    | mem q hq => exact hs q hq
    | zero => rw [map_zero]; exact J.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact J.add_mem hx hy
    | smul a q hq ih =>
      change δ (a*q) ∈ J
      rw [δ.leibniz]
      exact J.add_mem (J.mul_mem_left a ih) (J.mul_mem_right (δ a) hq)
  by_contra hd
  have aux (n : ℕ) (g : MvPolynomial σ k) (hg : MvPolynomial.eval v g ≠ 0)
      (hm : g * p ^ n ∈ J) : False := by
    induction n generalizing g with
    | zero =>
      rw [pow_zero, mul_one] at hm
      exact hg ((MvPolynomial.mem_zeroLocus_iff.mp hzero) g hm)
    | succ n ih =>
      have hm' := J.sub_mem (J.mul_mem_left g (stable _ hm)) (J.mul_mem_left (δ g) hm)
      let t := ((n+1 : ℕ) : MvPolynomial σ k) * g^2 * δ p
      have ht : MvPolynomial.eval v t ≠ 0 := by
        dsimp only [t]
        rw [map_mul, map_mul, map_natCast, map_pow]
        exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
          (pow_ne_zero _ hg)) hd
      apply ih t ht
      have eq : g * δ (g * p ^ (n+1)) - δ g * (g * p ^ (n+1)) = t * p ^ n := by
        dsimp only [t]
        simp only [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel,
          smul_eq_mul, nsmul_eq_mul]
        ring
      rw [← eq]
      exact hm'
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hp
  exact aux n 1 (by rw [map_one]; exact one_ne_zero) (by rw [one_mul]; exact hn)

end Adj4

namespace Adj4
open MvPolynomial
noncomputable section
variable {k : Type} [Field k] {n : ℕ}

def cp (a : Mat k n) := vr k n false * cm a - cm a * vr k n false

lemma cpEval (a : Mat k n) (x : Idx n → k) :
    (cp a).map (eval x) =
      let b : Mat k n := Matrix.of fun i j => x (false,i,j)
      b * a - a * b := by
  have cc : (cm a).map (eval x) = a := by ext i j; simp [cm]
  have hh : (vr k n false).map (eval x) = Matrix.of fun i j => x (false,i,j) := by
    ext i j
    simp [vr]
  unfold cp
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, cc, hh]

lemma cpUnit (a : Mat k n) (g : (Mat k n)ˣ) :
    (cp a).map (eval (pt g)) = g.val * a - a * g.val := cpEval a (pt g)

lemma cpDirection (a u : Mat k n) :
    ((cp a).map (oper u)).map (eval (pt 1)) = u*a-a*u := by
  let v := pt (1 : (Mat k n)ˣ)
  have cc (b : Mat k n) : (cm b).map (eval v) = b := by ext i j; simp [cm]
  have hh : (vr k n false).map (eval v) = 1 := by
    ext i j
    simp [vr,v,pt,co]
  change ((cp a).map (oper u)).map (eval v) = _
  unfold cp
  rw [Matrix.map_sub _ (map_sub _),opR,opL,opF,Matrix.map_sub _ (map_sub _),
    Matrix.map_mul,Matrix.map_mul, Matrix.map_mul,cc,cc,hh,one_mul,Matrix.map_mul,hh,cc,one_mul]

lemma cpStable (a u : Mat k n) (h : Commute u a) :
    (cp a).map (oper u) = cp a * cm u := by
  have hC : cm u * cm a = cm a * cm u := by
    unfold cm
    rw [← Matrix.map_mul,← Matrix.map_mul,h.eq]
  unfold cp
  rw [Matrix.map_sub _ (map_sub _),opR,opL,opF,sub_mul, mul_assoc _ (cm u),
    hC, mul_assoc, mul_assoc]
end
end Adj4

namespace Adj4
open MvPolynomial
set_option maxHeartbeats 1800000 in
theorem central (k Γ : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group Γ]
    (n : ℕ) (D : Subgroup (Mat k n)ˣ) (ρ : Γ →* (Mat k n)ˣ) (u : Mat k n) :
    let van := fun p : Pol k n => ∀ g ∈ D, eval (pt g) p = 0
    (∀ a b : Mat k n, (∀ p, van p → eval (co a b) p = 0) →
      ∃ g ∈ D, g.val = a ∧ g.inv = b) →
    (∃ S : Finset (Mat k n)ˣ, ∀ g ∈ D, (∀ a : Γ, Commute g (ρ a)) →
      ∃ t ∈ S, ∀ h ∈ D, Commute (t⁻¹*g) h) →
    (∀ p, van p → (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
      (fun q => Polynomial.C (pt (1 : (Mat k n)ˣ) q) +
        Polynomial.X * Polynomial.C (co u (-u) q)) p).coeff 1 = 0) →
    (∀ g, Commute u (ρ g).val) → ∀ h ∈ D, Commute u h.val := by
  classical
  intro van hclosed hfinite htan hcomm
  obtain ⟨S,hS⟩ := hfinite
  obtain ⟨q,hq,hcut⟩ := cut k n D S
  let T : Set (Pol k n) := {p | van p ∨ ∃ g : Γ, ∃ i j, p = cp (ρ g).val i j}
  have ht : ∀ p ∈ T, eval (pt 1) p = 0 := by
    rintro p (hp|⟨g,i,j,rfl⟩)
    · exact hp 1 D.one_mem
    · have e : (cp (ρ g).val).map (eval (pt 1)) = 0 := by
        rw [cpUnit, Units.val_one, one_mul, mul_one, sub_self]
      exact congrFun (congrFun e i) j
  have hs : ∀ p ∈ T, oper u p ∈ Ideal.span T := by
    rintro p (hp|⟨g,i,j,rfl⟩)
    · apply Ideal.subset_span
      left
      intro g hg
      have hh : van (sh g p) := by
        intro a ha
        rw [evSh]
        exact hp _ (D.mul_mem hg ha)
      have e := htan _ hh
      rw [jetIdentity,shOper,evSh,mul_one] at e
      exact e
    · change ((cp (ρ g).val).map (oper u)) i j ∈ Ideal.span T
      rw [cpStable _ _ (hcomm g), Matrix.mul_apply]
      apply Ideal.sum_mem
      intro r _
      rw [mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (show cp (ρ g).val i r ∈ T from
        Or.inr ⟨g,i,r,rfl⟩))
  intro h hh
  change u * h.val = h.val * u
  apply sub_eq_zero.mp
  rw [← cpDirection]
  apply Matrix.ext
  intro i j
  have hz : eval (pt 1) (oper u (q * cp h.val i j)) = 0 := by
    apply differential (oper u) T (pt 1) ht hs
    intro x hx
    let a : Mat k n := Matrix.of fun i j => x (false,i,j)
    let b : Mat k n := Matrix.of fun i j => x (true,i,j)
    have hab : co a b = x := by
      funext r
      rcases r with ⟨(_|_),i,j⟩ <;> rfl
    obtain ⟨g,hg,hga,hgb⟩ := hclosed a b (by
      rw [hab]
      exact fun p hp => hx p (Or.inl hp))
    have hxt : pt g = x := by unfold pt; rw [hga,hgb,hab]
    have hc : ∀ z : Γ, Commute g (ρ z) := by
      intro z
      have hzero : (cp (ρ z).val).map (eval (pt g)) = 0 := by
        rw [hxt]
        exact Matrix.ext fun r s => hx _ (Or.inr ⟨z,r,s,rfl⟩)
      rw [cpUnit] at hzero
      exact Units.ext (sub_eq_zero.mp hzero)
    rw [map_mul]
    by_cases he : eval x q = 0
    · rw [he,zero_mul]
    · have e : (cp h.val).map (eval (pt g)) = 0 := by
        rw [cpUnit]
        exact sub_eq_zero.mpr (hcut g (hS g hg hc) (by
          change eval (pt g) q ≠ 0
          rw [hxt]
          exact he) h hh).eq
      rw [hxt] at e
      exact mul_eq_zero.mpr (Or.inr (congrFun (congrFun e i) j))
  have hcp : eval (pt 1) (cp h.val i j) = 0 := by
    have e : (cp h.val).map (eval (pt 1)) = 0 := by
      rw [cpUnit, Units.val_one,one_mul,mul_one,sub_self]
    exact congrFun (congrFun e i) j
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hcp,
    zero_mul,add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left hq
end Adj4

namespace Adj4

section
open Polynomial
variable {k : Type} [Field k]

private theorem coeff1mul (p q : Polynomial k) :
    (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  exact mul_coeff_one p q

private def jet (f : kˣ → k) (a : Polynomial k) : Prop :=
  ∃ (d : ℕ) (p : Polynomial k),
    (∀ t : kˣ, p.eval ((t:k)-1) = (t:k)^d * f t) ∧
    p.coeff 0 = a.coeff 0 ∧ p.coeff 1 = a.coeff 1 + d * a.coeff 0

private theorem jetC (c : k) : jet (fun _ : kˣ => c) (C c) := by
  exact ⟨0, C c, by simp⟩

private theorem jetAdd {f g : kˣ → k} {a b : Polynomial k} (hf : jet f a) (hg : jet g b) :
    jet (fun t => f t + g t) (a+b) := by
  obtain ⟨d,p,hp,hp0,hp1⟩ := hf
  obtain ⟨e,q,hq,hq0,hq1⟩ := hg
  refine ⟨d+e, p*(X+1)^e + q*(X+1)^d, ?_, ?_, ?_⟩
  · intro t
    rw [eval_add, eval_mul, eval_mul, eval_pow, eval_pow, hp, hq]
    simp only [eval_add, eval_X, eval_one, sub_add_cancel, pow_add]
    ring
  · simp only [coeff_add, mul_coeff_zero, coeff_X_add_one_pow, Nat.choose_zero_right,
      Nat.cast_one, mul_one, hp0, hq0]
  · simp only [coeff_add, coeff1mul, coeff_X_add_one_pow, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, hp0, hq0, hp1, hq1, Nat.cast_add]
    ring

private theorem jetMul {f g : kˣ → k} {a b : Polynomial k} (hf : jet f a) (hg : jet g b) :
    jet (fun t => f t * g t) (a*b) := by
  obtain ⟨d,p,hp,hp0,hp1⟩ := hf
  obtain ⟨e,q,hq,hq0,hq1⟩ := hg
  refine ⟨d+e, p*q, ?_, ?_, ?_⟩
  · intro t
    rw [eval_mul, hp, hq, pow_add]
    ring
  · rw [mul_coeff_zero, mul_coeff_zero, hp0, hq0]
  · simp only [coeff1mul, mul_coeff_zero, hp0, hq0, hp1, hq1, Nat.cast_add]
    ring

private theorem jetPow (z : ℤ) :
    jet (fun t : kˣ => ((t^z : kˣ) : k)) (C 1 + X * C (z : k)) := by
  refine ⟨(-z).toNat, (X+1)^z.toNat, ?_, ?_, ?_⟩
  · intro t
    rw [eval_pow, eval_add, eval_X, eval_one, sub_add_cancel]
    change ((t ^ z.toNat : kˣ) : k) = ((t ^ (-z).toNat * t^z : kˣ) : k)
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add]
    congr 1
    omega
  · simp [coeff_X_add_one_pow]
  · have hz : (z.toNat : k) = (z : k) + ((-z).toNat : k) := by
      have hh : (z.toNat : ℤ) = z + ((-z).toNat : ℤ) := by omega
      simpa only [Int.cast_add, Int.cast_natCast] using congrArg (fun a : ℤ => (a : k)) hh
    rw [coeff_X_add_one_pow, Nat.choose_one_right, coeff_add, coeff_C, coeff_mul_C, coeff_X]
    simpa using hz

private theorem jetZero [CharZero k] {f : kˣ → k} {a : Polynomial k}
    (hf : jet f a) (hz : ∀ t, f t = 0) : a.coeff 1 = 0 := by
  obtain ⟨d,p,hp,hp0,hp1⟩ := hf
  have h : p*(X+1) = 0 := by
    apply Polynomial.funext
    intro x
    rw [eval_mul, eval_add, eval_X, eval_one, eval_zero]
    by_cases hx : x+1 = 0
    · rw [hx, mul_zero]
    · have h' := hp (Units.mk0 (x+1) hx)
      rw [hz, mul_zero, Units.val_mk0, add_sub_cancel_right] at h'
      rw [h', zero_mul]
  have hne : (X+1 : Polynomial k) ≠ 0 := by
    intro he
    have := congrArg (fun p : Polynomial k => p.eval 0) he
    simp at this
  have he : p = 0 := (mul_eq_zero.mp h).resolve_right hne
  simp only [he, coeff_zero] at hp0 hp1
  simpa [← hp0] using hp1.symm

private theorem jetEval {J : Type} (f : kˣ → J → k) (a : J → Polynomial k)
    (h : ∀ j, jet (fun t => f t j) (a j)) (p : MvPolynomial J k) :
    jet (fun t => MvPolynomial.eval (f t) p) (MvPolynomial.eval₂ C a p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C, MvPolynomial.eval₂_C] using jetC c
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.eval₂_add]
    exact jetAdd hp hq
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval_X, MvPolynomial.eval₂_X]
    exact jetMul hp (h j)

end

open scoped Classical in
theorem torTangent (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (n : ℕ) (D : Subgroup (Matrix (Fin n) (Fin n) k)ˣ) (w : Fin n → ℤ) :
    let I := Fin n
    let M := Matrix I I k
    let J := Bool × I × I
    let coords := fun (a b : M) (q : J) =>
      if q.1 then b q.2.1 q.2.2 else a q.2.1 q.2.2
    let van := fun p : MvPolynomial J k =>
      ∀ g ∈ D, MvPolynomial.eval (coords g.val g.inv) p = 0
    let tangent := fun X : M => ∀ p, van p →
      (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k) (fun q : J =>
        Polynomial.C (coords 1 1 q) + (Polynomial.X : Polynomial k) * Polynomial.C (coords X (-X) q)) p).coeff 1 = 0
    let tor := fun t : kˣ => Matrix.diagonal (fun i => ((t ^ w i : kˣ) : k))
    (∀ t : kˣ, ∃ g ∈ D, g.val = tor t) →
    tangent (Matrix.diagonal (fun i => (w i : k))) := by
  intro I M J coords van tangent tor ht
  let itor := fun t : kˣ => Matrix.diagonal (fun i => ((t ^ (-(w i)) : kˣ) : k))
  intro p hp
  refine jetZero (jetEval (fun t => coords (tor t) (itor t)) _ ?_ p) ?_
  · rintro ⟨b,i,j⟩
    by_cases hij : i = j
    · subst j
      cases b
      · simpa [coords, tor, M, I, Matrix.one_apply] using (jetPow (k := k) (w i))
      · simpa [coords, itor, M, I, Matrix.one_apply, Matrix.neg_apply] using (jetPow (k := k) (-(w i)))
    · cases b <;> simpa [coords, tor, itor, M, I, Matrix.one_apply, Matrix.neg_apply, Matrix.diagonal_apply, hij]
        using (jetC (0 : k))
  · intro t
    obtain ⟨g,hg,he⟩ := ht t
    have hi : g.inv = itor t := by
      apply Units.inv_eq_of_mul_eq_one_right
      rw [he]
      dsimp only [tor, itor]
      rw [Matrix.diagonal_mul_diagonal]
      simp only [zpow_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.diagonal_one]
    simpa only [he, hi] using hp g hg

end Adj4

namespace Adj4

private theorem splitProj {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k Γ V)
    (hss : ∀ U : Submodule k V, (∀ w x, x ∈ U → ρ w x ∈ U) →
      ∃ U' : Submodule k V, (∀ w x, x ∈ U' → ρ w x ∈ U') ∧ IsCompl U U') :
    ∃ Z ∈ Submodule.span k (Set.range fun w => ρ w - 1),
      ∀ w, ρ w * (1-Z) = 1-Z := by
  let S := Algebra.adjoin k (Set.range ρ)
  have hρ (g : Γ) : ρ g ∈ S := Algebra.subset_adjoin ⟨g, rfl⟩
  have hsemi : IsSemisimpleModule S V := by
    refine (isSemisimpleModule_iff S V).mpr ⟨fun U => ?_⟩
    obtain ⟨L, hL, hcompl⟩ := hss (U.restrictScalars k)
      (fun g x hx => U.smul_mem ⟨ρ g, hρ g⟩ hx)
    have hstable : ∀ A ∈ S, ∀ x ∈ L, A x ∈ L := by
      intro A hA
      induction hA using Algebra.adjoin_induction with
      | mem A hA =>
        obtain ⟨g, rfl⟩ := hA
        exact hL g
      | algebraMap a => exact fun x hx => L.smul_mem a hx
      | add A B _ _ hA hB => exact fun x hx => L.add_mem (hA x hx) (hB x hx)
      | mul A B _ _ hA hB => exact fun x hx => hA _ (hB x hx)
    let M : Submodule S V :=
      { L.toAddSubmonoid with smul_mem' := fun A x hx => hstable A.val A.property x hx }
    refine ⟨M, Submodule.disjoint_def.mpr (fun x hx hy =>
      Submodule.disjoint_def.mp hcompl.disjoint x hx hy), ?_⟩
    rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    have hx : x ∈ U.restrictScalars k ⊔ L := by
      rw [hcompl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨a, ha, b, hb, he⟩
  let J := Submodule.span k (Set.range fun g => ρ g - 1)
  have gen (g : Γ) : ρ g - 1 ∈ J := Submodule.subset_span ⟨g, rfl⟩
  have mulJ : ∀ A ∈ S, ∀ B ∈ J, A * B ∈ J := by
    intro A hA
    induction hA using Algebra.adjoin_induction with
    | mem A hA =>
      obtain ⟨g, rfl⟩ := hA
      intro B hB
      induction hB using Submodule.span_induction with
      | mem B hB =>
        obtain ⟨w, rfl⟩ := hB
        have he : ρ g * (ρ w - 1) = (ρ (g*w) - 1) - (ρ g - 1) := by
          rw [map_mul, mul_sub, mul_one]
          abel
        rw [he]
        exact J.sub_mem (gen _) (gen _)
      | zero => rw [mul_zero]; exact J.zero_mem
      | add A B _ _ hA hB => rw [mul_add]; exact J.add_mem hA hB
      | smul a B _ hB => rw [mul_smul_comm]; exact J.smul_mem a hB
    | algebraMap a =>
      intro B hB
      rw [← Algebra.smul_def]
      exact J.smul_mem a hB
    | add A B _ _ hA hB =>
      intro C hC
      rw [add_mul]
      exact J.add_mem (hA C hC) (hB C hC)
    | mul A B _ _ hA hB =>
      intro C hC
      rw [mul_assoc]
      exact hA _ (hB C hC)
  let e := Module.finBasis k V
  let β : Fin (Module.finrank k V) → V := fun i => e i
  let N : Submodule S (Fin (Module.finrank k V) → V) :=
    Submodule.ofLinearComb {f | ∃ B ∈ J, ∀ i, f i = B (e i)}
      ⟨0, 0, J.zero_mem, fun _ => rfl⟩ (by
        rintro f ⟨A,hA,ha⟩ g ⟨B,hB,hb⟩ x y
        refine ⟨x.val * A + y.val * B, J.add_mem (mulJ _ x.property _ hA)
          (mulJ _ y.property _ hB), fun i => ?_⟩
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, ha, hb, LinearMap.add_apply]
        rfl)
  obtain ⟨M, hM⟩ := exists_isCompl N
  have hβ : β ∈ N ⊔ M := by rw [hM.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨f, hf, g, hg, he⟩ := Submodule.mem_sup.mp hβ
  have hfsub := hf
  obtain ⟨B, hB, hBe⟩ := hf
  have hgi (i : Fin (Module.finrank k V)) : (1-B) (e i) = g i := by
    change e i - B (e i) = g i
    rw [← hBe i]
    have he' : f i + g i = e i := congrFun he i
    rw [← he', add_sub_cancel_left]
  refine ⟨B,hB,?_⟩
  intro w
  apply e.ext
  intro i
  change ρ w ((1-B) (e i)) = (1-B) (e i)
  rw [hgi]
  let A : S := ⟨ρ w - 1, S.sub_mem (hρ w) S.one_mem⟩
  have ha : A • β ∈ N := ⟨ρ w - 1, gen w, fun _ => rfl⟩
  have hzero : A • g = 0 := by
    refine Submodule.disjoint_def.mp hM.disjoint _ ?_ (M.smul_mem A hg)
    rw [← he, smul_add] at ha
    simpa only [add_sub_cancel_left] using N.sub_mem ha (N.smul_mem A hfsub)
  exact sub_eq_zero.mp (show ρ w (g i) - g i = 0 from congrFun hzero i)

private theorem transfer {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ τ : Representation k Γ V)
    (ht : ∀ g, LinearMap.trace k V (ρ g) = LinearMap.trace k V (τ g)) :
  let tr := LinearMap.trace k V
  let P (Z : Module.End k V) := ∀ g, tr (τ g * Z) = 0
  ∀ A ∈ Submodule.span k (Set.range fun g => ρ g - 1),
      ∃ C : Module.End k V, (∀ v : V, (∀ g, τ g v = v) → C v = 0) ∧
      (∀ g, tr (ρ g * A) = tr (τ g * C)) ∧ (∀ Z, P Z → P (C * Z)) := by
    intro tr P A hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      refine ⟨τ a - 1, by intro v hv; simp [hv], ?_, ?_⟩
      · intro g
        rw [mul_sub, mul_sub, mul_one, mul_one, ← map_mul, ← map_mul, map_sub, map_sub,
          show tr (ρ (g*a)) = tr (τ (g*a)) from ht _, show tr (ρ g) = tr (τ g) from ht _]
      · intro Z hz g
        rw [sub_mul, one_mul, mul_sub, ← mul_assoc, ← map_mul, map_sub, hz, hz, sub_zero]
    | zero => exact ⟨0, by simp, by simp, fun Z _ g => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨C, c, hc, ac⟩ := hx
      obtain ⟨D, d, hd, ad⟩ := hy
      refine ⟨C+D, by intro v hv; simp [c v hv, d v hv], ?_, ?_⟩
      · intro g
        rw [mul_add, mul_add, map_add, map_add, hc, hd]
      · intro Z hz g
        rw [add_mul, mul_add, map_add, ac _ hz, ad _ hz, add_zero]
    | smul a x _ hx =>
      obtain ⟨C, c, hc, ac⟩ := hx
      refine ⟨a • C, by intro v hv; simp [c v hv], ?_, ?_⟩
      · intro g
        rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, hc]
      · intro Z hz g
        rw [smul_mul_assoc, mul_smul_comm, map_smul, ac _ hz, smul_zero]

theorem traceGap {k Γ Y V : Type} [Field k] [CharZero k] [TopologicalSpace k]
    [T2Space k] [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (F : Y → Γ) (A B : Representation k Γ V) :
    let fixed := fun R : Representation k Γ V =>
      ⨅ g : Γ, LinearMap.ker (R g - (1 : Module.End k V))
    let tr := fun (R : Representation k Γ V) (g : Γ) => LinearMap.trace k V (R g)
    (∀ E : Submodule k V, (∀ g, ∀ x ∈ E, A g x ∈ E) →
      ∃ E' : Submodule k V, (∀ g, ∀ x ∈ E', A g x ∈ E') ∧ IsCompl E E') →
    Continuous (tr A) → Continuous (tr B) →
    Dense {g : Γ | ∃ y : Y, ∃ a : Γ, g = a * F y * a⁻¹} →
    fixed A < fixed B → ∃ y : Y, tr A (F y) ≠ tr B (F y) := by
  classical
  intro fixed tr hss ha hb hd hlt
  by_contra h
  have hy (y : Y) : tr A (F y) = tr B (F y) := by
    by_contra e
    exact h ⟨y,e⟩
  have inv (R : Representation k Γ V) (a g : Γ) : tr R (a*g*a⁻¹) = tr R g := by
    dsimp only [tr]
    rw [map_mul R, map_mul R, LinearMap.trace_mul_cycle, ← map_mul R, inv_mul_cancel, map_one R, one_mul]
  have ht (g : Γ) : tr A g = tr B g := by
    refine closure_minimal (s := {g : Γ | ∃ y : Y, ∃ a : Γ, g = a * F y * a⁻¹})
      (t := {g : Γ | tr A g = tr B g}) ?_ (isClosed_eq ha hb) (hd g)
    rintro _ ⟨y,a,rfl⟩
    change tr A (a * F y * a⁻¹) = tr B (a * F y * a⁻¹)
    rw [inv, inv, hy]
  have hf (R : Representation k Γ V) (x : V) : x ∈ fixed R ↔ ∀ g, R g x = x := by
    simp only [fixed, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      one_apply_eq_self, sub_eq_zero]
  obtain ⟨v,hv,hva⟩ : ∃ v, v ∈ fixed B ∧ v ∉ fixed A := by
    by_contra hn
    exact hlt.not_ge (fun v hv => Classical.byContradiction fun e => hn ⟨v,hv,e⟩)
  obtain ⟨Z,hZ,hproj⟩ := splitProj A hss
  let P : Module.End k V := 1 - Z
  have hA (g : Γ) : A g * P = P := hproj g
  have hp (x : V) : P x ∈ fixed A :=
    (hf _ _).mpr fun g => DFunLike.congr_fun (hA g) x
  have hB (g : Γ) : B g * P = P := by
    apply LinearMap.ext
    intro x
    exact (hf _ _).mp (hlt.le (hp x)) g
  have hkill (x : V) (hx : x ∈ fixed A) : Z x = 0 := by
    have h0 : ∀ T ∈ Submodule.span k (Set.range fun g => A g - 1), T x = 0 := by
      intro T hT
      induction hT using Submodule.span_induction with
      | mem T hT =>
        obtain ⟨g,rfl⟩ := hT
        exact sub_eq_zero.mpr ((hf A x).mp hx g)
      | zero => rfl
      | add T S _ _ hT hS => rw [LinearMap.add_apply,hT,hS,add_zero]
      | smul c T _ hT => rw [LinearMap.smul_apply,hT,smul_zero]
    exact h0 Z hZ
  obtain ⟨C,hC,htr,hleft⟩ := transfer A B ht Z hZ
  let D : Module.End k V := 1 - C - P
  have hDP : D * P = 0 := by
    apply LinearMap.ext
    intro x
    change P x - C (P x) - (P x - Z (P x)) = 0
    rw [hC _ ((hf _ _).mp (hlt.le (hp x))), hkill _ (hp x), sub_self]
  have hne : v - P v ≠ 0 := fun e => hva ((sub_eq_zero.mp e).symm ▸ hp v)
  have hDv : D (v - P v) = v - P v := by
    rw [map_sub, show D (P v) = 0 from DFunLike.congr_fun hDP v, sub_zero]
    change v - C v - P v = v - P v
    rw [hC _ ((hf _ _).mp hv), sub_zero]
  let L := LinearMap.trace k V
  have hdg (g : Γ) : L (B g * D) = 0 := by
    have et : L (A g * (1-P)) = L (B g * C) := by
      rw [show 1-P = Z by dsimp only [P]; abel]
      exact htr g
    rw [mul_sub, mul_one, hA, map_sub] at et
    dsimp only [D]
    rw [mul_sub, mul_sub, mul_one, hB, map_sub, map_sub, ← et,
      show L (B g) = L (A g) from (ht g).symm]
    abel
  have hn (n : ℕ) : (D ^ (n+1)) * P = 0 ∧ ∀ g, L (B g * D ^ (n+1)) = 0 := by
    induction n with
    | zero =>
      rw [zero_add, pow_one]
      exact ⟨hDP,hdg⟩
    | succ n ih =>
      rw [pow_succ' _ (n+1)]
      refine ⟨by rw [mul_assoc, ih.1, mul_zero], ?_⟩
      intro g
      let T := D ^ (n+1)
      have hz : L (B g * (P * T)) = 0 := by
        rw [← mul_assoc,hB]
        change LinearMap.trace k V (P * T) = 0
        rw [LinearMap.trace_mul_comm, show T * P = 0 from ih.1, map_zero]
      have hc : L (B g * (C * T)) = 0 := hleft T ih.2 g
      change L (B g * ((1 - C - P) * T)) = 0
      rw [sub_mul, sub_mul, one_mul, mul_sub, mul_sub, map_sub, map_sub, hz, hc,
        show L (B g * T) = 0 from ih.2 g, sub_zero, sub_zero]
  apply LeviTwist.noFixed D (v - P v) hne hDv
  intro n
  simpa only [map_one, one_mul] using (hn n).2 1

end Adj4

set_option maxHeartbeats 2200000 in
theorem Conjectures.LanglandsBridges.V4BoundaryAdjointTangentTraceSeparation : (by
  classical
  exact
    ∀ (k Γ Y : Type) [Field k] [IsAlgClosed k] [CharZero k]
      [TopologicalSpace k] [T2Space k] [Group Γ] [TopologicalSpace Γ]
      (n : ℕ) (F : Y → Γ),
    let I := Fin n
    let M := Matrix I I k
    let J := Bool × I × I
    let coords := fun (a b : M) (q : J) =>
      if q.1 then b q.2.1 q.2.2 else a q.2.1 q.2.2
    ∀ (D : Subgroup Mˣ) (L : Submodule k M)
      (ρ σ : Γ →* Mˣ) (A B : Representation k Γ L) (w : I → ℤ),
    let van := fun p : MvPolynomial J k =>
      ∀ g ∈ D, MvPolynomial.eval (coords g.val g.inv) p = 0
    let tangent := fun X : M => ∀ p, van p →
      (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k) (fun q : J =>
        Polynomial.C (coords 1 1 q) + (Polynomial.X : Polynomial k) * Polynomial.C (coords X (-X) q)) p).coeff 1 = 0
    let fixed := fun R : Representation k Γ L =>
      ⨅ g : Γ, LinearMap.ker (R g - (1 : Module.End k L))
    let tr := fun (R : Representation k Γ L) (g : Γ) => LinearMap.trace k L (R g)
    let tor := fun t : kˣ => Matrix.diagonal (fun i => ((t ^ w i : kˣ) : k))
    let stable := fun E : Submodule k L => ∀ g, ∀ x ∈ E, A g x ∈ E
    (∀ a b : M, (∀ p, van p → MvPolynomial.eval (coords a b) p = 0) →
      ∃ g ∈ D, g.val = a ∧ g.inv = b) →
    (∀ X : M, X ∈ L ↔ tangent X) →
    (∀ g x, (A g x).val = (ρ g).val * x.val * (ρ g).inv) →
    (∀ g x, (B g x).val = (σ g).val * x.val * (σ g).inv) →
    (∀ g, σ g * (ρ g)⁻¹ ∈ D) →
    (∃ S : Finset Mˣ, ∀ g ∈ D, (∀ a : Γ, Commute g (ρ a)) →
      ∃ u ∈ S, ∀ h ∈ D, Commute (u⁻¹*g) h) →
    (∀ t : kˣ, ∃ g ∈ D, g.val = tor t ∧ ∀ a : Γ, Commute g (σ a)) →
    (∃ h ∈ D, ∃ i j : I, h.val i j ≠ 0 ∧ w i ≠ w j) →
    (∀ E, stable E → ∃ E', stable E' ∧ IsCompl E E') →
    Continuous (tr A) → Continuous (tr B) →
    Dense {g : Γ | ∃ y : Y, ∃ a : Γ, g = a * F y * a⁻¹} →
    (∀ X ∈ fixed A, ∀ h ∈ D, Commute X.val h.val) ∧
    (∃ X : L, X.val = Matrix.diagonal (fun i => (w i : k)) ∧
      X ∈ fixed B ∧ X ∉ fixed A) ∧
    fixed A < fixed B ∧ ∃ y : Y, tr A (F y) ≠ tr B (F y)) := by
  classical
  intro k Γ Y _ _ _ _ _ _ _ n F I M J coords D L ρ σ A B w van tangent fixed tr tor stable
    hclosed hL hA hB hrel hfinite htor hdiff hss hcontA hcontB hd
  have hfix (R : Representation k Γ L) (τ : Γ →* Mˣ)
      (hR : ∀ g x, (R g x).val = (τ g).val * x.val * (τ g).inv) (x : L) :
      x ∈ fixed R ↔ ∀ g, Commute x.val (τ g).val := by
    dsimp only [fixed]
    rw [Submodule.mem_iInf]
    constructor
    · intro hx g
      have he : R g x = x := by
        have hg := hx g
        rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hg
        exact hg
      change x.val * (τ g).val = (τ g).val * x.val
      calc
        _ = ((τ g).val * x.val * (τ g).inv) * (τ g).val := by rw [← hR, he]
        _ = _ := by rw [mul_assoc, (τ g).inv_val, mul_one]
    · intro hx g
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
      apply Subtype.ext
      rw [hR, ← (hx g).eq, mul_assoc, (τ g).val_inv, mul_one]
  have hc : ∀ x ∈ fixed A, ∀ h ∈ D, Commute x.val h.val := by
    intro x hx
    exact Adj4.central k Γ n D ρ x.val hclosed hfinite ((hL x.val).mp x.property)
      ((hfix A ρ hA x).mp hx)
  have hle : fixed A ≤ fixed B := by
    intro x hx
    apply (hfix B σ hB x).mpr
    intro g
    have hh := (hc x hx _ (hrel g)).mul_right ((hfix A ρ hA x).mp hx g)
    rw [← Units.val_mul, inv_mul_cancel_right] at hh
    exact hh
  let Z : M := Matrix.diagonal (fun i => (w i : k))
  have hZ : tangent Z := by
    apply Adj4.torTangent k n D w
    intro t
    obtain ⟨g,hg,he,_⟩ := htor t
    exact ⟨g,hg,he⟩
  let x : L := ⟨Z, (hL Z).mpr hZ⟩
  have hxB : x ∈ fixed B := by
    apply (hfix B σ hB x).mpr
    intro g
    let t : kˣ := Units.mk0 (2 : k) (by norm_num)
    obtain ⟨h,_,he,hh⟩ := htor t
    have eq : tor t * (σ g).val = (σ g).val * tor t := by
      rw [← he]
      exact congrArg (fun a : Mˣ => a.val) (hh g).eq
    change Matrix.diagonal (fun i => (w i : k)) * (σ g).val =
      (σ g).val * Matrix.diagonal (fun i => (w i : k))
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : (σ g).val i j = 0
    · rw [hij, zero_mul, mul_zero]
    have hij' := congrArg (fun a : M => a i j) eq
    dsimp only [tor] at hij'
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm ((σ g).val i j)] at hij'
    have hpow := mul_right_cancel₀ hij hij'
    have hrat : (((2 : ℚ)^w i : ℚ) : k) = (((2 : ℚ)^w j : ℚ) : k) := by
      simpa only [Rat.cast_zpow, Rat.cast_ofNat, Units.val_zpow_eq_zpow_val, t, Units.val_mk0]
        using hpow
    have heq : w i = w j := (zpow_right_strictMono₀ (show (1:ℚ) < 2 by norm_num)).injective
      (Rat.cast_injective (α := k) hrat)
    rw [heq, mul_comm]
  have hxA : x ∉ fixed A := by
    intro hx
    obtain ⟨h,hh,i,j,hij,hw⟩ := hdiff
    have he : Matrix.diagonal (fun i => (w i : k)) * h.val =
        h.val * Matrix.diagonal (fun i => (w i : k)) := (hc x hx h hh).eq
    have he' := congrArg (fun a : M => a i j) he
    change (Matrix.diagonal (fun i => (w i : k)) * h.val) i j =
      (h.val * Matrix.diagonal (fun i => (w i : k))) i j at he'
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (h.val i j)] at he'
    exact hw (Int.cast_injective (α := k) (mul_right_cancel₀ hij he'))
  have hlt : fixed A < fixed B := lt_of_le_not_ge hle (fun h => hxA (h hxB))
  exact ⟨hc, ⟨x,rfl,hxB,hxA⟩, hlt, Adj4.traceGap F A B hss hcontA hcontB hd hlt⟩
