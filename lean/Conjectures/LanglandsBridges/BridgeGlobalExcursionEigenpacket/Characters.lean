import Mathlib
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Coordinates

namespace Exc1198
open MvPolynomial
noncomputable section
variable {k : Type} [Field k] {n : ℕ}
    (H : Subgroup (Mat k n)ˣ) (m : ℕ) (K : Subgroup (Mat k n)ˣ)

def HClosed :=
  ∀ g : (Mat k n)ˣ, (∀ p : MvPolynomial (Fin n × Fin n) k, (∀ h : H,
    eval (fun t => h.val.val t.1 t.2) p = 0) → eval (fun t => g.val t.1 t.2) p = 0) → g ∈ H

def point (x : Tu H m) : Idx n m → k := fun t => coord H m t x

def readP : MvPolynomial (Idx n m) k →ₐ[k] A H m :=
  (aeval (coord H m) : MvPolynomial (Idx n m) k →ₐ[k] Fn H m).rangeRestrict

theorem readP_apply (p : MvPolynomial (Idx n m) k) (x : Tu H m) :
    (readP H m p).val x = eval (point H m x) p := by
  change aeval (coord H m) p x = _
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p t hp => simp [hp,point]

theorem coordClosed (hc : HClosed H) (z : Idx n m → k)
    (hz : ∀ p, (∀ x : Tu H m, eval (point H m x) p = 0) → eval z p = 0) :
    ∃ x : Tu H m, point H m x = z := by
  let L (i : Fin m) : Mat k n := Matrix.of fun r s => z (true,i,r,s)
  let R (i : Fin m) : Mat k n := Matrix.of fun r s => z (false,i,r,s)
  have a (i : Fin m) : L i * R i = 1 := by
    ext r s
    let p : MvPolynomial (Idx n m) k :=
      (∑ j : Fin n, X (true,i,r,j) * X (false,i,j,s)) - C ((1 : Mat k n) r s)
    have h : eval z p = 0 := by
      apply hz
      intro x
      have e := congrArg (fun w : Mat k n => w r s) (Units.mul_inv (x i).val)
      simpa [p,point,coord,sub_eq_zero,Matrix.mul_apply] using e
    simpa [p,sub_eq_zero,L,R,Matrix.mul_apply] using h
  let g (i : Fin m) : (Mat k n)ˣ := ⟨L i,R i,a i,mul_eq_one_comm.mp (a i)⟩
  have hg (i : Fin m) : g i ∈ H := by
    apply hc
    intro p hp
    have h := hz (rename (fun t => (true,i,t)) p) (by
      intro x
      rw [eval_rename]
      exact hp (x i))
    rw [eval_rename] at h
    exact h
  refine ⟨fun i => ⟨g i,hg i⟩,?_⟩
  funext t
  rcases t with ⟨b,i,r,s⟩
  cases b <;> rfl

theorem proper_pt [IsAlgClosed k] {σ : Type} [Finite σ] {J : Ideal (MvPolynomial σ k)}
    (hp : J ≠ ⊤) : ∃ z : σ → k, ∀ p ∈ J, eval z p = 0 := by
  by_contra! hn
  have h : zeroLocus k J = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨p,hp,he⟩ := hn x
    exact he (by simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp hx p hp)
  apply hp
  rw [← Ideal.radical_eq_top,← vanishingIdeal_zeroLocus_eq_radical (K := k),h,vanishingIdeal_empty]

theorem character [IsAlgClosed k] (hc : HClosed H)
    (E : A H m →ₗ[k] I H m K) (h1 : E 1 = 1)
    (mul : ∀ (a : I H m K) (x : A H m), (E (toA a * x)).val = a.val * (E x).val)
    (χ : I H m K →ₐ[k] k) :
    ∃ x : Tu H m, ∀ f : I H m K, χ f = f.val x := by
  let P := MvPolynomial (Idx n m) k
  let π := readP H m
  let J : Ideal P := Submodule.ofLinearComb {p | ∀ g : A H m, χ (E (π p * g)) = 0}
    ⟨0,by intro g; rw [map_zero,zero_mul,map_zero,map_zero]⟩ (by
      intro p hp q hq a b g
      change χ (E (π (a*p+b*q) * g)) = 0
      rw [map_add π,map_mul π,map_mul π,add_mul,mul_comm (π a),mul_comm (π b),mul_assoc,mul_assoc,
        map_add,map_add,hp _,hq _,add_zero])
  have hj : J ≠ ⊤ := by
    intro h
    have h0 : (1 : P) ∈ J := (J.eq_top_iff_one).mp h
    have e : χ (E (π 1 * 1)) = 0 := h0 1
    rw [map_one,one_mul,h1,map_one] at e
    exact one_ne_zero e
  obtain ⟨z,hz⟩ := proper_pt hj
  obtain ⟨x,hx⟩ := coordClosed H m hc z (by
    intro p hp
    have eq : π p = 0 := by
      apply Subtype.ext
      funext x
      exact (readP_apply H m p x).trans (hp x)
    apply hz
    intro g
    rw [eq,zero_mul,map_zero,map_zero])
  refine ⟨x,?_⟩
  intro f
  obtain ⟨p,hp⟩ := (mem_A _).mp (toA f).property
  have eq : π p = toA f := Subtype.ext (funext fun x => (readP_apply H m p x).trans (hp x).symm)
  have h : p - C (χ f) ∈ J := by
    intro g
    change χ (E (π (p - C (χ f)) * g)) = 0
    have c : π (C (χ f)) = algebraMap k (A H m) (χ f) := π.commutes _
    have e : E (toA f * g) = f * E g := Subtype.ext (mul f g)
    rw [map_sub,eq,c,sub_mul,← Algebra.smul_def,map_sub,e,map_smul,map_sub,map_mul,map_smul,
      smul_eq_mul,sub_self]
  have hy := hz _ h
  rw [← hx,map_sub,eval_C,sub_eq_zero] at hy
  exact hy.symm.trans (hp x).symm

end
end Exc1198
namespace Exc1198
open MvPolynomial
noncomputable section
variable {k : Type} [Field k] {n : ℕ}
    (H : Subgroup (Mat k n)ˣ) (m : ℕ) (K : Subgroup (Mat k n)ˣ)

abbrev UIdx (n m : ℕ) := Fin m × Fin n × Fin n

def Closed (x : Tu H m) :=
  let conj := fun (g : (Mat k n)ˣ) (i : Fin m) => g.val * (x i).val.val * (↑g⁻¹ : Mat k n)
  let ev := fun (B : Fin m → Mat k n) (f : MvPolynomial (UIdx n m) k) =>
    eval (fun t => B t.1 t.2.1 t.2.2) f
  ∀ B, (∀ f, (∀ g : K, ev (conj g.val) f = 0) → ev B f = 0) → ∃ g : K, conj g.val = B

def imageCoord (x : Tu H m) (g : K) (t : UIdx n m) : k :=
  (g.val.val * (x t.1).val.val * (↑g.val⁻¹ : Mat k n)) t.2.1 t.2.2

def orbIdeal (x : Tu H m) : Ideal (MvPolynomial (UIdx n m) k) :=
  vanishingIdeal k (Set.range (imageCoord H m K x))

theorem mem_orbIdeal (x : Tu H m) (p : MvPolynomial (UIdx n m) k) :
    p ∈ orbIdeal H m K x ↔ ∀ g : K, eval (imageCoord H m K x g) p = 0 := by
  rw [orbIdeal,mem_vanishingIdeal_iff]
  simp only [Set.forall_mem_range,aeval_eq_eval]

def regularP : MvPolynomial (UIdx n m) k →ₐ[k] A H m :=
  (readP H m).comp (rename (fun t => (true,t)))

theorem evanish (E : A H m →ₗ[k] I H m K)
    (pres : ∀ W : Submodule k (Fn H m),
      (∀ h : K.subgroupOf H, ∀ x ∈ W, τ H m h.val x ∈ W) →
      ∀ x : A H m, x.val ∈ W → (E x).val ∈ W)
    (x : Tu H m) (p : MvPolynomial (UIdx n m) k) (hp : p ∈ orbIdeal H m K x) :
    (E (regularP H m p)).val x = 0 := by
  let W : Submodule k (Fn H m) := Submodule.ofLinearComb
    {f | ∀ g : K.subgroupOf H, f (fun i => g.val * x i * g.val⁻¹) = 0}
    ⟨0,fun _ => rfl⟩ (by
      intro f hf l hl a b g
      rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hf g,hl g,smul_zero,smul_zero,add_zero])
  have st : ∀ h : K.subgroupOf H, ∀ f ∈ W, τ H m h.val f ∈ W := by
    intro h f hf g
    have e := hf (h⁻¹*g)
    change f (fun i => h.val⁻¹ * (g.val * x i * g.val⁻¹) * h.val) = 0
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,mul_assoc] using e
  have hw : (regularP H m p).val ∈ W := by
    intro g
    change (readP H m (rename (fun t => (true,t)) p)).val _ = _
    rw [readP_apply,eval_rename]
    exact (mem_orbIdeal H m K x p).mp hp ⟨g.val.val,g.property⟩
  have eq := pres W st _ hw (1 : K.subgroupOf H)
  simpa only [Subgroup.coe_one,one_mul,inv_one,mul_one] using eq

theorem unique [IsAlgClosed k] (hk : K ≤ H)
    (E : A H m →ₗ[k] I H m K) (h1 : E 1 = 1)
    (pres : ∀ W : Submodule k (Fn H m),
      (∀ h : K.subgroupOf H, ∀ x ∈ W, τ H m h.val x ∈ W) →
      ∀ x : A H m, x.val ∈ W → (E x).val ∈ W)
    (x y : Tu H m) (hx : Closed H m K x) (hy : Closed H m K y)
    (eq : ∀ f : I H m K, f.val x = f.val y) :
    ∃ g : K.subgroupOf H, ∀ i, y i = g.val * x i * g.val⁻¹ := by
  have hne : orbIdeal H m K x ⊔ orbIdeal H m K y ≠ ⊤ := by
    intro h
    obtain ⟨p,hp,q,hq,e⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
    have vp := evanish H m K E pres x p hp
    have vq := evanish H m K E pres y q hq
    rw [eq] at vp
    have ee := congrArg (fun r => (E (regularP H m r)).val y) e
    change (E (regularP H m (p+q))).val y = (E (regularP H m 1)).val y at ee
    rw [map_add,map_add,map_one,h1] at ee
    change (E (regularP H m p)).val y + (E (regularP H m q)).val y = 1 at ee
    rw [vp,vq,add_zero] at ee
    exact zero_ne_one ee
  obtain ⟨z,hz⟩ := proper_pt hne
  let B : Fin m → Mat k n := fun i => Matrix.of fun r s => z (i,r,s)
  obtain ⟨a,ha⟩ := hx B (fun p hp => hz p ((le_sup_left : orbIdeal H m K x ≤ orbIdeal H m K x ⊔ orbIdeal H m K y) ((mem_orbIdeal H m K x p).mpr hp)))
  obtain ⟨b,hb⟩ := hy B (fun p hp => hz p ((le_sup_right : orbIdeal H m K y ≤ orbIdeal H m K x ⊔ orbIdeal H m K y) ((mem_orbIdeal H m K y p).mpr hp)))
  let g := b⁻¹ * a
  refine ⟨⟨⟨g.val,hk g.property⟩,g.property⟩,?_⟩
  intro i
  have e : a.val * (x i).val * a.val⁻¹ = b.val * (y i).val * b.val⁻¹ :=
    Units.ext (congrFun (ha.trans hb.symm) i)
  apply Subtype.ext
  change (y i).val = (b.val⁻¹*a.val)*(x i).val*(b.val⁻¹*a.val)⁻¹
  simpa [mul_assoc] using congrArg (fun t => b.val⁻¹ * t * b.val) e.symm

end
end Exc1198
