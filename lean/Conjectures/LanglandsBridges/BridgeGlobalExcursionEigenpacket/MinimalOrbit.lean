import Mathlib
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Ascent
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Assembly

namespace ExcMinimal
open MvPolynomial OrbitLift

noncomputable section

variable {k : Type} [Field k] {n m : ℕ}
variable {H K : Subgroup (Mat k n)ˣ}

abbrev P (k : Type) [Field k] (n m : ℕ) := MvPolynomial (Ind n m) k

def mat (x : Fin m → H) : Fin m → Mat k n := fun i => (x i).val.val

def V (K : Subgroup (Mat k n)ˣ) (A : Fin m → Mat k n) : Ideal (P k n m) :=
  ⨅ g : K, RingHom.ker (eval (co (act g.val A)))

lemma mem (A : Fin m → Mat k n) (f : P k n m) :
    f ∈ V K A ↔ ∀ g : K, eval (co (act g.val A)) f = 0 := by
  simp only [V,Submodule.mem_iInf,RingHom.mem_ker]

def cl (K : Subgroup (Mat k n)ˣ) (A B : Fin m → Mat k n) :=
  ∀ f, f ∈ V K A → eval (co B) f = 0

variable {A B D : Fin m → Mat k n}

lemma self : cl K A A := by
  intro f hf
  simpa only [Subgroup.coe_one,OrbitLift.one] using (mem _ _).mp hf 1

lemma rotate (h : cl K A B) (g : K) : cl K A (act g.val B) := by
  intro f hf
  obtain ⟨q,hq⟩ := tr g.val f
  rw [← hq]
  apply h
  apply (mem _ _).mpr
  intro u
  rw [hq, OrbitLift.mul]
  exact (mem _ _).mp hf (g*u)

lemma mono (h : cl K A B) : V K A ≤ V K B :=
  fun f hf => (mem _ _).mpr (fun u => rotate h u f hf)

lemma trans (h : cl K A B) (h' : cl K B D) : cl K A D :=
  fun p hp => h' p (mono h hp)

def Z (k : Type) [Field k] (n : ℕ) (i : Fin m) : Mat (P k n m) n :=
  Matrix.of (fun a b => X (i,a,b))

lemma evZ (B : Fin m → Mat k n) (i : Fin m) : (eval (co B)).mapMatrix (Z k n i) = B i := by
  ext a b
  simp [RingHom.mapMatrix_apply,Z,co]

lemma det_act (g : (Mat k n)ˣ) (A : Fin m → Mat k n) (i : Fin m) :
    (act g A i).det = (A i).det := by
  rw [act,Matrix.det_mul,Matrix.det_mul,mul_comm g.val.det,mul_assoc,
    ← Matrix.det_mul,Units.mul_inv,Matrix.det_one,mul_one]

lemma det_eq (h : cl K A B) (i : Fin m) : (B i).det = (A i).det := by
  have e := h ((Z k n i).det - C (A i).det) ((mem _ _).mpr (fun g => by
    rw [map_sub,eval_C,RingHom.map_det,evZ,det_act,sub_self]))
  rwa [map_sub,eval_C,RingHom.map_det,evZ,sub_eq_zero] at e

def move (le : K ≤ H) (g : K) (x : Fin m → H) (i : Fin m) : H :=
  let u : H := ⟨g.val,le g.property⟩
  u * x i * u⁻¹

lemma lift (hc : ∀ g : (Mat k n)ˣ, (∀ p : MvPolynomial (Fin n × Fin n) k,
    (∀ h : H, eval (fun t => h.val.val t.1 t.2) p = 0) →
    eval (fun t => g.val t.1 t.2) p = 0) → g ∈ H)
    (le : K ≤ H) {x : Fin m → H} (h : cl K (mat x) B) :
    ∃ y : Fin m → H, mat y = B := by
  have e (i : Fin m) : IsUnit (B i) := by
    rw [Matrix.isUnit_iff_isUnit_det,det_eq h]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (x i).val.isUnit
  have q (i : Fin m) : (e i).unit ∈ H := by
    apply hc
    intro p hp
    let j : Fin n × Fin n → Ind n m := fun t => (i,t)
    have z := h (rename j p) ((mem _ _).mpr (fun g => by
      rw [eval_rename]
      exact hp (move le g x i)))
    rw [eval_rename] at z
    exact z
  exact ⟨fun i => ⟨(e i).unit,q i⟩,rfl⟩


lemma maximal (A : Fin m → Mat k n) (K : Subgroup (Mat k n)ˣ) :
    ∃ B, cl K A B ∧ ∀ D, cl K B D → V K D ≤ V K B := by
  let S : Set (Ideal (P k n m)) := {I | ∃ B, cl K A B ∧ V K B = I}
  obtain ⟨_,⟨B,hB,rfl⟩,hm⟩ := wellFounded_gt.has_min S ⟨V K A,A,self,rfl⟩
  refine ⟨B,hB,fun D hD => ?_⟩
  by_contra he
  exact hm (V K D) ⟨D,trans hB hD,rfl⟩ (lt_of_le_not_ge (mono hD) he)

lemma isClosed (A : Fin m → Mat k n)
    (hm : ∀ D, cl K A D → V K D ≤ V K A) (q : P k n m)
    (hq : eval (co (act 1 A)) q ≠ 0)
    (hp : ∀ D, cl K A D → eval (co D) q ≠ 0 → ∃ g : K, act g.val A = D) :
    ∀ B, cl K A B → ∃ g : K, act g.val A = B := by
  intro B hB
  have ex : ∃ u : K, eval (co (act u.val B)) q ≠ 0 := by
    by_contra! h
    exact hq ((mem A q).mp (hm B hB ((mem B q).mpr h)) 1)
  obtain ⟨u,hu⟩ := ex
  obtain ⟨g,hg⟩ := hp _ (rotate hB u) hu
  refine ⟨u⁻¹*g,?_⟩
  rw [Subgroup.coe_mul,Subgroup.coe_inv,← OrbitLift.mul,hg,OrbitLift.mul,inv_mul_cancel,OrbitLift.one]

abbrev Wide (n m : ℕ) := Bool × Ind n m
def arr (x : Fin m → H) (t : Wide n m) :=
  (if t.1 then (x t.2.1).val.val else (↑((x t.2.1).val⁻¹) : Mat k n)) t.2.2.1 t.2.2.2

def graphPoly (A : Fin m → Mat k n) (t : Wide n m) : P k n m :=
  if t.1 then X t.2 else
    C (A t.2.1).det⁻¹ * (Z k n t.2.1).adjugate t.2.2.1 t.2.2.2

lemma graphEval (x : Fin m → H) (A : Fin m → Mat k n)
    (hd : ∀ i, (mat x i).det = (A i).det)
    (p : MvPolynomial (Wide n m) k) :
    eval (co (mat x)) (aeval (graphPoly A) p) = eval (arr x) p := by
  have step (t : Wide n m) : eval (co (mat x)) (graphPoly A t) = arr x t := by
    rcases t with ⟨b,i,r,s⟩
    cases b
    · have cj : (mat x i).adjugate = (mat x i).det • (↑(x i).val⁻¹ : Mat k n) := by
        rw [← one_mul (mat x i).adjugate,← Units.inv_mul (x i).val,mul_assoc]
        unfold mat
        rw [Matrix.mul_adjugate,Matrix.mul_smul,mul_one]
      have hn : (mat x i).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp (x i).val.isUnit).ne_zero
      change eval (co (mat x)) (C (A i).det⁻¹ * (Z k n i).adjugate r s) =
        (↑(x i).val⁻¹ : Mat k n) r s
      rw [map_mul,eval_C,← hd]
      change _ * (eval (co (mat x))).mapMatrix (Z k n i).adjugate r s = _
      rw [RingHom.map_adjugate,evZ,cj,Matrix.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ hn]
    · exact eval_X (f := co (mat x)) (i,r,s)
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p t hp => simp only [map_mul,aeval_X,hp,step,eval_X]

lemma value (le : K ≤ H) {x y : Fin m → H} (hy : cl K (mat x) (mat y))
    (p : MvPolynomial (Wide n m) k)
    (hi : ∀ g : K, eval (arr (move le g x)) p = eval (arr x) p) :
    eval (arr y) p = eval (arr x) p := by
  let q := aeval (graphPoly (mat x)) p - C (eval (arr x) p)
  have e : q ∈ V K (mat x) := by
    apply (mem _ _).mpr
    intro g
    change eval (co (mat (move le g x))) q = 0
    unfold q
    rw [map_sub,eval_C,graphEval (move le g x) (mat x) (fun i => det_act g.val (mat x) i),hi,sub_self]
  have z := hy q e
  unfold q at z
  rwa [map_sub,eval_C,graphEval y _ (det_eq hy),sub_eq_zero] at z

lemma orbitClosed (K : Subgroup (Mat k n)ˣ) (A : Fin m → Mat k n)
    (hm : ∀ D, cl K A D → V K D ≤ V K A) (q : P k n m)
    (hq : eval (co (act 1 A)) q ≠ 0)
    (hp : ∀ D, (∀ f, (∀ u : K, eval (co (act u.val A)) f = 0) →
      eval (co D) f = 0) → eval (co D) q ≠ 0 → ∃ g : K, act g.val A = D) :
    ∀ D, (∀ f, (∀ u : K, eval (co (act u.val A)) f = 0) →
      eval (co D) f = 0) → ∃ g : K, act g.val A = D := by
  intro D hd
  exact isClosed A hm q hq
    (fun B hB => hp B (fun p h => hB p ((mem (K:=K) A p).mpr h))) D
    (fun p h => hd p ((mem (K:=K) A p).mp h))

theorem minimal : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    (∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥) →
    ∀ K : Subgroup Mˣ, K ≤ H → (K.subgroupOf H).Normal →
      (K.subgroupOf H).FiniteIndex →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
    let X := Fin m → H
    let act := fun (g : K) (x : X) (i : Fin m) =>
      g.val * (x i).val * g.val⁻¹
    let regular := fun f : X → k =>
      ∃ p : MvPolynomial (Bool × Fin m × Fin n × Fin n) k,
        ∀ x : X, f x = MvPolynomial.eval (fun t =>
          (if t.1 then (x t.2.1).val.val else (↑((x t.2.1).val⁻¹) : M)) t.2.2.1 t.2.2.2) p
    let invariant := fun f : X → k => ∀ (g : K) (x y : X),
      (∀ i, (y i).val = act g x i) → f y = f x
    let good := fun x : X =>
      let R := Algebra.adjoin k (Set.range (fun i => (x i).val.val))
      ∀ a ∈ R, (∀ b ∈ R, Matrix.trace (a*b) = 0) → a = 0
    ∀ x : X, ∃ y : X, good y ∧ ∀ f : X → k, regular f → invariant f → f y = f x) := by
  intro k _ _ _ n m M H val hc hr K le norm fi kc X act regular invariant good x
  obtain ⟨B,hb,hm⟩ := maximal (mat x) K
  obtain ⟨y,rfl⟩ := lift hc le hb
  refine ⟨y,?_,?_⟩
  · obtain ⟨q,hq,hp⟩ := OCB.main OrbitChev.prin k n m H hc y K le kc
    apply Assemble1183.all AscGlue.ascent k n m H hc hr y K le norm fi kc
    exact orbitClosed K (mat y) hm q hq hp
  · rintro f ⟨p,hp⟩ hi
    rw [hp,hp]
    refine value le hb p ?_
    intro g
    have e := hi g x (move le g x) (fun _ => rfl)
    rw [hp,hp] at e
    exact e

end
end ExcMinimal
