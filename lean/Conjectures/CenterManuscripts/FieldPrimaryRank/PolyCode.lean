import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Attain
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildModulus
import Conjectures.CenterManuscripts.FieldPrimaryRank.ResidueSpec

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical

open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
open FieldSysCommon Computable Build
namespace Code
variable {X : Type} [Primcodable X]

variable {I : Type} [Fintype I]

def every (f : I → Bool) := Finset.univ.toList.all f
lemma every_iff (f : I → Bool) : every f = true ↔ ∀ i, f i = true := by
  simp [every]

lemma everyC {f : X → I → Bool} (h : ∀ a, Computable fun x => f x a) :
    Computable fun x => every (f x) := by
  suffices ∀ l : List I, Computable fun x => l.all (f x) from this _
  intro l
  induction l with
  | nil => exact const true
  | cons a l ih => exact Primrec.and.to_comp.comp (h a) ih

def listYes {I : Type} (l : List I) (f : I → Bool) := l.filter f
lemma filterC {Y : Type} [Primcodable Y] [Inhabited Y] {l : X → List Y} {f : X → Y → Bool}
    (h : Computable l) (g : Computable₂ f) : Computable fun x => listYes (l x) (f x) := by
  have k : Computable (fun t : X × Y × List Y =>
      bif f t.1 t.2.1 then t.2.1 :: t.2.2 else t.2.2) :=
    Computable.cond (g.comp fst (fst.comp snd))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)
  apply (foldC h (const []) k.to₂).of_eq
  intro x
  unfold listYes
  induction l x with
  | nil => rfl
  | cons a l ih => simp only [List.filter_cons,List.foldr_cons];rw [ih];cases f x a <;> rfl

def implementation (P : Poly) (fn : (Addr → A) → A) :=
  (∀ {D : Type} [Primcodable D] (u : D → Addr → A), (∀ i, Computable fun x => u x i) →
    Computable fun x => fn (u x)) ∧
  ∀ {F : Type} [Field F] [NumberField F] (a : F) (u : Addr → A),
    val a (fn u) = Adic.run (val a ∘ u) P

lemma impl_exists (P : Poly) : ∃ fn, implementation P fn := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    refine ⟨fun _ => [z],fun _ _ => const _,?_⟩
    intro F _ _ a u; simp [run_C,val_single]
  | add P Q hp hq =>
    obtain ⟨f,hf,ef⟩ := hp
    obtain ⟨g,hg,eg⟩ := hq
    refine ⟨fun u => addA (f u) (g u),fun u h => addAC.comp (hf u h) (hg u h),?_⟩
    intro F _ _ a u;rw [val_addA,ef,eg,map_add]
  | mul_X P i hp =>
    obtain ⟨f,hf,ef⟩ := hp
    refine ⟨fun u => mulA (f u) (u i),fun u h => mulAC.comp (hf u h) (h i),?_⟩
    intro F _ _ a u;rw [val_mulA,ef,map_mul,run_X];rfl

def evalC (P : Poly) := (impl_exists P).choose
variable (T : Ops)
def step (l : A) (r : ℕ) (P : Poly) (x : Addr → A) (d : ℕ) :=
    !every (fun i => T.integral l (mulA (numA d) (x i))) ||
      T.integral l (mulA (mulA (powA (numA d) (deg P)) (evalC P x))
        (T.inv l (numA (modulus r))))
def check (l : A) (r : ℕ) (P : Poly) (x : Addr → A) :=
    (List.range (r+1)).all (step T l r P x)

lemma stepC {l : X → A} {r d : X → ℕ} {u : X → Addr → A}
    (hl : Computable l) (hr : Computable r) (P : Poly)
    (hu : ∀ i, Computable fun x => u x i) (hd : Computable d) :
    Computable fun x => step T (l x) (r x) P (u x) (d x) := by
  have hn := numAC.comp hd
  apply Primrec.or.to_comp.comp
  · apply Primrec.not.to_comp.comp
    apply everyC
    exact fun i => T.integralC.comp hl (mulAC.comp hn (hu i))
  exact T.integralC.comp hl (mulAC.comp (mulAC.comp (powAC.comp hn (const _))
    ((impl_exists P).choose_spec.1 u hu)) (T.invC.comp hl (numAC.comp (modulusC.comp hr))))

lemma checkC {l : X → A} {r : X → ℕ} {u : X → Addr → A} (hl : Computable l)
    (hr : Computable r) (P : Poly) (hu : ∀ i, Computable fun x => u x i) :
    Computable fun x => check T (l x) (r x) P (u x) := by
  have g : Computable₂ (fun x d => step T (l x) (r x) P (u x) d) :=
    (stepC T (hl.comp fst) (hr.comp fst) P (u:=fun t : X × ℕ => u t.1)
      (fun i => (hu i).comp fst) snd).to₂
  exact allC (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hr)) g

lemma check_spec {F : Type} [Field F] [NumberField F] (a : F) {l : A} (h : valid a l)
    (r : ℕ) (P : Poly) (u : Addr → A) :
    check T l r P u = true ↔ probe r P (val a ∘ u) := by
  have he : val a (evalC P u) = _ := (impl_exists P).choose_spec.2 a u
  simp only [check,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,step,Bool.or_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,every_iff,T.integral_iff a h,val_mulA,
    T.inv_spec a h,val_powA,numVal (T.models a h),he,Test,probe,Function.comp_apply,
    div_eq_mul_inv,imp_iff_not_or]
end Code
end Witness
end
end PRank
