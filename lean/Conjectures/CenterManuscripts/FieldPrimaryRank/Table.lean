import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.FrameCode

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

variable {D Y Z : Type}
def total (l : List D) (R : D → Y → Prop) :=
    (∀ x ∈ l, ∃ y, R x y) ∧ ∀ y, ∃ x ∈ l, R x y

lemma total.any {l : List D} {R : D → Y → Prop} (h : total l R) {b : D → Bool} {P : Y → Prop}
    (e : ∀ x y, R x y → (b x = true ↔ P y)) : l.any b = true ↔ ∃ y, P y := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x,hx,k⟩
    obtain ⟨y,hy⟩ := h.1 _ hx
    exact ⟨y,(e x y hy).mp k⟩
  rintro ⟨y,k⟩
  obtain ⟨x,hx,hy⟩ := h.2 y
  exact ⟨x,hx,(e x y hy).mpr k⟩

lemma total.all {l : List D} {R : D → Y → Prop} (h : total l R) {b : D → Bool} {P : Y → Prop}
    (e : ∀ x y, R x y → (b x = true ↔ P y)) : l.all b = true ↔ ∀ y, P y := by
  rw [List.all_eq_true]
  constructor
  · intro k y
    obtain ⟨x,hx,hy⟩ := h.2 y
    exact (e x y hy).mp (k x hx)
  intro k x hx
  obtain ⟨y,hy⟩ := h.1 _ hx
  exact (e x y hy).mpr (k y)

def arrays (l : List D) (n : ℕ) :=
   listYes (RankPlane.tuples l n) (fun a => decide (a.length = n))
lemma arraysC [Primcodable D] : Computable₂ (@arrays D) := by
  have f := (RankPlane.tuplesP (Y:=D)).to_comp
  have g : Computable₂ (fun u : List D × ℕ => fun a : List D => decide (a.length = u.2)) :=
    (Primrec.eq.decide.to_comp.comp (list_length.comp snd) (snd.comp fst)).to₂
  exact (filterC (f.comp fst snd) g).to₂

lemma arrays_spec {l t : List D} {n : ℕ} :
    t ∈ arrays l n ↔ t.length = n ∧ ∀ y ∈ t, y ∈ l := by
  simp only [arrays,listYes,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨e,?_⟩
    clear e
    induction n generalizing t with
    | zero =>
      have ht : t=[] := List.mem_singleton.mp h
      simp [ht]
    | succ n ih =>
      rcases List.mem_cons.mp h with rfl|h
      · simp
      obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      simpa using And.intro ha (ih hu)
  exact fun ⟨e,h⟩ => ⟨RankPlane.in_tuples l t n e.le h,e⟩

def atI [Inhabited D] (l : List D) (i : ℕ) := l.getD i default
lemma atIC [Inhabited D] [Primcodable D] : Computable₂ (@atI D _) :=
    (Primrec.list_getD _).to_comp

lemma inside [Inhabited D] {l t : List D} {n : ℕ} (h : t ∈ arrays l n) (i : Fin n) :
    atI t i ∈ l := by
  obtain ⟨e,g⟩ := arrays_spec.mp h
  unfold atI;rw [List.getD_eq_getElem _ _ (by rw [e];exact i.isLt)]
  exact g _ (List.getElem_mem _)

lemma array_of [Inhabited D] {n : ℕ} (f : Fin n → D) (i : Fin n) :
    atI (List.ofFn f) i = f i := by
  unfold atI;rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

lemma make_array {n : ℕ} {l : List D} {f : Fin n → D} (h : ∀ i, f i ∈ l) :
    List.ofFn f ∈ arrays l n := by
  rw [arrays_spec]
  refine ⟨List.length_ofFn,?_⟩
  intro y hy;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy;exact h i

lemma total.arrays [Inhabited D] {l : List D} {R : D → Y → Prop} (h : total l R) (n : ℕ) :
    total (Code.arrays l n) (fun t (f : Fin n → Y) => ∀ i : Fin n, R (atI t i) (f i)) := by
  constructor
  · intro t ht
    choose f hf using fun i => h.1 _ (inside ht i)
    exact ⟨f,hf⟩
  intro f
  choose g hg he using fun i => h.2 (f i)
  exact ⟨_,make_array hg,fun i => by rw [array_of];exact he i⟩

def matrix (l : List A) : Rows A := fun i j => atI l (finProdFinEquiv (i,j))
lemma matrixC {l : X → List A} (h : Computable l) (i j : Idx) :
    Computable fun x => matrix (l x) i j := atIC.comp h (const _)

def matrices (s : List A) (b : Rows A → Bool) :=
  (arrays s 9).any fun t => b (matrix t)

lemma matricesC {s : X → List A} {b : X → Rows A → Bool} (hs : Computable s)
    (hb : Computable fun v : X × List A => b v.1 (matrix v.2)) :
    Computable fun x => matrices (s x) (b x) :=
  anyC (arraysC.comp hs (const 9)) hb.to₂

lemma matrices_spec {F : Type} [Field F] [NumberField F] (a : F) (s : List A)
    (b : Rows A → Bool) (P : Rows F → Prop)
    (h : ∀ U, b U = true ↔ P (move (val a) U)) :
    matrices s b = true ↔ ∃ U, InBox (box a s) U ∧ P U := by
  rw [matrices,List.any_eq_true]
  constructor
  · rintro ⟨t,ht,e⟩
    exact ⟨_,fun i j => ⟨_,inside ht (finProdFinEquiv (i,j)),rfl⟩,(h _).mp e⟩
  rintro ⟨U,hu,hp⟩
  unfold InBox box at hu
  choose f hf he using hu
  let g : Fin 9 → A := fun i => Function.uncurry f (finProdFinEquiv.symm i)
  have eq : move (val a) (matrix (List.ofFn g)) = U := by
    funext i j
    rw [move,matrix,array_of]
    simp [g,he]
  exact ⟨_,make_array (f:=g) (fun i => hf _ _),(h _).mpr (eq.symm ▸ hp)⟩
end Code
end Witness
end
end PRank
