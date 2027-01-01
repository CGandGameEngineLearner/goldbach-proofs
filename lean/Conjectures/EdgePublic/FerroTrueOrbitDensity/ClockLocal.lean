import Conjectures.EdgePublic.FerroTrueOrbitDensity.ClockMotion
import Conjectures.EdgePublic.FerroTrueOrbitDensity.Faces

noncomputable section
namespace FTOD.Clock
open Finset Equiv
open scoped Classical

variable {l : ℕ}
abbrev Edge (l : ℕ) := X l × Fin 3
abbrev G (l : ℕ) := Perm (X l)

def incident (x : X l) := univ.filter fun e => tau l e x ≠ x

theorem incident_mem {x : X l} {e : Edge l} (h : e ∈ incident x) :
    e.1 = x ∨ FSM.tip e = x := by
  by_contra! he
  exact (mem_filter.mp h).2 (swap_apply_of_ne_of_ne he.1.symm he.2.symm)

theorem incident_card (x : X l) : (incident x).card ≤ 6 := by
  let f : Edge l → Bool × Fin 3 := fun e => (decide (e.1 = x),e.2)
  have hi : Set.InjOn f (↑(incident x) : Set (Edge l)) := by
    intro e he u hu h
    have h₁ : decide (e.1 = x) = decide (u.1 = x) := congrArg Prod.fst h
    have h₂ : e.2 = u.2 := congrArg (fun p : Bool × Fin 3 => p.2) h
    by_cases h₃ : e.1 = x
    · have h₄ : u.1 = x := of_decide_eq_true (h₁.symm.trans (decide_eq_true h₃))
      exact Prod.ext (h₃.trans h₄.symm) h₂
    have h₄ : u.1 ≠ x := fun h' => h₃ (of_decide_eq_true (h₁.trans (decide_eq_true h')))
    exact edgeStep_injective l (Prod.ext (((incident_mem he).resolve_left h₃).trans
      ((incident_mem hu).resolve_left h₄).symm) h₂)
  simpa using card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) hi

def near (x : X l) := insert x ((incident x).image fun e => tau l e x)

theorem near_card (x : X l) : (near x).card ≤ 7 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (incident_card x)) _)

theorem near_mem (x : X l) (e : Edge l) : tau l e x ∈ near x := by
  by_cases h : tau l e x = x
  · rw [h]
    exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)

variable {ι : Type} [Fintype ι]

def nearby (y : ι → X l) : Finset (ι → X l) := Fintype.piFinset fun i => near (y i)

theorem nearby_card (y : ι → X l) : (nearby y).card ≤ 7^Fintype.card ι := by
  rw [nearby,Fintype.card_piFinset]
  refine (prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => near_card (y i))).trans_eq ?_
  simp

private def localEdges (y : ι → X l) : Finset (Edge l) :=
  univ.biUnion fun i => (near (y i)).biUnion incident

private theorem localEdges_card (y : ι → X l) :
    (localEdges y).card ≤ Fintype.card ι * 42 := by
  unfold localEdges
  rw [← card_univ]
  refine card_biUnion_le_card_mul _ _ _ fun i _ => ?_
  exact (card_biUnion_le_card_mul _ _ 6 (fun x _ => incident_card x)).trans
    (Nat.mul_le_mul_right 6 (near_card (y i)))

private theorem localEdges_step (y : ι → X l) (e : Edge l) (v : G l)
    (h : (tau l e * v) ∘ y ≠ y) : v ∘ y ≠ y ∨ e ∈ localEdges y := by
  by_cases he : v ∘ y = y
  · right
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change tau l e (v (y i)) ≠ y i at hi
    rw [show v (y i) = y i from congrFun he i] at hi
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨_,mem_insert_self (y i) _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩⟩
  exact Or.inl he

private theorem nearby_step (y : ι → X l) (e : Edge l) (v : G l)
    (h : (tau l e * v) ∘ y ∉ nearby y) :
    v ∘ y ∉ nearby y ∨ e ∈ localEdges y ∧ v ∘ y ≠ y := by
  by_cases he : v ∘ y ∈ nearby y
  · right
    have hh : ¬∀ i, tau l e (v (y i)) ∈ near (y i) := fun hh => h (Fintype.mem_piFinset.mpr hh)
    obtain ⟨i,hi⟩ := not_forall.mp hh
    have hv : v (y i) ∈ near (y i) := Fintype.mem_piFinset.mp he i
    constructor
    · exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨_,hv,
        mem_filter.mpr ⟨mem_univ _,fun hm => hi (hm.symm ▸ hv)⟩⟩⟩
    intro heq
    rw [show v (y i) = y i from congrFun heq i] at hi
    exact hi (near_mem _ _)
  exact Or.inl he

def jump (r : ℕ) (t : ℝ) := t * (2 * ((r*42 : ℕ):ℝ))

theorem observe_nn {t : ℝ} (ht : 0 ≤ t) {U : G l → ℝ} (hu : ∀ x, 0 ≤ U x) :
    0 ≤ observe (tau l) t U :=
  sum_nonneg fun x _ => mul_nonneg (FSM.ww_nonneg _ ht _) (hu x)

def onEvent (P : Prop) (x : ℝ) := if P then x else 0

theorem changed {t : ℝ} (ht : 0 ≤ t) {U : G l → ℝ} (hu : Stable (tau l) U) (y : ι → X l) :
    observe (tau l) t (fun x => onEvent (x ∘ y ≠ y) (U x)) ≤
      jump (Fintype.card ι) t * observe (tau l) t U := by
  refine (move_one (P:=fun x => x ∘ y ≠ y) ht hu (fun h => h rfl) (localEdges_step y)).trans ?_
  unfold jump
  have h := localEdges_card y
  have hp := observe_nn ht hu.pos
  gcongr

theorem far {t : ℝ} (ht : 0 ≤ t) {U : G l → ℝ} (hu : Stable (tau l) U) (y : ι → X l) :
    observe (tau l) t (fun x => onEvent (x ∘ y ∉ nearby y) (U x)) ≤
      (jump (Fintype.card ι) t)^2 * observe (tau l) t U := by
  have hz : (1 : G l) ∘ y ∈ nearby y := Fintype.mem_piFinset.mpr fun i => mem_insert_self _ _
  refine (move_two (P:=fun x => x ∘ y ≠ y) (Q:=fun x => x ∘ y ∉ nearby y)
    ht hu (fun h => h rfl) (localEdges_step y) (fun h => h hz) (nearby_step y)).trans ?_
  unfold jump
  have h := localEdges_card y
  have hp := observe_nn ht hu.pos
  gcongr

end FTOD.Clock
