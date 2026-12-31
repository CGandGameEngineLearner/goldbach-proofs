
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.BruhatTits.Branches
import Mathlib.LinearAlgebra.Projectivization.Basic



namespace LFInfra.BruhatTits
namespace Tree
noncomputable section
open Matrix
open scoped Matrix
open IsLocalRing
variable {k : Type*} [Field k]

def line : Option k → Projectivization k (Fin 2 → k)
  | none => Projectivization.mk k ![1,0] (by
      intro h; exact one_ne_zero (congrFun h 0))
  | some t => Projectivization.mk k ![t,1] (by
      intro h; exact one_ne_zero (congrFun h 1))

theorem line_inj : Function.Injective (line (k := k)) := by
  have ne (t : k) : line (some t) ≠ line none := by
    rw [Ne,line,line,Projectivization.mk_eq_mk_iff']
    rintro ⟨c,h⟩
    have hc : c * 0 = 1 := congrFun h 1
    exact zero_ne_one ((mul_zero _).symm.trans hc)
  rintro (_|x) (_|y) h
  · rfl
  · exact (ne y h.symm).elim
  · exact (ne x h).elim
  · rw [line,line,Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨c,h⟩ := h
    have e : c * 1 = 1 := congrFun h 1
    have f : c * y = x := congrFun h 0
    rw [mul_one] at e
    rw [e,one_mul] at f
    exact congrArg some f.symm

theorem line_surj : Function.Surjective (line (k := k)) := by
  intro p
  induction p using Projectivization.ind with
  | h v hv =>
    by_cases h : v 1 = 0
    · refine ⟨none,?_⟩
      rw [eq_comm,line,Projectivization.mk_eq_mk_iff']
      exact ⟨v 0,by funext i; fin_cases i <;> simp [h]⟩
    · refine ⟨some (v 0 / v 1),?_⟩
      rw [eq_comm,line,Projectivization.mk_eq_mk_iff']
      exact ⟨v 1,by funext i; fin_cases i <;> simp [mul_div_cancel₀ _ h]⟩

def projectiveChart (k : Type*) [Field k] : Option k ≃ Projectivization k (Fin 2 → k) :=
  Equiv.ofBijective line ⟨line_inj,line_surj⟩

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

def projectiveNeighbors (g : G F) :
    Projectivization (ResidueField R) (Fin 2 → ResidueField R) ≃
      {y // Adj hp (point R g) y} :=
  (projectiveChart _).symm.trans (neighbors hp g)

theorem all_neighbors (x : Vertex R F) :
    Nonempty (Projectivization (ResidueField R) (Fin 2 → ResidueField R) ≃
      {y // Adj hp x y}) := by
  obtain ⟨g,rfl⟩ := point_surj x
  exact ⟨projectiveNeighbors hp g⟩

abbrev Sphere (x : Vertex R F) (r : ℕ) := {y // dist hp x y = r}
abbrev TwoSteps (x : Vertex R F) :=
  Σ z : Sphere hp x 1, {y : Sphere hp z.val 1 // y.val ≠ x}

def endpoint (x : Vertex R F) (p : TwoSteps hp x) : Sphere hp x 2 :=
  ⟨p.2.val.val,by
    rw [dist_symm]
    exact next_away hp (m := 0) (adj_symm hp p.1.property) (adj_symm hp p.1.property)
      ((dist_zero hp _ _).mpr rfl) p.2.val.property p.2.property⟩

theorem endpoint_bijective (x : Vertex R F) : Function.Bijective (endpoint hp x) := by
  constructor
  · rintro ⟨z,⟨⟨y,hy⟩,hn⟩⟩ ⟨w,⟨⟨b,hb⟩,hk⟩⟩ he
    have ey : y = b := congrArg Subtype.val he
    subst b
    have d : dist hp x y = 2 := (endpoint hp x ⟨z,⟨⟨y,hy⟩,hn⟩⟩).property
    have ez : z = w := Subtype.ext (closer_unique hp (m := 1) d z.property hy w.property hb)
    subst w
    rfl
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz,he,_⟩ := branch hp (m := 1) hy
    have hne : y ≠ x := fun h => by have := (dist_zero hp x y).mpr h.symm; omega
    exact ⟨⟨⟨z,hz⟩,⟨⟨y,he⟩,hne⟩⟩,rfl⟩

theorem sphere_two [Finite (ResidueField R)] (x : Vertex R F) :
    Nat.card (Sphere hp x 2) = Nat.card (ResidueField R) * (Nat.card (ResidueField R) + 1) := by
  classical
  have fin (v : Vertex R F) : Finite (Sphere hp v 1) := by
    obtain ⟨g,rfl⟩ := point_surj v
    exact Finite.of_equiv _ (neighbors hp g)
  let _ := Fintype.ofFinite (Sphere hp x 1)
  have h (z : Sphere hp x 1) :
      Nat.card {y : Sphere hp z.val 1 // y.val ≠ x} = Nat.card (ResidueField R) := by
    let _ := Fintype.ofFinite (Sphere hp z.val 1)
    let a : Sphere hp z.val 1 := ⟨x,adj_symm hp z.property⟩
    have e : (fun y : Sphere hp z.val 1 => y.val ≠ x) = fun y => ¬ y = a :=
      funext fun _ => propext (not_congr ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩)
    rw [e,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
      Fintype.card_unique (α := {y : Sphere hp z.val 1 // y = a}),← Nat.card_eq_fintype_card]
    exact (congrArg (· - 1) (regular hp z.val)).trans (Nat.add_sub_cancel _ _)
  rw [← Nat.card_congr (Equiv.ofBijective _ (endpoint_bijective hp x))]
  unfold TwoSteps
  rw [Nat.card_sigma]
  simp only [h,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]
  exact (congrArg (· * Nat.card (ResidueField R)) (regular hp x)).trans (mul_comm _ _)

end
end Tree
end LFInfra.BruhatTits
