import Conjectures.TriangleLogSaving.Eg05.Forms
import Conjectures.TriangleLogSaving.Eg05.Scale

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05

abbrev Box := Oct (Finset ℕ)
abbrev Piece := (Core × ℕ) × (Core × ℕ)
abbrev Record := Core × Piece
abbrev Ticket := (Twin × Twin) × Vec × Vec

def plant (x : Record) : Seed :=
  ⟨x.1.1,x.1.2,x.2.2.2,x.2.1.1.1,x.2.2.1.1,x.2.1.2,x.2.1.1.2,x.2.2.1.2⟩

def stem (x : Seed) : Core := (x.a,x.b)
def twig (x : Seed) : Piece := (((x.d,x.g),x.f),((x.e,x.h),x.c))
def code (x : Seed) : Record := (stem x,twig x)

@[simp] lemma code_plant (r) : code (plant r) = r := rfl
@[simp] lemma plant_code (x) : plant (code x) = x := rfl

lemma plant_inj : Function.Injective plant := Function.LeftInverse.injective code_plant

def mass (n : ℕ) : ℝ := Real.log n
def mass2 (p : Core) : ℝ := mass p.1 * mass p.2
def mass3 (p : Core × ℕ) : ℝ := mass2 p.1 * mass p.2
def load (p : Piece) : ℝ := mass3 p.1 * mass3 p.2
def weight (x : Seed) := mass2 (stem x) * load (twig x)
def shared (p : Seed × Seed) := weight p.1 * load (twig p.2)

lemma mass_nonneg (n : ℕ) : 0 ≤ mass n := by
  rcases n.eq_zero_or_pos with h|h
  · simp [mass,h]
  · exact Real.log_nonneg (by exact_mod_cast h)

lemma mass2_nonneg (p : Core) : 0 ≤ mass2 p :=
  mul_nonneg (mass_nonneg _) (mass_nonneg _)
lemma mass3_nonneg (p : Core × ℕ) : 0 ≤ mass3 p :=
  mul_nonneg (mass2_nonneg _) (mass_nonneg _)
lemma load_nonneg (p : Piece) : 0 ≤ load p :=
  mul_nonneg (mass3_nonneg _) (mass3_nonneg _)
lemma weight_nonneg (x : Seed) : 0 ≤ weight x :=
  mul_nonneg (mass2_nonneg _) (load_nonneg _)
lemma shared_nonneg (p : Seed × Seed) : 0 ≤ shared p :=
  mul_nonneg (weight_nonneg _) (load_nonneg _)

namespace Oct

def left (U : Box) : Band := ⟨U.d,U.g,U.f⟩
def right (U : Box) : Band := ⟨U.e,U.h,U.c⟩
def nodes (U : Box) := U.a ×ˢ U.b
def pieces (U : Box) := U.left.terms ×ˢ U.right.terms
def records (U : Box) := U.nodes ×ˢ U.pieces
def points (U : Box) := U.records.image plant
def lhs (U V : Box) : Side := ⟨U.b ∩ V.b,U.left,V.left⟩
def rhs (U V : Box) : Side := ⟨U.a ∩ V.a,U.right,V.right⟩
def tickets (U V : Box) :=
  ((U.lhs V).twins ×ˢ (U.rhs V).twins) ×ˢ (U.lhs V).vecs ×ˢ (U.rhs V).vecs
def Inside (U V : Box) := U.points ⊆ V.points

lemma mem_points {U : Box} {x : Seed} :
    x ∈ U.points ↔ x.a ∈ U.a ∧ x.b ∈ U.b ∧ x.c ∈ U.c ∧ x.d ∈ U.d ∧
      x.e ∈ U.e ∧ x.f ∈ U.f ∧ x.g ∈ U.g ∧ x.h ∈ U.h := by
  rw [points,mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    simp only [records,nodes,pieces,Band.terms,Band.base,left,right,mem_product] at hp
    exact ⟨hp.1.1,hp.1.2,hp.2.2.2,hp.2.1.1.1,hp.2.2.1.1,hp.2.1.2,hp.2.1.1.2,hp.2.2.1.2⟩
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    refine ⟨code x,?_,rfl⟩
    simp only [records,nodes,pieces,Band.terms,Band.base,left,right,mem_product]
    exact ⟨⟨a,b⟩,⟨⟨d,g⟩,f⟩,⟨⟨e,h⟩,c⟩⟩

lemma plant_mem {U : Box} {r : Record} : plant r ∈ U.points ↔ r ∈ U.records :=
  by simp [points,plant_inj.eq_iff]

lemma points_mem {U : Box} {x : Seed} : x ∈ U.points ↔ stem x ∈ U.nodes ∧ twig x ∈ U.pieces :=
  (plant_mem (U:=U) (r:=code x)).trans mem_product

lemma points_card (U : Box) : U.points.card = U.nodes.card * U.pieces.card := by
  rw [points,card_image_of_injective _ plant_inj,records,card_product]

lemma sum_points {R : Type*} [AddCommMonoid R] (U : Box) (f : Seed → R) :
    ∑ x ∈ U.points, f x = ∑ a ∈ U.nodes, ∑ y ∈ U.pieces, f (plant (a,y)) := by
  rw [points,sum_image (fun _ _ _ _ h => plant_inj h),records,sum_product]

lemma row_mem {U : Box} {x : Seed} : x.row ∈ U.row.points ↔ x ∈ U.points := by
  refine mem_points.trans (Iff.trans ?_ mem_points.symm); simp only [row]; tauto
lemma col_mem {U : Box} {x : Seed} : x.col ∈ U.col.points ↔ x ∈ U.points := by
  refine mem_points.trans (Iff.trans ?_ mem_points.symm); simp only [col]; tauto
lemma tr_mem {U : Box} {x : Seed} : x.tr ∈ U.tr.points ↔ x ∈ U.points := by
  refine mem_points.trans (Iff.trans ?_ mem_points.symm); simp only [tr]; tauto

end Oct

def clash (S T : Finset Seed) := (S ×ˢ T).filter fun p => stem p.1 = stem p.2

lemma mem_clash {S T : Finset Seed} {p : Seed × Seed} :
    p ∈ clash S T ↔ (p.1 ∈ S ∧ p.2 ∈ T) ∧ stem p.1 = stem p.2 := by simp [clash]

def duet (p : Ticket) : Seed × Seed :=
  (plant ((p.2.2.1,p.2.1.1),((p.1.1.1,p.2.1.2.1),(p.1.2.1,p.2.2.2.1))),
   plant ((p.2.2.1,p.2.1.1),((p.1.1.2,p.2.1.2.2),(p.1.2.2,p.2.2.2.2))))

def ticket (p : Seed × Seed) : Ticket :=
  ((((p.1.d,p.1.g),(p.2.d,p.2.g)),((p.1.e,p.1.h),(p.2.e,p.2.h))),
    (p.1.b,p.1.f,p.2.f),(p.1.a,p.1.c,p.2.c))

@[simp] lemma ticket_duet (p : Ticket) : ticket (duet p) = p := rfl
lemma duet_ticket {p : Seed × Seed} (h : stem p.1 = stem p.2) : duet (ticket p) = p := by
  exact Prod.ext rfl (congrArg (fun z => plant (z,twig p.2)) h)

lemma duet_inj : Function.Injective duet := Function.LeftInverse.injective ticket_duet

lemma duet_mem {U V : Box} {p : Ticket} :
    duet p ∈ clash U.points V.points ↔ p ∈ U.tickets V := by
  rw [mem_clash,Oct.mem_points,Oct.mem_points]
  simp only [duet,plant,stem,Oct.tickets,Side.twins,
    Side.vecs,Oct.lhs,Oct.rhs,Oct.left,Oct.right,Band.base,mem_product,mem_inter,
    and_true]
  tauto

lemma Oct.clash_eq (U V : Box) : clash U.points V.points = (U.tickets V).image duet := by
  ext p
  rw [mem_image]
  constructor
  · intro hp
    have he := duet_ticket (mem_clash.mp hp).2
    exact ⟨_,duet_mem.mp (he.symm ▸ hp),he⟩
  · rintro ⟨x,hx,rfl⟩
    exact duet_mem.mpr hx

lemma Oct.sum_clash {R : Type*} [AddCommMonoid R] (U V : Box) (f : Seed × Seed → R) :
    ∑ p ∈ clash U.points V.points, f p =
    ∑ x ∈ (U.lhs V).twins, ∑ y ∈ (U.rhs V).twins,
      ∑ u ∈ (U.lhs V).vecs, ∑ v ∈ (U.rhs V).vecs, f (duet ((x,y),u,v)) := by
  rw [U.clash_eq V,sum_image (fun _ _ _ _ h => duet_inj h)]
  simp only [tickets,sum_product]

end EG05
end
