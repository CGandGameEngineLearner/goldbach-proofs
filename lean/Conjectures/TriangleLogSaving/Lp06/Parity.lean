import Conjectures.TriangleLogSaving.Lp06.Fold

open Finset
namespace BandProof
namespace Parity

abbrev Bits := Finset (Fin 8)

def flipSet {α : Type} [DecidableEq α] (s t : Finset α) := (s \ t) ∪ (t \ s)

theorem flip_eq {α : Type} [DecidableEq α] {s t : Finset α} (h : flipSet s t = ∅) :
    s = t := by
  ext x
  have f : x ∉ flipSet s t := by rw [h]; simp
  simp only [flipSet,mem_union,mem_sdiff] at f
  tauto

theorem flip_mod {α : Type} [DecidableEq α] (s t : Finset α) :
    (flipSet s t).card % 2 = (s.card + t.card) % 2 := by
  have h : Disjoint (s \ t) (t \ s) := by
    exact disjoint_left.mpr fun _ hs ht => (mem_sdiff.mp hs).2 (mem_sdiff.mp ht).1
  rw [flipSet,card_union_of_disjoint h]
  have eq := card_sdiff_add_card_inter s t
  have er := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at er
  omega

theorem flip_filter {α : Type} [DecidableEq α] (s t : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (flipSet s t).filter p = flipSet (s.filter p) (t.filter p) := by
  ext x
  simp only [flipSet,mem_sdiff,mem_union,mem_filter]
  tauto

theorem flip_active (u v : Bits) (a : Atom) :
    active wiring (flipSet u v) a ↔
      (active wiring u a ∧ ¬ active wiring v a) ∨ (active wiring v a ∧ ¬ active wiring u a) := by
  simp only [active,Nat.odd_iff,flip_filter,flip_mod]
  omega

theorem flip_route {S T : Atom → Finset ℕ}
    (hs : ∀ a b, a ≠ b → Disjoint (S a ∪ T a) (S b ∪ T b)) (u v : Bits) :
    route S T (flipSet u v) = flipSet (route S T u) (route S T v) := by
  ext x
  by_cases e : ∃ a, x ∈ S a ∪ T a
  · obtain ⟨a,ha⟩ := e
    have f (w : Bits) : x ∈ route S T w ↔ active wiring w a := by
      constructor
      · intro h
        obtain ⟨b,hb,hx⟩ := mem_biUnion.mp h
        have ht : b = a := by
          by_contra ne
          exact disjoint_left.mp (hs b a ne) hx ha
        subst b
        exact (mem_filter.mp hb).2
      · exact fun h => mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,ha⟩
    rw [f,flip_active u v]
    simp only [flipSet,mem_union,mem_sdiff,f]
  · have f (w : Bits) : x ∉ route S T w := by
      intro h
      obtain ⟨b,_,hx⟩ := mem_biUnion.mp h
      exact e ⟨b,hx⟩
    simp [flipSet,f]

theorem flip_sub {α : Type} [DecidableEq α] (s t V : Finset α) :
    (flipSet s t ∩ V).card % 2 = ((s ∩ V).card + (t ∩ V).card) % 2 := by
  have h : flipSet s t ∩ V = flipSet (s ∩ V) (t ∩ V) := by
    ext x
    simp only [flipSet,mem_inter,mem_sdiff,mem_union]
    tauto
  rw [h,flip_mod]

theorem find (U : Fin 14 → Finset ℕ)
    {S T P Q : Atom → Finset ℕ}
    (hs : ∀ a b, a ≠ b → Disjoint (S a ∪ T a) (S b ∪ T b))
    (hp : ∀ a b, a ≠ b → Disjoint (P a ∪ Q a) (P b ∪ Q b)) :
    ∃ u v : Bits, (u ≠ ∅ ∨ v ≠ ∅) ∧ ∀ i,
    ((route S T u ∩ U i).card + (route P Q v ∩ U i).card) % 2 = 0 := by
  let f : Bits × Bits → Fin 14 → Fin 2 := fun z i =>
    ⟨((route S T z.1 ∩ U i).card + (route P Q z.2 ∩ U i).card) % 2,
      Nat.mod_lt _ (by decide)⟩
  have bound : Fintype.card (Fin 14 → Fin 2) < Fintype.card (Bits × Bits) := by
    norm_num [Bits,Fintype.card_fun,Fintype.card_finset]
  obtain ⟨⟨u,v⟩,⟨u',v'⟩,hne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f bound
  refine ⟨flipSet u u',flipSet v v',?_,?_⟩
  · by_contra! he
    exact hne (Prod.ext (flip_eq he.1) (flip_eq he.2))
  intro i
  have eq : ((route S T u ∩ U i).card + (route P Q v ∩ U i).card) % 2 =
      ((route S T u' ∩ U i).card + (route P Q v' ∩ U i).card) % 2 :=
    congrArg Fin.val (congrFun h i)
  rw [flip_route hs,flip_route hp]
  have x := flip_sub (route S T u) (route S T u') (U i)
  have y := flip_sub (route P Q v) (route P Q v') (U i)
  omega

end Parity
end BandProof
