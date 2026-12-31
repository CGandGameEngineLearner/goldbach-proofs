
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Adapted



namespace LanglandsGroups.HigherRankBT.Building
noncomputable section
open Matrix
open scoped Matrix Pointwise

variable {n : ℕ} {R F : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

/-- Simplices are nonempty faces of the complete periodic chains. -/
def Simplex (hp : Irreducible π) (S : Set (Vertex n R F)) : Prop :=
  S.Nonempty ∧ ∃ g : G n F, S ⊆ chamber hp g

/-- Representatives inside one period. Any two are comparable and each lies
strictly above the uniformizer multiple of the top lattice. -/
def Periodic (hp : Irreducible π) (S : Set (Vertex n R F)) : Prop :=
  S.Nonempty ∧ S.Finite ∧ ∃ (t : G n F) (A : S → G n F), point R t ∈ S ∧
    (∀ i, point R (A i) = i.val) ∧
    (∀ i j, lattice R (A i) ≤ lattice R (A j) ∨ lattice R (A j) ≤ lattice R (A i)) ∧
    ∀ i, uniform F hp • lattice R t < lattice R (A i) ∧ lattice R (A i) ≤ lattice R t

theorem chamber_finite (g : G n F) : (chamber hp g).Finite := Set.finite_range _

theorem chamber_simplex [NeZero n] (g : G n F) : Simplex hp (chamber hp g) :=
  ⟨⟨_,chamber_base hp g⟩,g,Set.Subset.rfl⟩

variable {S T : Set (Vertex n R F)}

theorem simplex_face (h : Simplex hp S) (hT : T.Nonempty) (hTS : T ⊆ S) :
    Simplex hp T := by
  obtain ⟨_,g,hg⟩ := h
  exact ⟨hT,g,hTS.trans hg⟩

theorem simplex_smul (h : Simplex hp S) (a : G n F) :
    Simplex hp ((fun v => a • v) '' S) := by
  obtain ⟨hS,g,hg⟩ := h
  exact ⟨hS.image _,a * g,by rw [chamber_smul]; exact Set.image_mono hg⟩

/-- A face inherits nested representatives even when it omits index zero.
The first retained lattice becomes the new top. -/
theorem simplex_periodic (h : Simplex hp S) : Periodic hp S := by
  classical
  obtain ⟨hS,g,hg⟩ := h
  have hf := (chamber_finite hp g).subset hg
  let := hf.fintype
  let : Nonempty S := hS.to_subtype
  choose k hk using fun i : S => show ∃ k : Fin n, coordinates F hp g (cut k.val) = i.val
    from hg i.prop
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ k Finset.univ_nonempty
  let A : S → G n F := fun i => g * diagFrame F hp (cut (k i).val)
  have hA (i) : point R (A i) = i.val := hk i
  have hle (i j) (hij : k i ≤ k j) : lattice R (A j) ≤ lattice R (A i) :=
    (diag_le hp _ _ _).mpr (cut_le hij)
  refine ⟨hS,hf,A m,A,by rw [hA]; exact m.prop,hA,?_,?_⟩
  · intro i j
    exact (le_total (k j) (k i)).imp (hle _ _) (hle _ _)
  · intro i
    refine ⟨?_,hle m i (hm i (Finset.mem_univ i))⟩
    have hπ : uniform F hp • lattice R (A m) ≤ uniform F hp • lattice R g := by
      have e : lattice R (A m) ≤ lattice R g := by
        rw [← chain_start hp g,chain]
        exact (diag_le hp _ _ g).mpr (cut_le (Nat.zero_le _))
      exact Set.image_mono e
    apply lt_of_le_of_lt hπ
    rw [← chain_start hp g,← chain_period]
    exact chain_strict hp g (k i).isLt le_rfl

/-- Bruhat reduction for a single incoming lattice suffices to diagonalize an
entire nested family. After inserting one lattice, simultaneously sort all rows
to recover a complete chamber containing the larger family. -/
theorem adapt_family {α : Type*} (t : G n F) (A : α → G n F)
    (hc : ∀ i j, lattice R (A i) ≤ lattice R (A j) ∨ lattice R (A j) ≤ lattice R (A i))
    (hr : ∀ i, uniform F hp • lattice R t < lattice R (A i) ∧ lattice R (A i) ≤ lattice R t)
    (reduce : ∀ g : G n F, ∀ a : α, ∃ u ∈ iw π F n hp, ∃ x : Fin n → ℤ,
      lattice R (g * u * diagFrame F hp x) = lattice R (A a))
    (s : Finset α) : ∃ g : G n F, lattice R g = lattice R t ∧
      ∀ a ∈ s, ∃ k : Fin n, chain hp g k.val = lattice R (A a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨t,rfl,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨g,hg,hk⟩ := ih
    obtain ⟨u,hu,x,hx⟩ := reduce g a
    have hgu : lattice R (g * u) = lattice R t := by
      have h := (lattice_left_eq (R := R) g 1 u).mpr (iw_lattice hp hu)
      rw [mul_one] at h
      exact h.trans hg
    let B : ↥(insert a s) → G n F := fun i => A i.val
    have hx' (i : ↥(insert a s)) :
        ∃ y : Fin n → ℤ, lattice R (g * u * diagFrame F hp y) = lattice R (B i) := by
      obtain ⟨i,hi⟩ := i
      change ∃ y, _ = lattice R (A i)
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact ⟨x,hx⟩
      · obtain ⟨k,hk'⟩ := hk i hi
        have e := iw_chain hp hu k
        rw [chain,chain,one_mul] at e
        refine ⟨cut k.val,?_⟩
        rw [← hk',chain,mul_assoc,lattice_left_eq]
        exact e
    obtain ⟨b,hb,hk'⟩ := adapt_diagonal hp (g * u) B hx'
      (fun i j => hc i.val j.val) (fun i => by rw [hgu]; exact hr i.val)
    exact ⟨b,hb.trans hgu,fun i hi => hk' ⟨i,hi⟩⟩

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem simplex_card (h : Simplex hp S) : S.ncard ≤ n := by
  obtain ⟨_,g,hg⟩ := h
  exact (Set.ncard_le_ncard hg (chamber_finite hp g)).trans_eq (chamber_card hp g)

theorem maximal_iff_chamber [NeZero n] :
    Maximal (Simplex hp) S ↔ ∃ g : G n F, S = chamber hp g := by
  constructor
  · rintro ⟨⟨_,g,hg⟩,hm⟩
    exact ⟨g,Set.Subset.antisymm hg (hm (chamber_simplex hp g) hg)⟩
  · rintro ⟨g,rfl⟩
    refine ⟨chamber_simplex hp g,?_⟩
    intro T h hT
    have hcard := (simplex_card hp h).trans_eq (chamber_card hp g).symm
    exact (Set.eq_of_subset_of_ncard_le hT hcard (simplex_periodic hp h).2.1).ge

end
end LanglandsGroups.HigherRankBT.Building

