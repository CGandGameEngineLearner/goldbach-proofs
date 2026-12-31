
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Stabilizer
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Core
import Mathlib.Data.Set.Card



namespace LanglandsGroups.HigherRankBT.Building
noncomputable section
open Matrix
open scoped Matrix Pointwise

variable {n : ℕ} {R F : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

/-- Exactly the full standard chain fixes the Iwahori filtration. -/
theorem iw_eq_faceFix : iw π F n hp = faceFix hp F Set.univ (n := n) := by
  ext a
  rw [faceFix_criterion]
  constructor
  · intro h k _ b hb i j
    have h' : Good π b := by
      rcases hb with rfl|hb
      · exact h.1
      · rw [Set.mem_singleton_iff] at hb
        rw [hb]
        exact h.2
    apply (h' i j).mono hp
    unfold cut d
    split_ifs <;> omega
  · intro h
    have aux (b) (hb : b ∈ ({a,a⁻¹} : Set (G n F))) : Good π b := by
      intro i j
      let k : Fin n := ⟨n-1-j.val,by omega⟩
      have e : d i j = cut k.val i - cut k.val j := by
        simp only [d,cut,k]
        split_ifs <;> omega
      rw [e]
      exact h k (Set.mem_univ _) b hb i j
    exact ⟨aux _ (by simp),aux _ (by simp)⟩

theorem iw_chain {a : G n F} (ha : a ∈ iw π F n hp) (k : Fin n) :
    chain hp a k.val = chain hp (1 : G n F) k.val :=
  (iw_eq_faceFix (F := F) (n := n) hp ▸ ha : a ∈ faceFix hp F Set.univ) k (Set.mem_univ _)

theorem iw_lattice {a : G n F} (ha : a ∈ iw π F n hp) :
    lattice R a = lattice R (1 : G n F) := by
  by_cases h : n = 0
  · subst n
    have he : a = 1 := by
      apply GeneralLinearGroup.ext
      exact fun i => Fin.elim0 i
    rw [he]
  · let k : Fin n := ⟨0,Nat.pos_of_ne_zero h⟩
    have e : chain hp a 0 = chain hp (1 : G n F) 0 := iw_chain hp ha k
    rwa [chain_start,chain_start] at e

theorem iw_chamber {a : G n F} (ha : a ∈ iw π F n hp) (g : G n F) :
    chamber hp (g * a) = chamber hp g := by
  unfold chamber
  congr 1
  funext k
  have h := iw_chain hp ha k
  rw [chain,chain,one_mul] at h
  rw [coordinates,coordinates, mul_assoc, point_eq_iff_homothetic]
  exact ⟨1, by rw [one_smul,lattice_left_eq]; exact h.symm⟩

theorem diag_le (x y : Fin n → ℤ) (g : G n F) :
    lattice R (g * diagFrame F hp y) ≤ lattice R (g * diagFrame F hp x) ↔ x ≤ y := by
  rw [lattice_left,← one_mul (diagFrame F hp y),diag_inclusion]
  constructor
  · intro h i
    have hl : Level π (x i - y i) (1 : F) := by simpa [Level] using h i i
    have := (level_unit (F := F) hp (x i - y i) 0 1).mp (by simpa using hl)
    exact sub_nonpos.mp this
  · intro h i j
    change Level π (x i - y j) ((1 : G n F).val i j)
    by_cases hij : i = j
    · subst j
      rw [Units.val_one, Matrix.one_apply_eq]
      exact (Level.one π).mono hp (sub_nonpos.mpr (h i))
    · rw [Units.val_one, Matrix.one_apply_ne hij]
      exact Level.zero _ _

theorem diag_eq (x y : Fin n → ℤ) (g : G n F) :
    lattice R (g * diagFrame F hp y) = lattice R (g * diagFrame F hp x) ↔ x = y := by
  rw [le_antisymm_iff,diag_le,diag_le,← le_antisymm_iff]

theorem cut_le {k l : ℕ} (h : k ≤ l) : (cut k : Fin n → ℤ) ≤ cut l := by
  intro i
  change cut k i ≤ cut l i
  unfold cut
  split_ifs <;> omega

theorem cut_strict {k l : ℕ} (h : k < l) (hl : l ≤ n) :
    (cut k : Fin n → ℤ) < cut l := by
  refine lt_of_le_not_ge (cut_le h.le) ?_
  intro e
  have he := e ⟨n-l,by omega⟩
  simp only [cut] at he
  split_ifs at he <;> omega

theorem chain_strict (g : G n F) {k l : ℕ} (h : k < l) (hl : l ≤ n) :
    chain hp g l < chain hp g k := by
  rw [lt_iff_le_not_ge,chain,chain,diag_le,diag_le,← lt_iff_le_not_ge]
  exact cut_strict h hl

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- The diagonal apartment has precisely the simultaneous integer shift as its kernel. -/
theorem coordinates_eq (g : G n F) (x y : Fin n → ℤ) :
    coordinates F hp g x = coordinates F hp g y ↔ ∃ k : ℤ, ∀ i, y i = k + x i := by
  rw [coordinates,coordinates,point_eq_period hp]
  exact exists_congr fun k => by
    rw [← lattice_shift,diag_eq,eq_comm,funext_iff]

theorem chamber_injective (g : G n F) :
    Function.Injective (fun k : Fin n => coordinates F hp g (cut k.val)) := by
  intro k l h
  obtain ⟨z,hz⟩ := (coordinates_eq hp g _ _).mp h
  have e := hz ⟨0,Nat.zero_lt_of_lt k.isLt⟩
  simp [cut,k.isLt,l.isLt] at e
  have hh : (cut k.val : Fin n → ℤ) = cut l.val := by
    funext i
    simpa [← e] using (hz i).symm
  rcases lt_trichotomy k.val l.val with h|h|h
  · exact ((cut_strict h l.isLt.le).ne hh).elim
  · exact Fin.ext h
  · exact ((cut_strict h k.isLt.le).ne hh.symm).elim

theorem chamber_card (g : G n F) : (chamber hp g).ncard = n := by
  rw [chamber,Set.ncard_range_of_injective (chamber_injective hp g)]
  simp

end
end LanglandsGroups.HigherRankBT.Building

