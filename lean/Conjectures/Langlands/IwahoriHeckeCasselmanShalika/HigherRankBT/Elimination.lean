
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Pivot
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Position


namespace LanglandsGroups.HigherRankBT
noncomputable section
open Matrix
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {π : R} {n : ℕ}
open Weyl


def unitDiag (F : Type*) [Field F] [Algebra R F] (u : Fin n → Rˣ) : GL (Fin n) F :=
  ⟨diagonal fun i => algebraMap R F (u i).val, diagonal fun i => algebraMap R F (↑(u i)⁻¹),
   by rw [diagonal_mul_diagonal]; simp only [← map_mul, Units.mul_inv, map_one, diagonal_one],
   by rw [diagonal_mul_diagonal]; simp only [← map_mul, Units.inv_mul, map_one, diagonal_one]⟩

theorem unitDiag_good (u : Fin n → Rˣ) : Good π (unitDiag F u) := by
  intro i j
  change Level π _ (diagonal (fun k => (algebraMap R F) (u k).val) i j)
  by_cases e : i = j
  · subst j; exact ⟨(u i).val,by rw [diagonal_apply_eq]; simp [d]⟩
  · rw [diagonal_apply_ne _ e]; exact Level.zero _ _

variable [IsFractionRing R F]

theorem unitDiag_mem (hp : Irreducible π) (u : Fin n → Rˣ) :
    unitDiag F u ∈ iw π F n hp :=
  ⟨unitDiag_good u,unitDiag_good (fun i => (u i)⁻¹)⟩

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem isolated_normalize (hp : Irreducible π) (g : GL (Fin n) F) (h : ∀ i, Isolated g i) :
    ∃ (w : Extended n) (u : Fin n → Rˣ), g = unitDiag F u * mono F hp w := by
  choose f hf hrow hcol using h
  have inj : Function.Injective f := by
    intro i j hij
    by_contra hn
    exact hf i (by rw [hij]; exact hcol j i hn)
  let σ := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  choose z u hu using fun i => factor_entry hp (hf i)
  refine ⟨elem (fun i => -z i) σ.symm,u,?_⟩
  apply Units.ext
  ext i j
  change g.val i j = (diagonal (fun k => (algebraMap R F) (u k).val) * monMat F π (elem (fun i => -z i) σ.symm)) i j
  rw [diagonal_mul]
  change g.val i j = (algebraMap R F) (u i).val * (if f i = j then (algebraMap R F) π ^ (- - z i) else 0)
  by_cases e : f i = j
  · rw [ite_eq_left e, ← e, hu, neg_neg, mul_comm]
  · rw [ite_eq_right e,mul_zero,hrow i j (Ne.symm e)]

/-- Iwahori–Bruhat elimination, independent of residue-field cardinality. -/
theorem bruhat_exists (hp : Irreducible π) (g : GL (Fin n) F) :
    ∃ (w : Extended n) (a b : GL (Fin n) F), a ∈ iw π F n hp ∧ b ∈ iw π F n hp ∧
      g = a * mono F hp w * b := by
  obtain ⟨a,ha,b,hb,H⟩ := isolate_all hp g .univ (by simp)
  obtain ⟨w,u,hu⟩ := isolated_normalize hp _ H
  let I := iw π F n hp
  refine ⟨w,a⁻¹ * unitDiag F u,b⁻¹,I.mul_mem (I.inv_mem ha) (unitDiag_mem hp u),I.inv_mem hb,?_⟩
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hu]; group

theorem iwahori_bruhat (hp : Irreducible π) (g : GL (Fin n) F) :
    ∃! w : Extended n, g ∈ DoubleCoset.doubleCoset (mono F hp w) (iw π F n hp) (iw π F n hp) := by
  obtain ⟨w,a,b,ha,hb,h⟩ := bruhat_exists hp g
  have hw : Hecke.Cell (iw π F n hp) (mono F hp) w g := ⟨a,ha,b,hb,h⟩
  simp_rw [← Hecke.cell_iff]
  exact ⟨w,hw,fun _ hv => cell_unique hp hv hw⟩

end
end LanglandsGroups.HigherRankBT
