import Conjectures.LanglandsBridges.Assembly.Core.TorusArc
import Conjectures.LanglandsBridges.Assembly.Core.Forms
namespace LiuEisenstein
open LiuAssembly
noncomputable section

variable {n : ℕ}

/-- No division by a discriminant. This still works when distinct
central characters acquire the same value at the identity. -/
theorem finiteRows {Z : Type} {r : ℕ} (row : Z → Fin r → TorusRing n) :
    ∃ (m : ℕ) (t : Fin m → Z) (b : Z → Fin m → TorusRing n),
      ∀ z j, row z j = ∑ i, b z i * row (t i) j := by
  classical
  let R := TorusRing n
  have : Algebra.FiniteType ℂ R := AddMonoidAlgebra.finiteType_of_fg ℂ (Fin n → ℤ)
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  have hfg : (Submodule.span R (Set.range row)).FG := IsNoetherian.noetherian _
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  choose u hu using fun i : s => (show ∃ z, row z = i.val from hs i.property)
  let e := (Fintype.equivFin s).symm
  let t (i : Fin (Fintype.card s)) := u (e i)
  have ht : Set.range (fun i => row (t i)) = (s : Set (Fin r → R)) := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      change row (t i) ∈ (s : Set _)
      rw [show row (t i) = (e i).val from hu _]
      exact (e i).property
    intro hv
    obtain ⟨i,hi⟩ := e.surjective ⟨v,hv⟩
    exact ⟨i,(hu (e i)).trans (congrArg Subtype.val hi)⟩
  have hh (z : Z) : row z ∈ Submodule.span R (Set.range (fun i => row (t i))) := by
    rw [ht,← he]
    exact Submodule.subset_span ⟨z,rfl⟩
  choose b hb using fun z => (Submodule.mem_span_range_iff_exists_fun R).mp (hh z)
  refine ⟨_,t,b,fun z j => ?_⟩
  have h := congrFun (hb z).symm j
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {P : Type} {D : Chart n}

/-- Dependence on the split center through finitely many Laurent
coefficients. The functions multiplying them need not be regular. -/
def CentralExpansion (data : P → RadicalData Γ) (Z : P → Subgroup G)
    (E : D.Ω → G → ℂ) : Prop :=
  ∀ p, ∃ (r : ℕ) (row : Z p → Fin r → TorusRing n) (v : D.Ω → G → Fin r → ℂ),
    ∀ x (z : Z p) g, (data p).period.term (E x) (z.val*g) =
      ∑ j, D.ev x (row z j) * v x g j

theorem generate {data : P → RadicalData Γ} {Z : P → Subgroup G} {E : D.Ω → G → ℂ}
    (h : CentralExpansion (D := D) data Z E) :
    ∃ (m : P → ℕ) (t : ∀ p, Fin (m p) → Z p) (b : ∀ p, Z p → Fin (m p) → TorusRing n),
      ∀ x, (Directions.mk data Z m t).recurs (fun p z i => D.ev x (b p z i)) (E x) := by
  classical
  choose r row v he using h
  choose m t b hb using fun p => finiteRows (row p)
  refine ⟨m,t,b,?_⟩
  intro x p z g
  change (data p).period.term (E x) (z.val*g) =
    ∑ i, D.ev x (b p z i) * (data p).period.term (E x) ((t p i).val*g)
  simp only [he, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f :=
    fun i j => D.ev x (b p z i) * (D.ev x (row p (t p i) j) * v p x g j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [hb p z j,map_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,mul_assoc]
end
end LiuEisenstein
#print axioms LiuEisenstein.finiteRows
#print axioms LiuEisenstein.generate
