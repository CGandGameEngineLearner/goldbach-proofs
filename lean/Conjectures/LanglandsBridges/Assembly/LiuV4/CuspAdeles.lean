import Conjectures.LanglandsBridges.Assembly.LiuV4.ParabolicLocal
namespace LiuGlobalTransfer.Parabolic
open ICv Filter
open TMA (B E O coeV)
open ResearchSupport.Defs.Ramanujan (Place)
set_option maxHeartbeats 900000
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]
  {S : Set (MvPolynomial (Z I) ℤ)} {G₀ : Subgroup (G I (B F))}
  (V : Place F → ValuationSubring (B F))
  (H : ∀ v, Subgroup (G I (E (V v)))) (K : ∀ v, Subgroup ↥(H v))
abbrev Adeles := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) cofinite

theorem rationalAdele (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    (hk : ∀ v, ∀ x : H v, x ∈ K v ↔ ∀ i j, x.val.val i j ∈ O (V v) ∧ x.val.inv i j ∈ O (V v))
    (y : G I (B F)) (hy : ∀ v, mp (coeV (V v)) y ∈ H v) :
    ∃ a : Adeles V H K, ∀ v, (a v).val = mp (coeV (V v)) y := by
  let z := fun v => (⟨_,hy v⟩ : H v)
  have hz : ∀ᶠ v in cofinite, z v ∈ K v := by
    filter_upwards [TMA.eReg k V hv y.val,TMA.eReg k V hv y.inv] with v h h'
    exact (hk v _).mpr fun i j => ⟨h i j,h' i j⟩
  exact ⟨⟨z,hz⟩,fun _ => rfl⟩

theorem adelicRadical (hG : ∀ g, g ∈ G₀ ↔ good S g)
    (hh : ∀ v, ∀ x ∈ H v, good S x)
    (e b : I → ℤ) (c y : G I (B F))
    (h : ∀ x ∈ G₀, (Upper e (c.inv*x.val*c.val) ↔ Upper b (y.val*x.val*y.inv)) ∧
      (Radical e (c.inv*x.val*c.val) ↔ Radical b (y.val*x.val*y.inv)))
    (a : Adeles V H K) (ha : ∀ v, (a v).val = mp (coeV (V v)) y)
    (f : Adeles V H K → ℂ) (left : ∀ x, f (a*x) = f x)
    (van : Vanishes f (fun x => ∀ v, Radical b (x v).val.val)) :
    Vanishes f (fun x => ∀ v, let C := mp (coeV (V v)) c
      Radical e (C.inv * (x v).val.val * C.val)) := by
  refine conjugateVanishing a left ?_ van
  intro z
  apply forall_congr'
  intro v
  change Radical e _ ↔ Radical b ((a v).val.val * (z v).val.val * (a v).val.inv)
  rw [ha v]
  exact (localConjugacy (coeV (V v)) hG e b c y h (hh v _ (z v).property)).2
end LiuGlobalTransfer.Parabolic
