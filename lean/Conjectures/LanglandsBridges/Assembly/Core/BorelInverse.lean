import Conjectures.LanglandsBridges.Assembly.Core.LocalFamily
import Conjectures.LanglandsBridges.BridgeSatakeInverseOrbitCount
open LiuSynthesis Conjectures.LanglandsBridges
noncomputable section
namespace LiuAssembly.BorelData
variable {G X : Type} [Group G] [CommGroup X] {K : Subgroup G} (D : BorelData K X)

def count (b : D.B) : ℕ :=
  let U := K.subgroupOf D.B
  Nat.card (Set.range fun u : U => (↑(u.val * b) : D.B ⧸ U))

def HalfModulus : Prop :=
  ∀ b : D.B, (D.count b : ℂ) * (D.weight b).val ^ 2 = (D.count b⁻¹ : ℂ)

def chooseRep (g : G) := (D.iw g).choose

theorem representatives {g : G} {n : ℕ} {b : Fin n → G} (h : Reps K g n b) :
    Reps K g n (fun i => (D.chooseRep (b i)).val) := by
  have eq (i) : (↑(D.chooseRep (b i)).val : G ⧸ K) = ↑(b i) :=
    QuotientGroup.eq.mpr (D.iw _).choose_spec
  constructor
  · intro z
    rw [h.1]
    apply exists_congr
    intro i
    rw [← QuotientGroup.eq,← QuotientGroup.eq,eq]
  · intro i j hij
    apply h.2
    apply QuotientGroup.eq.mp
    rw [← eq,← eq j]
    exact QuotientGroup.eq.mpr hij

theorem orbit_finite (h : ∀ g, Small K g) (b : D.B) : Small (K.subgroupOf D.B) b := by
  let U := K.subgroupOf D.B
  let f (q : D.B ⧸ U) := (↑q.out.val : G ⧸ K)
  apply Set.Finite.of_finite_image (f := f)
  · apply (h b.val).subset
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    refine ⟨⟨u.val.val,u.property⟩,?_⟩
    exact (QuotientGroup.eq.mpr (show (u.val*b)⁻¹ * (↑(u.val*b) : D.B ⧸ U).out ∈ U from
      QuotientGroup.eq.mp (Quotient.out_eq _).symm) : (↑(u.val.val*b.val) : G ⧸ K) = _)
  · intro a _ c _ hac
    have hh : (a.out.val)⁻¹*c.out.val ∈ K := QuotientGroup.eq.mp hac
    exact (Quotient.out_eq a).symm.trans
      ((QuotientGroup.eq.mpr (show a.out⁻¹*c.out ∈ U from hh)).trans
        (Quotient.out_eq c))

theorem inverse (h : ∀ g, Small K g) (hd : D.HalfModulus) (t : X →* ℂˣ) (g : G) :
    eval t (D.polynomial g⁻¹ (h g⁻¹)) = eval t⁻¹ (D.polynomial g (h g)) := by
  let b := partition K g (h g)
  let c := partition K g⁻¹ (h g⁻¹)
  have ht := BridgeSatakeInverseOrbitCount G K D.B D.weight (t.comp D.degree)
    (fun u hu => ⟨D.wtK _ hu,by rw [MonoidHom.comp_apply,D.degK _ hu,map_one]⟩)
    (fun u => ⟨D.orbit_finite h u,hd u⟩)
    g b.n c.n (fun i => D.chooseRep (b.b i)) (fun i => D.chooseRep (c.b i))
    (D.representatives b.reps) (D.representatives c.reps)
  rw [D.evaluated t _ _ (D.representatives c.reps),D.evaluated t⁻¹ _ _ (D.representatives b.reps)]
  have e (s : X →* ℂˣ) (u : D.B) :
      D.vector s u.val = (D.weight u).val * (s (D.degree u)).val := by
    simpa using D.vector_formula s u 1 K.one_mem
  simp only [e,MonoidHom.inv_apply]
  simpa only [Units.val_inv_eq_inv_val, MonoidHom.comp_apply] using ht
end LiuAssembly.BorelData
#print axioms LiuAssembly.BorelData.inverse
