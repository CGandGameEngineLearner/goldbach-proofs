import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Common
import Conjectures.LanglandsBridges.V3SplitGlValuationFlagIwasawa

namespace TS

variable {E : Type} [Field E] (A : Subfield E) (O : ValuationSubring E)
    (H : Subgroup (M E)ˣ) (K : Subgroup H)
    (hh : ∀ x, x ∈ H ↔ ∀ i j, x.val i j ∈ A)
    (hk : ∀ x : H, x ∈ K ↔ ∀ i j, x.val.val i j ∈ O ∧ x.val.inv i j ∈ O)


include hh hk in
theorem upperGL (x : H) :
    ∃ b : H, b.val.val 1 0 = 0 ∧ ∃ a ∈ K, x = b * a := by
  let f : (M A)ˣ →* (M E)ˣ := Matrix.GeneralLinearGroup.map A.subtype
  have hm (g : (M A)ˣ) : f g ∈ H :=
    (hh _).mpr fun i j => (g.val i j).property
  let u : (M A)ˣ →* H := f.codRestrict H hm
  let y : M A := Matrix.of fun i j => ⟨x.val.val i j,(hh _).mp x.property i j⟩
  let z : M A := Matrix.of fun i j => ⟨x.val.inv i j,(hh _).mp (H.inv_mem x.property) i j⟩
  have hy : y.map A.subtype = x.val.val := rfl
  have hz : z.map A.subtype = x.val.inv := rfl
  have inj : Function.Injective (fun m : M A => m.map A.subtype) := by
    intro p q h
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    exact congrArg (fun m : M E => m i j) h
  let g : (M A)ˣ := ⟨y,z,by
    apply inj
    dsimp only
    rw [Matrix.map_mul,hy,hz,x.val.val_inv,Matrix.map_one _ (map_zero _) (map_one _)],by
    apply inj
    dsimp only
    rw [Matrix.map_mul,hz,hy,x.val.inv_val,Matrix.map_one _ (map_zero _) (map_one _)]⟩
  obtain ⟨b,a,hg,hb,_,ha,_⟩ :=
    (Conjectures.LanglandsBridges.V3SplitGlValuationFlagIwasawa A (O.comap A.subtype) 2).1 g
  have h10 := hb 1 0 (by decide)
  refine ⟨u b,?_,u a,(hk _).mpr (fun i j => ha i j),?_⟩
  · change A.subtype (b.val 1 0) = 0
    rw [h10,map_zero]
  · rw [← map_mul,← hg]
    exact Subtype.ext (Units.ext (show x.val.val = (u g).val.val from rfl))

end TS
