import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Geom

namespace SFrame
open Matrix Module
variable {F : Type} [Field F] {m : ℕ}

noncomputable def image (g : H F m) := LinearMap.range (g.val.mulVecLin.comp inc)
theorem img1 : image (1 : H F m) = LinearMap.ker lo := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    simp [LinearMap.mem_ker]
    rfl
  · intro hx
    refine ⟨hi x, ?_⟩
    change (1 : Matrix (J m) (J m) F) *ᵥ inc (hi x) = x
    rw [one_mulVec]
    funext i
    rcases i with i|i
    · rfl
    · exact (congrFun (LinearMap.mem_ker.mp hx) i).symm

theorem imLag {g : H F m} (hg : Iso g) : DickInt.Lag q m (image g) := by
  constructor
  · have h : Function.Injective (g.val.mulVecLin.comp inc) := (inj g).comp incInj
    rw [image,LinearMap.finrank_range_of_inj h]
    simp
  · rintro _ ⟨x,rfl⟩
    change q (g.val *ᵥ inc x) = 0
    rw [q_eq,hg]
    simp [Q,inc]

theorem spaceDim : finrank F (J m → F) = 2*m := by simp [J,two_mul]

theorem rankInf (g : H F m) :
    finrank F (image (1 : H F m) ⊓ image g : Submodule F (J m → F)) + (C g).rank = m := by
  let e := g.val.mulVecLin.comp inc
  have he : Function.Injective e := (inj g).comp incInj
  have hm : lo.comp e = (C g).mulVecLin := LinearMap.ext fun x => botVec g x
  have eq : (image 1 ⊓ image g) = (LinearMap.ker (C g).mulVecLin).map e := by
    rw [img1,inf_comm,← hm,LinearMap.ker_comp,Submodule.map_comap_eq]
    rfl
  rw [eq, ← (Submodule.equivMapOfInjective e he _).finrank_eq, Matrix.rank, add_comm,
    LinearMap.finrank_range_add_finrank_ker]
  simp

theorem img_mul (g h : H F m) : image (g*h) = (image h).map g.val.mulVecLin := by
  rw [image,image,← LinearMap.range_comp,Units.val_mul,Matrix.mulVecLin_mul,LinearMap.comp_assoc]

set_option maxHeartbeats 400000 in
theorem parity {g h : H F m} (hg : Iso g) (hh : Iso h) :
    (C (g*h)).rank % 2 = ((C g).rank + (C h).rank) % 2 := by
  have e := DickInt.triple nd spaceDim (imLag oneIso) (imLag hg) (imLag (mulIso hg hh))
  have t : finrank F (image g ⊓ image (g*h) : Submodule F (J m → F)) =
      finrank F (image 1 ⊓ image h : Submodule F (J m → F)) := by
    have u : image g = (image 1).map g.val.mulVecLin := by simpa using img_mul g 1
    rw [img_mul,u,← Submodule.map_inf _ (inj g)]
    exact (Submodule.equivMapOfInjective _ (inj g) _).finrank_eq.symm
  have e1 := rankInf g
  have e2 := rankInf h
  have e3 := rankInf (g*h)
  omega

theorem near {g : H F m} (hg : Iso g) (ha : IsUnit (A g)) : Even (C g).rank := by
  let B : Submodule F (J m → F) := LinearMap.ker hi
  have hb : DickInt.Lag q m B := by
    constructor
    · have hs : Function.Surjective (hi (m:=m) (F:=F)) := fun x => ⟨inc x,rfl⟩
      have h := LinearMap.finrank_range_add_finrank_ker (hi (m:=m) (F:=F))
      rw [LinearMap.range_eq_top.mpr hs,finrank_top,spaceDim] at h
      simp only [finrank_fintype_fun_eq_card,Fintype.card_fin] at h
      unfold B
      omega
    · intro x hx
      rw [q_eq,Q]
      exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left
        (congrFun (show hi x = 0 from hx) i) _
  have disj (h : H F m) (ha : IsUnit (A h)) : image h ⊓ B = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    change hi (h.val *ᵥ inc x) = 0 at hx
    rw [topVec] at hx
    have he := (mulVec_injective_iff_isUnit.mpr ha) (hx.trans (mulVec_zero _).symm)
    subst x
    simp
  have h1 : A (1 : H F m) = 1 := by ext; simp [A,Matrix.one_apply]
  have e := DickInt.triple nd spaceDim (imLag oneIso) (imLag hg) hb
  rw [disj _ (h1.symm ▸ isUnit_one),disj _ ha,finrank_bot] at e
  have h := rankInf g
  rw [Nat.even_iff]
  omega

end SFrame
