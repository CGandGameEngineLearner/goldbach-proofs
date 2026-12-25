import Mathlib
import Conjectures.Bsd.ClosureUpperAirMidV1

theorem Conjectures.Bsd.UpperAmRectLensForkComm : (
Conjectures.Bsd.UpperAirMidV1.SquareLensRect.AmRectLensForkComm
) := by
  constructor
  · intro K X Y Z _ _ _ _ _ _ _ f g D sf sg kf kg hf hg
    have h1 (x : X) : f (D x) = f x := DFunLike.congr_fun hf x
    have h2 (x : X) : g (D x) = 0 := DFunLike.congr_fun hg x
    constructor
    · constructor
      · intro x y he
        have hfx : x-y ∈ LinearMap.ker f := by
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
          exact congrArg Prod.fst he
        have hgx : x-y ∈ LinearMap.ker g := by
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
          exact congrArg Prod.snd he
        rw [kf, LinearMap.mem_ker] at hfx
        rw [kg, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hfx,
          sub_zero, sub_eq_zero] at hgx
        exact hgx
      · rintro ⟨y,z⟩
        obtain ⟨u,rfl⟩ := sf y
        obtain ⟨v,rfl⟩ := sg z
        refine ⟨D u + (v - D v), ?_⟩
        simp [h1,h2]
    · ext x <;> simp [h1,h2]
  · intro K XS Xs XT Xt Y Z _ _ _ _ _ _ _ _ _ _ _ _ _ s t l h S T E e F a R R' W W'
      b u u' v v' hs ss sl he ht st sh ha hl hr hw hs' hb hu hb' hv
    have A : (l.comp s).comp S = l.comp s := by rw [LinearMap.comp_assoc,hs]
    have B : (l.comp s).comp E = l.comp e := by rw [LinearMap.comp_assoc,he]
    have C : (h.comp t).comp T = h.comp t := by rw [LinearMap.comp_assoc,ht]
    have D : (h.comp t).comp F = h.comp a := by rw [LinearMap.comp_assoc,ha]
    refine ⟨A, sl.comp ss, B, C, sh.comp st, D, B.trans (hl.trans D.symm), ?_, ?_, ?_, ?_⟩
    · exact fun x hx => hr (Submodule.mem_map_of_mem hx)
    · rintro _ ⟨x,hx,rfl⟩
      apply hs' x
      exact hw (Submodule.mem_map_of_mem (f := LinearMap.id) (r := s x) (p := LinearMap.ker l) hx)
    · rw [← LinearMap.comp_assoc, hb, LinearMap.comp_assoc, ← hu, ← LinearMap.comp_assoc]
    · rw [← LinearMap.comp_assoc, hb', LinearMap.comp_assoc, ← hv, ← LinearMap.comp_assoc]
