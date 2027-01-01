import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Defs

namespace OL

variable {k Γ L J : Type} [Field k] [Group Γ] [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]

omit [Group Γ] [DecidableEq L] [DecidableEq J] in
private theorem inheritSS (r : Γ → Matrix L L k) (s : Γ → Matrix J J k)
    (e : (L → k) →ₗ[k] (J → k))
    (inj : Function.Injective e)
    (he : ∀ g x, e ((r g).mulVec x) = (s g).mulVec (e x))
    (fill : ∀ y, ∃ x z, e x + z = y ∧ fixed s z) : ss r ↔ ss s := by
  constructor
  · intro hr U hu
    have hv (g : Γ) (x : L → k) (hx : x ∈ U.comap e) : (r g).mulVec x ∈ U.comap e := by
      rw [Submodule.mem_comap,he]
      exact hu g _ hx
    obtain ⟨W,hw,hc⟩ := hr (U.comap e) hv
    let A := U ⊔ W.map e
    let Z : Submodule k (J → k) := ⨅ g, LinearMap.ker ((s g).mulVecLin - 1)
    have hz (z : J → k) : z ∈ Z ↔ fixed s z := by
      simp only [Z,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,Matrix.mulVecLin_apply,
        one_apply_eq_self,sub_eq_zero,fixed]
    have d : Disjoint U (W.map e) := by
      apply Submodule.disjoint_def.mpr
      rintro _ hx ⟨x,hx',rfl⟩
      rw [Submodule.disjoint_def.mp hc.disjoint x hx hx',map_zero]
    have top : A ⊔ Z = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨x,z,rfl,hz'⟩ := fill y
      have hx : x ∈ U.comap e ⊔ W := by rw [hc.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨u,hu',w,hw',rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      exact Submodule.add_mem_sup
        (Submodule.add_mem_sup (show e u ∈ U from hu') (Submodule.mem_map_of_mem hw'))
        ((hz z).mpr hz')
    obtain ⟨D,hd,hDZ⟩ := IsModularLattice.exists_disjoint_and_sup_eq
      (show A ⊓ Z ≤ Z from inf_le_right)
    have dl : D ≤ Z := le_sup_right.trans hDZ.le
    have c : IsCompl A D := by
      constructor
      · exact Submodule.disjoint_def.mpr fun x ha hb =>
          Submodule.disjoint_def.mp hd x ⟨ha,dl hb⟩ hb
      · apply codisjoint_iff.mpr
        apply top_unique
        calc
          ⊤ = A ⊔ Z := top.symm
          _ ≤ A ⊔ D := by
            apply sup_le le_sup_left
            rw [← hDZ]
            exact sup_le_sup_right inf_le_left _
    refine ⟨W.map e ⊔ D,?_,d.isCompl_sup_right_of_isCompl_sup_left c⟩
    intro g x hx
    obtain ⟨_,⟨w,hw',rfl⟩,z,hz',rfl⟩ := Submodule.mem_sup.mp hx
    rw [Matrix.mulVec_add,← he,(hz z).mp (dl hz') g]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (hw g w hw')) hz'
  · intro hs U hu
    have hm (g : Γ) (y : J → k) (hy : y ∈ U.map e) : (s g).mulVec y ∈ U.map e := by
      obtain ⟨x,hx,rfl⟩ := hy
      rw [← he]
      exact Submodule.mem_map_of_mem (hu g x hx)
    obtain ⟨W,hw,hc⟩ := hs (U.map e) hm
    refine ⟨W.comap e,?_,Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr (top_unique ?_)⟩
    · intro g x hx
      rw [Submodule.mem_comap,he]
      exact hw g _ hx
    · intro x hx hx'
      apply inj
      rw [map_zero]
      exact Submodule.disjoint_def.mp hc.disjoint _ (Submodule.mem_map_of_mem hx) hx'
    · intro x _
      have hx : e x ∈ U.map e ⊔ W := by rw [hc.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨_,⟨u,hu',rfl⟩,w,hw',h⟩ := Submodule.mem_sup.mp hx
      refine Submodule.mem_sup.mpr ⟨u,hu',x-u,?_,by abel⟩
      rw [Submodule.mem_comap,map_sub,← h,add_sub_cancel_left]
      exact hw'

theorem stable (r : Γ → Matrix L L k) (s : Γ → Matrix J J k)
    (T : Matrix J (L ⊕ Fin 1) k) (U : Matrix (L ⊕ Fin 1) J k)
    (htu : T * U = 1) (hut : U * T = 1) (hi : ∀ g, s g * T = T * add (r g)) :
    ss r ↔ ss s := by
  let p : (L → k) →ₗ[k] (L ⊕ Fin 1 → k) :=
    { toFun := fun x => Sum.elim x 0
      map_add' := by intro x y; funext i; cases i <;> simp
      map_smul' := by intro c x; funext i; cases i <;> simp }
  let e := T.mulVecLin.comp p
  have ep (x) : e x = T.mulVec (Sum.elim x 0) := rfl
  have inj : Function.Injective e := by
    intro x y h
    have h' := congrArg U.mulVec h
    rw [ep,ep,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hut,
      Matrix.one_mulVec,Matrix.one_mulVec] at h'
    exact funext fun i => congrFun h' (Sum.inl i)
  apply inheritSS r s e inj
  · intro g x
    rw [ep,ep,Matrix.mulVec_mulVec,hi,← Matrix.mulVec_mulVec]
    congr 1
    simp [add,Matrix.fromBlocks_mulVec,Function.comp_def]
    rfl
  · intro y
    let z := U.mulVec y
    let z' : L ⊕ Fin 1 → k := Sum.elim 0 (z ∘ Sum.inr)
    refine ⟨z ∘ Sum.inl,T.mulVec z',?_,?_⟩
    · rw [ep,← Matrix.mulVec_add,show Sum.elim (z ∘ Sum.inl) 0 + z' = z by
        funext i; cases i <;> simp [z']]
      unfold z
      rw [Matrix.mulVec_mulVec,htu,Matrix.one_mulVec]
    · intro g
      rw [Matrix.mulVec_mulVec,hi,← Matrix.mulVec_mulVec]
      congr 1
      simp [add,Matrix.fromBlocks_mulVec,z',Function.comp_def]
      rw [show (fun _ : L => (0 : k)) = (0 : L → k) from rfl,Matrix.mulVec_zero]
end OL
