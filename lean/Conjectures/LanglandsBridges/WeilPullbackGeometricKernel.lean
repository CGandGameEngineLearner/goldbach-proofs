import Mathlib

theorem Conjectures.LanglandsBridges.WeilPullbackGeometricKernel : (by
  classical
  exact
    ∀ (Γ D : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
      [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
      (p : Γ →* D) (φ : Multiplicative ℤ →* D),
      let W := (p.comp (MonoidHom.fst Γ (Multiplicative ℤ))).eqLocus
        (φ.comp (MonoidHom.snd Γ (Multiplicative ℤ)))
      let j := (MonoidHom.fst Γ (Multiplicative ℤ)).comp W.subtype
      let d := (MonoidHom.snd Γ (Multiplicative ℤ)).comp W.subtype
      Continuous p → Function.Surjective p → Function.Injective φ → DenseRange φ →
      DenseRange j ∧ Function.Injective j ∧ Function.Surjective d ∧
      IsOpen (d.ker : Set W) ∧ IsCompact (d.ker : Set W) ∧
      (∃ e : ↥d.ker ≃ₜ* ↥p.ker, ∀ x, (e x).val = j x.val) ∧
      ∀ O : Set W, IsOpen O → 1 ∈ O →
        ∃ K : Subgroup W, IsOpen (K : Set W) ∧ K ≤ d.ker ∧
          IsCompact (K : Set W) ∧ (K : Set W) ⊆ O) := by
  intro Γ D _ _ _ _ _ _ _ _ _ _ p φ W j d hp hs hi hd
  have h (x : W) : p (j x) = φ (d x) := x.property
  have hj : Continuous j := continuous_fst.comp continuous_subtype_val
  have ht : Continuous d := continuous_snd.comp continuous_subtype_val
  have ho : IsOpen (d.ker : Set W) := (isOpen_discrete ({1} : Set (Multiplicative ℤ))).preimage ht
  have hj' : Function.Injective j := by
    intro x y he
    exact Subtype.ext (Prod.ext he (hi (show φ (d x) = φ (d y) by rw [← h,← h,he])))
  let u : p.ker → W := fun x => ⟨(x,1),show p x = φ 1 by rw [map_one];exact x.property⟩
  have hu : Continuous u := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  haveI : CompactSpace p.ker := isCompact_iff_compactSpace.mp (isClosed_eq hp continuous_const).isCompact
  have hk : IsCompact (d.ker : Set W) := by
    have eq : (d.ker : Set W) = Set.range u := by
      ext x
      exact ⟨fun hx => ⟨⟨j x,show p (j x) = 1 by rw [h,show d x = 1 from hx,map_one]⟩,hj' rfl⟩,
        by rintro ⟨y,rfl⟩; rfl⟩
    rw [eq]
    exact isCompact_range hu
  let f := (j.comp d.ker.subtype).codRestrict p.ker (fun x => show p (j x.val) = 1 by
    rw [h,show d x.val = 1 from x.property,map_one])
  have hb : Function.Bijective f := ⟨fun x y e => Subtype.ext (hj' (congrArg (fun z : p.ker => z.val) e)),
    fun y => ⟨⟨u y,rfl⟩,rfl⟩⟩
  haveI : CompactSpace d.ker := isCompact_iff_compactSpace.mp hk
  let e := MulEquiv.ofBijective f hb
  have he : Continuous e := (hj.comp continuous_subtype_val).subtype_mk _
  refine ⟨?_,hj',?_,ho,hk,⟨{e with continuous_toFun := he,continuous_invFun := (Continuous.homeoOfEquivCompactToT2 he).continuous_invFun},fun _ => rfl⟩,?_⟩
  · intro x
    rw [mem_closure_iff]
    intro U hU hx
    have hop : IsOpen (p '' U) := by
      have hsat : IsOpen (p ⁻¹' (p '' U)) := by
        rw [isOpen_iff_forall_mem_open]
        rintro y ⟨z,hz,heq⟩
        refine ⟨(fun t => z*y⁻¹*t) ⁻¹' U,?_,hU.preimage (by fun_prop),by simpa⟩
        intro t ht
        exact ⟨_,ht,by simp only [map_mul,map_inv,heq,mul_inv_cancel,one_mul]⟩
      have eq : p '' U = (p '' (p ⁻¹' (p '' U))ᶜ)ᶜ := by
        ext y
        obtain ⟨x,rfl⟩ := hs y
        exact ⟨by rintro h ⟨z,hz,hzx⟩;exact hz (by simpa [Set.mem_preimage,hzx]),fun h => by by_contra hh;exact h ⟨x,hh,rfl⟩⟩
      rw [eq]
      exact (hsat.isClosed_compl.isCompact.image hp).isClosed.isOpen_compl
    obtain ⟨_,⟨y,hy,heq⟩,z,rfl⟩ := (mem_closure_iff.mp (hd (p x))) _ hop (Set.mem_image_of_mem p hx)
    exact ⟨y,hy,⟨⟨(y,z),heq⟩,rfl⟩⟩
  · intro z
    obtain ⟨x,hx⟩ := hs (φ z)
    exact ⟨⟨(x,z),hx⟩,rfl⟩
  · intro O hO h1
    obtain ⟨K,hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (G := ProfiniteGrp.of p.ker) (hO.preimage hu) (show (1 : p.ker) ∈ u ⁻¹' O from h1)
    let L : Subgroup W := (K.toSubgroup.comap f).map d.ker.subtype
    have hl : IsOpen (L : Set W) := ho.isOpenMap_subtype_val _ (K.isOpen.preimage he)
    have hle : L ≤ d.ker := by rintro _ ⟨x,_,rfl⟩; exact x.property
    refine ⟨L,hl,hle,hk.of_isClosed_subset (L.isClosed_of_isOpen hl) hle,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hux : u (f x) = x.val := hj' rfl
    change x.val ∈ O
    exact hux ▸ (show u (f x) ∈ O from hK hx)
