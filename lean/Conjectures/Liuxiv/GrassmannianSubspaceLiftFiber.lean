import Mathlib

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem Conjectures.Liuxiv.GrassmannianSubspaceLiftFiber : (∀ (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (E : Submodule K V) (S : Submodule K E)
  (T : Submodule K (V ⧸ E)),
  let P := {W : Submodule K V //
    W ⊓ E = S.map E.subtype ∧ W.map E.mkQ = T}
  Nonempty (P ≃ (T →ₗ[K] (E ⧸ S))) ∧
  Nat.card P = Fintype.card K ^ (Module.finrank K T *
    (Module.finrank K E - Module.finrank K S))) := by
  classical
  intro K V _ _ _ _ _ E S T P
  obtain ⟨p,hp⟩ := E.subtype.exists_leftInverse_of_injective E.ker_subtype
  have pr (x : E) : p x.val = x := DFunLike.congr_fun hp x
  let m := S.mkQ.comp p
  have qzero (x : V) : E.mkQ x = 0 ↔ x ∈ E := by
    rw [← LinearMap.mem_ker,E.ker_mkQ]
  have both (x : V) (hx : x ∈ E) : m x = 0 ↔ x ∈ S.map E.subtype := by
    change S.mkQ (p x) = 0 ↔ _
    rw [← LinearMap.mem_ker,S.ker_mkQ]
    constructor
    · intro h
      exact ⟨p x,h,congrArg Subtype.val (pr ⟨x,hx⟩)⟩
    · rintro ⟨y,hy,rfl⟩
      change p y.val ∈ S
      rw [pr]
      exact hy
  have lift (t : T) (v : E ⧸ S) : ∃ x : V, E.mkQ x = t.val ∧ m x = v := by
    obtain ⟨a,ha⟩ := LinearMap.range_eq_top.mp E.range_mkQ t.val
    obtain ⟨b,hb⟩ := LinearMap.range_eq_top.mp S.range_mkQ v
    let y := b - p a
    refine ⟨a+y.val,?_,?_⟩
    · rw [map_add,ha,(qzero y.val).mpr y.property,add_zero]
    change S.mkQ (p (a+y.val)) = _
    rw [map_add,pr]
    dsimp only [y]
    rw [show p a + (b - p a) = b by abel,hb]
  let A (f : T →ₗ[K] (E ⧸ S)) : Submodule K V :=
    { add_mem' := by
        rintro x y ⟨t,ht,hx⟩ ⟨u,hu,hy⟩
        exact ⟨t+u,by rw [map_add,ht,hu]; rfl,by rw [map_add,hx,hy,map_add]⟩
      carrier := {x | ∃ t : T, E.mkQ x = t.val ∧ m x = f t}
      zero_mem' := ⟨0,map_zero _,(map_zero m).trans (map_zero f).symm⟩
      smul_mem' := by
        rintro a x ⟨t,ht,hx⟩
        exact ⟨a • t,by rw [map_smul,ht]; rfl,by rw [map_smul,hx,map_smul]⟩ }
  have spec (f : T →ₗ[K] (E ⧸ S)) : A f ⊓ E = S.map E.subtype ∧ (A f).map E.mkQ = T := by
    constructor
    · ext x
      constructor
      · rintro ⟨⟨t,ht,hx⟩,h⟩
        have e : t = 0 := Subtype.ext (ht.symm.trans ((qzero x).mpr h))
        exact (both _ h).mp (hx.trans (by rw [e,map_zero]))
      · intro h
        have hx : x ∈ E := by
          obtain ⟨v,_,rfl⟩ := h
          exact v.property
        exact ⟨⟨0,(qzero _).mpr hx,((both _ hx).mpr h).trans (map_zero f).symm⟩,hx⟩
    ext t
    constructor
    · rintro ⟨x,⟨y,hy,_⟩,rfl⟩
      rw [hy]
      exact y.property
    intro h
    obtain ⟨x,hx,ex⟩ := lift ⟨t,h⟩ (f ⟨t,h⟩)
    exact ⟨x,⟨_,hx,ex⟩,hx⟩
  let F : (T →ₗ[K] (E ⧸ S)) → P := fun f => ⟨A f,spec f⟩
  have inj : Function.Injective F := by
    intro f g e
    apply LinearMap.ext
    intro t
    obtain ⟨x,hx,hy⟩ := lift t (f t)
    have h : x ∈ (F f).val := ⟨t,hx,hy⟩
    rw [e] at h
    obtain ⟨u,hu,hg⟩ := h
    have he : u = t := Subtype.ext (hu.symm.trans hx)
    exact hy.symm.trans (hg.trans (congrArg g he))
  have sur : Function.Surjective F := by
    rintro ⟨W,hW,hT⟩
    have existsLift (t : T) : ∃ a ∈ W, E.mkQ a = t.val := by
      have h := t.property
      exact (show t.val ∈ W.map E.mkQ by rwa [hT])
    choose l hl el using existsLift
    have uni {x y : V} (hx : x ∈ W) (hy : y ∈ W) (e : E.mkQ x = E.mkQ y) : m x = m y := by
      have h : x-y ∈ E := (qzero _).mp (by rw [map_sub,e,sub_self])
      rw [← sub_eq_zero,← map_sub,both _ h,← hW]
      exact ⟨W.sub_mem hx hy,h⟩
    let f : T →ₗ[K] (E ⧸ S) :=
      { toFun := fun t => m (l t)
        map_add' := by
          intro t u
          rw [← map_add]
          exact uni (hl _) (W.add_mem (hl _) (hl _)) (by rw [el,map_add,el,el]; rfl)
        map_smul' := by
          intro c t
          change m (l (c • t)) = c • m (l t)
          rw [← map_smul]
          exact uni (hl _) (W.smul_mem _ (hl _)) (by rw [el,map_smul,el]; rfl) }
    refine ⟨f,Subtype.ext ?_⟩
    change A f = W
    ext x
    constructor
    · rintro ⟨t,hx,h⟩
      have e : x - l t ∈ E := (qzero _).mp (by rw [map_sub,hx,el,sub_self])
      have w : x - l t ∈ W ⊓ E := by
        rw [hW,← both _ e,map_sub]
        exact sub_eq_zero.mpr h
      simpa using W.add_mem w.1 (hl t)
    intro hx
    have ht : E.mkQ x ∈ T := by rw [← hT]; exact ⟨x,hx,rfl⟩
    exact ⟨⟨_,ht⟩,rfl,uni hx (hl _) (el ⟨_,ht⟩).symm⟩
  let e := (Equiv.ofBijective F ⟨inj,sur⟩).symm
  refine ⟨⟨e⟩,?_⟩
  rw [Nat.card_congr e,Module.natCard_eq_pow_finrank (K := K),Nat.card_eq_fintype_card,
    Module.finrank_linearMap]
  have h : Module.finrank K (E ⧸ S) = Module.finrank K E - Module.finrank K S := by
    have := S.finrank_quotient_add_finrank
    omega
  rw [h]
