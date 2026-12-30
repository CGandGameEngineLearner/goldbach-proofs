import CompactOrbit
namespace ResearchSupport.Defs.Ramanujan.C3.UnitaryTransport
open GroupModel Module MeasureTheory
noncomputable section
variable {A H V W : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : A →* End ℂ V} {σ : H →* End ℂ W}

theorem fixed_riesz (hp : SmoothAdmissibleUnitary π) (K : Subgroup A)
    (hk : IsCompact (K : Set A)) (ho : IsOpen (K : Set A))
    (l : V →ₗ[ℂ] ℂ) (hl : ∀ a ∈ K, ∀ x, l (π a x) = l x) :
    ∃ y : V, ∀ x, inner ℂ y x = l x := by
  let S := fixedSpace π K
  let : FiniteDimensional ℂ S := hp.2.2.2.2 K ho hk
  let : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  let f := (l.comp S.subtype).toContinuousLinearMap
  obtain ⟨y,hy⟩ := (InnerProductSpace.toDual ℂ S).surjective f
  have e (w : V) (hw : w ∈ S) : inner ℂ y.val w = l w :=
    DFunLike.congr_fun hy (⟨w,hw⟩ : S)
  refine ⟨y.val,fun x => ?_⟩
  obtain ⟨d,t,hd,ht,h⟩ := compact_orbit K hk x (hp.2.1 x)
  have hi (i : Fin d) : inner ℂ y.val (π (t i) x) = inner ℂ y.val x := by
    have h' := hp.2.2.1 (t i) y.val x
    rwa [y.property (t i) (ht i)] at h'
  have eq := e _ h
  rw [inner_sum,map_sum] at eq
  simp only [hi,fun i => hl (t i) (ht i) x,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at eq
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') eq

omit [IsTopologicalGroup H] in
theorem pull_inner (hp : SmoothAdmissibleUnitary π) (hs : SmoothAdmissibleUnitary σ)
    (e : A ≃ₜ* H) (K : Subgroup A) (hk : IsCompact (K : Set A)) (ho : IsOpen (K : Set A))
    (T : V →ₗ[ℂ] W) (ht : ∀ a x, T (π a x) = σ (e a) (T x)) (y : W) :
    ∃ z : V, ∀ x, inner ℂ (T x) y = inner ℂ x z := by
  let U := (stabilizer σ y).comap e.toMonoidHom
  have hu : IsOpen (U : Set A) :=
    (show IsOpen (stabilizer σ y : Set H) from hs.2.1 y).preimage e.continuous
  let l := (innerSL ℂ y).toLinearMap.comp T
  have h (a : A) (ha : a ∈ K ⊓ U) (x : V) : l (π a x) = l x := by
    change inner ℂ y (T (π a x)) = inner ℂ y (T x)
    rw [ht]
    have eq := hs.2.2.1 (e a) y (T x)
    rwa [show σ (e a) y = y from ha.2] at eq
  obtain ⟨z,hz⟩ := fixed_riesz hp (K ⊓ U) (hk.inter_right (U.isClosed_of_isOpen hu))
    (ho.inter hu) l h
  refine ⟨z,fun x => ?_⟩
  have eq := congrArg (starRingEnd ℂ) (show inner ℂ z x = inner ℂ y (T x) from hz x)
  rw [inner_conj_symm,inner_conj_symm] at eq
  exact eq.symm
