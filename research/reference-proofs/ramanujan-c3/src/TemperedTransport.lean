import HaarTransport
namespace ResearchSupport.Defs.Ramanujan.C3.UnitaryTransport
open GroupModel Module MeasureTheory
noncomputable section
variable {A H V W : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : A →* End ℂ V} {σ : H →* End ℂ W}

theorem tempered_transport : TransportGoal := by
  intro A H _ _ _ _ _ _ V W _ _ _ _ π σ e K hk ho hp hs T hn ht
  have hb := intertwiner_bijective hp hs e T hn ht
  let u := LinearEquiv.ofBijective T hb
  refine ⟨forward hp hs e K hk ho T hb.2 ht,?_⟩
  refine forward hs hp e.symm (K.map e.toMonoidHom) (hk.image e.continuous)
    (e.toHomeomorph.isOpenMap _ ho) u.symm.toLinearMap u.symm.surjective ?_
  intro b y
  obtain ⟨a,rfl⟩ := e.surjective b
  apply u.injective
  change u (u.symm (σ (e a) y)) = T (π (e.symm (e a)) (u.symm y))
  rw [u.apply_symm_apply,e.symm_apply_apply,ht,show T (u.symm y) = y from u.apply_symm_apply y]
