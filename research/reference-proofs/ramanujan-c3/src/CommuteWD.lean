import LinearCompletion
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration Algebra
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem frobenius_commutes {s x T : End ℂ V}
    (h : FrobeniusPart s x) (ht : Commute T x) : Commute T s := by
  obtain ⟨hs,u,hn,hu,hx⟩ := h
  have a := hu.sub_right (Commute.one_right s)
  obtain ⟨n,hN,y,hY,hn',hy,eq⟩ := x.exists_isNilpotent_isSemisimple
  have c := commute_of_mem_adjoin_singleton_of_commute hN
    (commute_of_mem_adjoin_singleton_of_commute hY (Commute.refl x)).symm
  have e := End.isNilpotent_isSemisimple_unique (a.isNilpotent_mul_left hn) hs hn' hy
    ((Commute.refl s).mul_right a).symm c.symm (by simpa [mul_sub] using hx.symm.trans eq)
  exact e.2.symm ▸ (commute_of_mem_adjoin_singleton_of_commute hY ht)

variable {I : Type} [Group I]

theorem inertia_commutes (r : I →* (End ℂ V)ˣ) [Finite r.range]
    (t : I →* Multiplicative ℂ) (ht : ∃ a, (t a).toAdd ≠ 0)
    (N T : End ℂ V) (n : ℕ) (hn : 2 ≤ n)
    (eq : ∀ a, Commute T ((r a).val * truncated n N (t a).toAdd)) :
    Commute T N ∧ ∀ a, Commute T (r a).val := by
  obtain ⟨b,hb⟩ := ht
  let k := orderOf (r.rangeRestrict b)
  have hk : k ≠ 0 := (orderOf_pos _).ne'
  let d := b^k
  have hr : r d = 1 := by
    have hh : r.rangeRestrict d = 1 := by
      rw [show d = b^k from rfl,map_pow,pow_orderOf_eq_one]
    exact congrArg Subtype.val hh
  have hd : (t d).toAdd ≠ 0 := by simp [d,nsmul_eq_mul,hk,hb]
  let L := LinearMap.mulLeft ℂ T
  let R := LinearMap.mulRight ℂ T
  have poly (a : I) (l : End ℂ V →ₗ[ℂ] ℂ) (z : ℂ) :
      l (L ((r a).val * truncated n N z)) = l (R ((r a).val * truncated n N z)) := by
    obtain ⟨p,hp⟩ := (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates
      _ N n hn ((l.comp L).comp (LinearMap.mulLeft ℂ (r a).val))).1
    obtain ⟨q,hq⟩ := (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates
      _ N n hn ((l.comp R).comp (LinearMap.mulLeft ℂ (r a).val))).1
    change ∀ z, l (L ((r a).val * truncated n N z)) = p.eval z at hp
    change ∀ z, l (R ((r a).val * truncated n N z)) = q.eval z at hq
    rw [hp,hq]
    suffices p = q by rw [this]
    apply Polynomial.eq_of_infinite_eval_eq
    have inj : Function.Injective (fun i : ℕ => (t (a*d^i)).toAdd) := by
      intro i j h
      simp [nsmul_eq_mul] at h
      exact h.resolve_right (fun he => hd he)
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨i,rfl⟩
    change p.eval _ = q.eval _
    rw [← hp,← hq]
    have h := (eq (a*d^i)).eq
    rw [map_mul r,map_pow r,hr,one_pow,mul_one] at h
    exact congrArg l h
  constructor
  · apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro l
    rw [map_sub]
    have h : (fun z => l (L (truncated n N z))) = fun z => l (R (truncated n N z)) := by
      funext z
      simpa using poly 1 l z
    have dl := (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates _ N n hn (l.comp L)).2
    have dr := (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates _ N n hn (l.comp R)).2
    exact sub_eq_zero.mpr (dl.unique (h.symm ▸ dr))
  intro a
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub]
  have he : truncated n N 0 = 1 := by
    unfold truncated
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
  have ha := poly a l 0
  rw [he,mul_one] at ha
  exact sub_eq_zero.mpr ha
