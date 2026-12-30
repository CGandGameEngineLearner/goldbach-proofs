import Avoid
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {A U V W : Type} [Group A] [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (ρ : A →* End ℂ U) (σ : A →* End ℂ V) (τ : A →* End ℂ W)


theorem simple_link (hs : SmoothIrreducible σ) (ht : SmoothIrreducible τ)
    (T : W →ₗ[ℂ] U) (hne : T ≠ 0) (et : ∀ a x, T (τ a x) = ρ a (T x))
    (span : ∀ M : Submodule ℂ U, StableAt ρ M → M ≠ ⊤ →
      ∃ S : V →ₗ[ℂ] U, (∀ a x, S (σ a x) = ρ a (S x)) ∧ ¬ LinearMap.range S ≤ M) :
    ∃ f : W →ₗ[ℂ] V, f ≠ 0 ∧ ∀ a x, f (τ a x) = σ a (f x) := by
  obtain ⟨w,hw⟩ : ∃ w, T w ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  obtain ⟨M,hm,hx,maxi⟩ := avoid_vector ρ _ hw
  obtain ⟨S,es,hn⟩ := span M hm (fun h => hx (h.symm ▸ Submodule.mem_top))
  let N := M ⊔ LinearMap.range S
  have sn : StableAt ρ N := by
    intro a x h
    obtain ⟨y,hy,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add,← es]
    exact Submodule.add_mem_sup (hm a _ hy) ⟨_,rfl⟩
  have hw' := maxi N sn le_sup_left (fun h => hn (le_sup_right.trans h))
  have hall : N.comap T = ⊤ := by
    apply (ht.2 _ ?_).resolve_left
    · intro h
      have hz : w ∈ N.comap T := hw'
      rw [h,Submodule.mem_bot] at hz
      exact hw (by rw [hz,map_zero])
    · intro a x h
      change T (τ a x) ∈ N
      rw [et]
      exact sn _ _ h
  let L := M.mkQ.comp S
  have ker : LinearMap.ker L = ⊥ := by
    apply (hs.2 _ ?_).resolve_right
    · intro h
      apply hn
      rintro _ ⟨y,rfl⟩
      have hz : y ∈ LinearMap.ker L := h.symm ▸ Submodule.mem_top
      exact (Submodule.Quotient.mk_eq_zero M).mp hz
    · intro a x h
      change M.mkQ (S (σ a x)) = 0
      rw [es]
      exact (Submodule.Quotient.mk_eq_zero M).mpr (hm a _ ((Submodule.Quotient.mk_eq_zero M).mp h))
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective L ker
  let f := g.comp (M.mkQ.comp T)
  have rel (x : W) : S (f x) - T x ∈ M := by
    have h : x ∈ N.comap T := hall.symm ▸ Submodule.mem_top
    obtain ⟨y,hy,_,⟨z,rfl⟩,he⟩ := Submodule.mem_sup.mp h
    have e : M.mkQ (T x) = L z := by
      rw [← he,map_add,show M.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero M).mpr hy,zero_add]
      rfl
    have ef : f x = z := by
      change g (M.mkQ (T x)) = z
      rw [e]
      exact LinearMap.congr_fun hg z
    rw [ef,← he,sub_add_cancel_right]
    exact M.neg_mem hy
  refine ⟨f,?_,?_⟩
  · intro hf
    have hh := rel w
    rw [hf,LinearMap.zero_apply,map_zero,zero_sub] at hh
    exact hx (M.neg_mem_iff.mp hh)
  intro a x
  apply (LinearMap.ker_eq_bot.mp ker)
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero M).mpr
  rw [map_sub,es]
  have h := rel (τ a x)
  rw [et] at h
  have h' := hm a _ (rel x)
  rw [map_sub] at h'
  simpa using M.sub_mem h h'
