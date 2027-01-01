import Mathlib

namespace SB

variable {k Γ W : Type} [Field k] [Group Γ] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (T : Γ → Module.End k W)

abbrev sstable (U : Submodule k W) : Prop := ∀ g x, x ∈ U → T g x ∈ U

abbrev piece (p : Module.End k W) : Prop :=
  p ≠ 0 ∧ p * p = p ∧ (∀ g, Commute p (T g)) ∧ ∀ U : Submodule k W,
    U ≤ LinearMap.range p → sstable T U → U = ⊥ ∨ U = LinearMap.range p

theorem splitPiece (hs : ∀ U, sstable T U → ∃ V, sstable T V ∧ IsCompl U V)
    (p : Module.End k W) (hn : p ≠ 0) (hp : p * p = p) (hc : ∀ g, Commute p (T g)) :
    ∃ e : Module.End k W, piece T e ∧ e * p = e ∧ p * e = e ∧
        LinearMap.range (p-e) < LinearMap.range p := by
  classical
  have hpr : sstable T (LinearMap.range p) := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨T g x, DFunLike.congr_fun (hc g).eq x⟩
  have hid : ∀ y ∈ LinearMap.range p, p y = y := by
    rintro y ⟨x, rfl⟩
    exact DFunLike.congr_fun hp x
  let ok := fun n : ℕ => ∃ U : Submodule k W, U ≤ LinearMap.range p ∧
    sstable T U ∧ U ≠ ⊥ ∧ Module.finrank k U = n
  have hex : ∃ n, ok n :=
    ⟨_, LinearMap.range p, le_rfl, hpr, mt LinearMap.range_eq_bot.mp hn, rfl⟩
  obtain ⟨U,hu,hstu,hnu,hdu⟩ := Nat.find_spec hex
  obtain ⟨V,hstv,hcuv⟩ := hs U hstu
  let f : Module.End k W := U.projection V hcuv
  have hf : ∀ x, f x ∈ U := Submodule.projection_apply_mem hcuv
  have hfu : ∀ x ∈ U, f x = x := fun _ hx => Submodule.projection_apply_of_mem_left hcuv hx
  have hfc : ∀ g, Commute f (T g) := by
    intro g
    change f * T g = T g * f
    apply LinearMap.ext
    intro x
    have hmx : x - f x ∈ V := Submodule.sub_projection_mem hcuv x
    have h : f (T g (x - f x)) = 0 :=
      Submodule.projection_apply_of_mem_right hcuv (hstv g _ hmx)
    rw [map_sub, map_sub, hfu _ (hstu _ _ (hf _)), sub_eq_zero] at h
    exact h
  let e := f * p
  have he : ∀ x, e x ∈ U := fun x => hf (p x)
  have heu : ∀ x ∈ U, e x = x := by
    intro x hx
    change f (p x) = x
    rw [hid x (hu hx), hfu x hx]
  have her : LinearMap.range e = U := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact he x
    · exact fun x hx => ⟨x, heu x hx⟩
  have hep : e * p = e := by rw [show e = f * p from rfl, mul_assoc, hp]
  have hpe : p * e = e := LinearMap.ext fun x => hid (e x) (hu (he x))
  have hee : e * e = e := LinearMap.ext fun x => heu (e x) (he x)
  have hne : e ≠ 0 := fun h => hnu (her.symm.trans (LinearMap.range_eq_bot.mpr h))
  refine ⟨e, ⟨hne, hee, fun g => (hfc g).mul_left (hc g), ?_⟩, hep, hpe, ?_⟩
  · rw [her]
    intro D hd hsD
    by_cases h : D = ⊥
    · exact Or.inl h
    right
    by_contra hne
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hd hne)
    rw [hdu] at hlt
    exact Nat.find_min hex hlt ⟨D, hd.trans hu, hsD, h, rfl⟩
  · refine lt_of_le_not_ge ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact (LinearMap.range p).sub_mem (LinearMap.mem_range_self p x) (hu (he x))
    · intro h
      apply hne
      apply LinearMap.ext
      intro x
      obtain ⟨y,hy⟩ := h (hu (he x))
      have hzero : e * (p - e) = 0 := by rw [mul_sub, hep, hee, sub_self]
      change e x = 0
      rw [← heu (e x) (he x), ← hy]
      exact DFunLike.congr_fun hzero y

end SB
