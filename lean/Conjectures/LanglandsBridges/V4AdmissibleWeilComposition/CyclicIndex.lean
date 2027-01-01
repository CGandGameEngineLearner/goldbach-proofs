import Mathlib

namespace AC

theorem cyclicIndex {G U : Type} [Group G] [Group U] (r : G →* U)
    (φ : G) (S : Set U) (hs : S.Finite)
    (h : ∀ g : G, ∃ y : G, r y ∈ S ∧ y⁻¹ * g ∈ Subgroup.zpowers φ) :
    ((Subgroup.zpowers (r φ)).comap r).FiniteIndex := by
  classical
  let K := (Subgroup.zpowers (r φ)).comap r
  letI : Finite S := hs.to_subtype
  have rep (q : G ⧸ K) : ∃ y : G, r y ∈ S ∧ (y : G ⧸ K) = q := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y,hy,hy'⟩ := h g
    obtain ⟨z,ez⟩ := Subgroup.mem_zpowers_iff.mp hy'
    refine ⟨y,hy, QuotientGroup.eq.mpr ?_⟩
    change r (y⁻¹ * g) ∈ Subgroup.zpowers (r φ)
    rw [← ez,map_zpow]
    exact Subgroup.zpow_mem_zpowers _ _
  choose y hy ey using rep
  let f : (G ⧸ K) → S := fun q => ⟨r (y q),hy q⟩
  have hinj : Function.Injective f := by
    intro q t hqt
    have e : r (y q) = r (y t) := congrArg Subtype.val hqt
    refine (ey q).symm.trans (Eq.trans (QuotientGroup.eq.mpr ?_) (ey t))
    change r ((y q)⁻¹ * y t) ∈ Subgroup.zpowers (r φ)
    rw [map_mul,map_inv,e,inv_mul_cancel]
    exact Subgroup.one_mem _
  haveI : Finite (G ⧸ K) := Finite.of_injective f hinj
  exact Subgroup.finiteIndex_of_finite_quotient

theorem cyclicStable {k : Type} [Field k] {n : ℕ}
    (u : (Matrix (Fin n) (Fin n) k)ˣ) (Y : Submodule k (Fin n → k))
    (hy : ∀ x ∈ Y, u.val.mulVec x ∈ Y)
    (z : ℤ) : ∀ x ∈ Y, (u ^ z).val.mulVec x ∈ Y := by
  have inv (x : Fin n → k) : (u⁻¹).val.mulVec (u.val.toLin' x) = x := by
    rw [Matrix.toLin'_apply,Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec]
  have hinv : ∀ x ∈ Y, (u⁻¹).val.mulVec x ∈ Y := by
    let f : Y →ₗ[k] Y := u.val.toLin'.restrict (fun {x} hx => hy x hx)
    have hf : Function.Injective f := by
      intro x y eq
      have e : u.val.toLin' x.val = u.val.toLin' y.val := congrArg Subtype.val eq
      exact Subtype.ext ((inv x.val).symm.trans ((congrArg (u⁻¹).val.mulVec e).trans (inv y.val)))
    intro x hx
    obtain ⟨y,ey⟩ := (LinearMap.injective_iff_surjective.mp hf) ⟨x,hx⟩
    have e : u.val.toLin' y.val = x := congrArg Subtype.val ey
    rw [← e,inv]
    exact y.property
  have stable (v : (Matrix (Fin n) (Fin n) k)ˣ) (hv : ∀ x ∈ Y, v.val.mulVec x ∈ Y)
      (m : ℕ) (x : Fin n → k) (hx : x ∈ Y) : (v ^ m).val.mulVec x ∈ Y := by
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [pow_succ',Units.val_mul,← Matrix.mulVec_mulVec]
      exact hv _ ih
  cases z with
  | ofNat i => simpa using stable u hy i
  | negSucc i => simpa [zpow_negSucc,inv_pow] using stable _ hinv (i+1)

end AC
