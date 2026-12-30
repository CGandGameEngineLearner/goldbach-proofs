import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.V23Part3PermutationCenterConjugator : (by
  classical
  exact
    ∀ (Γ I M E : Type) [Group Γ] [Finite Γ] [MulAction Γ I]
      [Group M] [Group E] [MulDistribMulAction Γ E] [MulDistribMulAction Γ M]
      (i : M →* E) (r : E →* (I → ℂˣ)),
      Function.Injective i → i.range = r.ker →
      (∀ γ : Γ, ∀ x, i (γ • x) = γ • i x) →
      (∀ γ : Γ, ∀ y t, r (γ • y) t = r y (γ⁻¹ • t)) →
      (∀ z, ∃ c ∈ Subgroup.center E, r c = z) →
      ∀ (Λ : Type) [Group Λ] (π : Λ →* Γ) (a b : Λ → M) (g : E),
        (∀ l, i (a l) * ((π l) • g) = g * i (b l)) →
        ∃ m : M, ∃ c ∈ Subgroup.center E,
          g = c * i m ∧ (∀ l, (π l) • c = c) ∧
          ∀ l, a l * ((π l) • m) = m * b l) := by
  classical
  intro Γ I M E _ _ _ _ _ _ _ i r hi hr he hγ hc Λ _ π a b g hg
  have ir (x) : r (i x) = 1 := MonoidHom.mem_ker.mp (hr ▸ (show i x ∈ i.range from ⟨x,rfl⟩))
  let H := π.range
  letI := Fintype.ofFinite H
  have inv (v : H) : r (v.val • g) = r g := by
    obtain ⟨l,hl⟩ := v.property
    simpa [ir,hl] using congrArg r (hg l)
  have root (u : ℂˣ) : ∃ z : ℂˣ, z ^ Fintype.card H = u := by
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq u.val (Fintype.card_pos (α := H))
    have hn : t ≠ 0 := by
      intro e
      exact u.ne_zero (ht.symm.trans (by rw [e,zero_pow Fintype.card_pos.ne']))
    exact ⟨Units.mk0 t hn,Units.ext ht⟩
  choose s hs using root
  obtain ⟨d,hd,rd⟩ := hc (fun t => s (r g t))
  have cen (u : Γ) : u • d ∈ Subgroup.center E := by
    rw [Subgroup.mem_center_iff]
    intro e
    simpa [smul_mul'] using congrArg (fun z => u • z)
      (Subgroup.mem_center_iff.mp hd (u⁻¹ • e))
  let C := Subgroup.center E
  letI : CommGroup C := { (inferInstance : Group C) with
    mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val) }
  let f (u : H) : C := ⟨u.val • d,cen _⟩
  let c := ∏ u, f u
  have rc : r c.val = r g := by
    have eq : ∀ u : H, r (f u).val = (fun t => s (r g t)) := by
      intro u
      funext t
      change r (u.val • d) t = _
      rw [hγ,rd]
      simp only [← hγ,inv]
    change (r.comp C.subtype) (∏ u, f u) = _
    rw [map_prod]
    simp only [MonoidHom.comp_apply,Subgroup.subtype_apply,eq,prod_const,card_univ]
    funext t
    exact hs _
  have fix (l : Λ) : π l • c.val = c.val := by
    let v : H := ⟨π l,l,rfl⟩
    let T : C →* C := (MulDistribMulAction.toMulEquiv E (π l)).toMonoidHom.comp C.subtype |>.codRestrict C
      (by
        intro z
        apply Subgroup.mem_center_iff.mpr
        intro e
        simpa [smul_mul'] using congrArg (fun y => π l • y)
          (Subgroup.mem_center_iff.mp z.property ((π l)⁻¹ • e)))
    suffices T c = c from congrArg Subtype.val this
    unfold c
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft v) _ _ (fun j => Subtype.ext ?_)
    exact (mul_smul (π l) j.val d).symm
  have mem : c.val⁻¹ * g ∈ i.range := by rw [hr,MonoidHom.mem_ker,map_mul,map_inv,rc,inv_mul_cancel]
  obtain ⟨m,hm⟩ := mem
  have eg : g = c.val * i m := by rw [hm,mul_inv_cancel_left]
  refine ⟨m,c.val,c.property,eg,fix,?_⟩
  intro l
  have h := hg l
  rw [eg,smul_mul',fix,← mul_assoc,Subgroup.mem_center_iff.mp c.property,mul_assoc,mul_assoc] at h
  apply hi
  rw [map_mul,map_mul,he]
  exact mul_left_cancel h
