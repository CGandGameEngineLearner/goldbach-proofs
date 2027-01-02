import Conjectures.LanglandsBridges.Assembly.LiuV4.AutomorphicRep
namespace LiuGlobalTransfer.Form.Automorphic
noncomputable section
set_option maxHeartbeats 5000000
variable {A : Type} [Group A] [TopologicalSpace A] {rat : A → Prop}
  {f : A → ℂ} {N : Submodule ℂ (A → ℂ)}

def fixedSubspace (h : Automorphic rat f N) (J : Subgroup A) : Submodule ℂ h.Space where
  carrier := {x | ∀ a ∈ J, h.rep a x = x}
  add_mem' := by
    intro x y hx hy a ha
    rw [map_add,hx a ha,hy a ha]
  zero_mem' := fun _ _ => map_zero _
  smul_mem' := by
    intro c x hx a ha
    rw [map_smul,hx a ha]

theorem fixedLift (h : Automorphic rat f N) (J : Subgroup A)
    (hc : IsCompact (J : Set A)) (x : h.Space) (hx : x ∈ h.fixedSubspace J) :
    ∃ y ∈ cyclic f, (∀ a ∈ J, rightReg A a y = y) ∧ N.mkQ y = x.val := by
  classical
  obtain ⟨g,hg,eg⟩ := (show x.val ∈ (cyclic f).map N.mkQ from x.property)
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp hc
  have lc : IsLocallyConstant (fun a : J => rightReg A a.val g) :=
    (h.2.2.2.2.1 g hg).1.comp_continuous continuous_subtype_val
  let R := lc.range_finite.toFinset
  have mem (y) : y ∈ R ↔ ∃ a : J, rightReg A a.val g = y := Set.Finite.mem_toFinset _
  have hn : R.Nonempty := ⟨_,(mem _).mpr ⟨1,rfl⟩⟩
  have perm (a : A) (ha : a ∈ J) (y) (hy : y ∈ R) : rightReg A a y ∈ R := by
    obtain ⟨b,rfl⟩ := (mem y).mp hy
    exact (mem _).mpr ⟨⟨a*b.val,J.mul_mem ha b.property⟩,by
      change rightReg A (a*b.val) g = _
      rw [map_mul]; rfl⟩
  let v : (A → ℂ) ⧸ N := x.val
  have same (y) (hy : y ∈ R) : N.mkQ y = v := by
    obtain ⟨a,rfl⟩ := (mem y).mp hy
    change h.relations.quotient a.val (N.mkQ g) = x.val
    rw [eg]
    exact congrArg Subtype.val (hx a.val a.property)
  refine ⟨(R.card : ℂ)⁻¹ • ∑ y ∈ R, y, ?_, ?_, ?_⟩
  · apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro y hy
    obtain ⟨a,rfl⟩ := (mem y).mp hy
    exact cyclic_shift _ hg
  · intro a ha
    rw [map_smul,map_sum]
    congr 1
    exact Finset.sum_nbij' (rightReg A a) (rightReg A a⁻¹) (perm a ha)
      (perm _ (J.inv_mem ha)) (fun y _ => by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one];rfl)
      (fun y _ => by rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one];rfl)
      (fun _ _ => rfl)
  · rw [map_smul,map_sum,Finset.sum_congr rfl same]
    change (R.card : ℂ)⁻¹ • (∑ _y ∈ R, v) = v
    rw [Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.card_pos.ne') _

theorem admissible (h : Automorphic rat f N) (J : Subgroup A)
    (ho : IsOpen (J : Set A)) (hc : IsCompact (J : Set A)) :
    FiniteDimensional ℂ (h.fixedSubspace J) := by
  obtain ⟨Y,fd,adm⟩ := h.2.2.2.2.2 J ho
  let _ : FiniteDimensional ℂ Y := fd
  let i := h.orbit.toSubmodule.subtype.comp (h.fixedSubspace J).subtype
  have inc (x) : i x ∈ Y.map N.mkQ := by
    obtain ⟨y,hy,fy,ey⟩ := h.fixedLift J hc x.val x.property
    exact ⟨y,adm y hy fy,ey⟩
  exact FiniteDimensional.of_injective (i.codRestrict (Y.map N.mkQ) inc)
    (by
      intro x y e
      have z := congrArg (fun z : ↥(Y.map N.mkQ) => z.val) e
      exact Subtype.ext (Subtype.ext z))
#print axioms fixedLift
#print axioms admissible
end
end LiuGlobalTransfer.Form.Automorphic
