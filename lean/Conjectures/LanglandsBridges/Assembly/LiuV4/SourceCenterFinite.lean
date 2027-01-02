import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceCenterCharacter
namespace LiuGlobalTransfer.Form.Automorphic
open scoped Classical
set_option maxHeartbeats 6000000
variable {A : Type} [Group A] [TopologicalSpace A] {rat : A → Prop}
  {f : A → ℂ} {N : Submodule ℂ (A → ℂ)}
theorem finiteOnCompact (χ : Subgroup.center A →* ℂˣ) (lc : IsLocallyConstant χ)
    (K : Set (Subgroup.center A)) (ck : IsCompact K) : (χ '' K).Finite := by
  let U := fun z : Subgroup.center A => χ ⁻¹' {χ z}
  obtain ⟨s,hs⟩ := ck.elim_finite_subcover U (fun z => (IsLocallyConstant.iff_isOpen_fiber.mp lc) _)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,rfl⟩)
  apply (s.finite_toSet.image χ).subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨h,eq⟩ := Set.mem_iUnion.mp hy
  exact ⟨y,h,Eq.symm (show χ x = χ y from eq)⟩

theorem centerDichotomy (h : Automorphic rat f N) (hn : N = ⊥) :
    (∃ m : ℕ, 0 < m ∧ ∀ a : A, (∀ b : A, Commute a b) → rightReg A (a^m) f = f) ∨
    (∃ χ : Subgroup.center A →* ℂˣ, IsLocallyConstant χ ∧
      (∀ a : Subgroup.center A, rat a.val → χ a = 1) ∧
      (∀ a : Subgroup.center A, rightReg A a.val f = (χ a).val • f) ∧
      (Set.range χ).Infinite) := by
  classical
  obtain ⟨χ,lc,rt,_,act⟩ := h.centralCharacter
  have eq (a : Subgroup.center A) : rightReg A a.val f = (χ a).val • f :=
    by have e := act a; rw [hn,Submodule.mem_bot] at e; exact sub_eq_zero.mp e
  by_cases fin : (Set.range χ).Finite
  · let _ : Finite χ.range := fin
    refine .inl ⟨Nat.card χ.range,Nat.card_pos,?_⟩
    intro a ha
    let z : Subgroup.center A := ⟨a,Subgroup.mem_center_iff.mpr (fun b => (ha b).symm.eq)⟩
    let b : χ.range := ⟨χ z,⟨z,rfl⟩⟩
    have pow : χ (z ^ Nat.card χ.range) = 1 := by
      rw [map_pow]
      exact congrArg Subtype.val (show b ^ Nat.card χ.range = 1 from pow_card_eq_one')
    have e := eq (z ^ Nat.card χ.range)
    rw [pow,Units.val_one,one_smul,Subgroup.coe_pow] at e
    exact e
  exact .inr ⟨χ,lc,rt,eq,fin⟩

theorem compactCenterPower (h : Automorphic rat f N) (hn : N = ⊥)
    (K : Set (Subgroup.center A)) (ck : IsCompact K)
    (cover : ∀ a : Subgroup.center A, ∃ b c : Subgroup.center A, rat b.val ∧ c ∈ K ∧ a = b*c) :
    ∃ m : ℕ, 0 < m ∧ ∀ a : A, (∀ b : A, Commute a b) → rightReg A (a^m) f = f := by
  rcases h.centerDichotomy hn with done|⟨χ,lc,rt,_,inf⟩
  · exact done
  exfalso
  apply inf
  apply (finiteOnCompact χ lc K ck).subset
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,c,hb,hc,rfl⟩ := cover a
  exact ⟨c,hc,by rw [map_mul,rt b hb,one_mul]⟩
#print axioms centerDichotomy
#print axioms compactCenterPower
end LiuGlobalTransfer.Form.Automorphic
