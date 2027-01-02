import Conjectures.LanglandsBridges.Assembly.LiuV4.RepHecke
namespace LiuGlobalTransfer.Form.Automorphic
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
variable {A : Type} [Group A] [TopologicalSpace A] {r : A → Prop}
  {f : A → ℂ} {N : Submodule ℂ (A → ℂ)}

theorem class_fixed (h : Automorphic r f N) (a : A) (x : h.Space) (y : A → ℂ)
    (hy : N.mkQ y = x.val) :
    rightReg A a y - y ∈ N ↔ h.rep a x = x := by
  rw [← Submodule.Quotient.mk_eq_zero N,Subtype.ext_iff]
  change N.mkQ (rightReg A a y - y) = 0 ↔ h.relations.quotient a x.val = x.val
  rw [map_sub,sub_eq_zero,← hy]
  rfl

theorem class_sum (h : Automorphic r f N) {I : Type} (loc : I → A) (R : Finset I)
    (c : ℂ) (x : h.Space) (y : A → ℂ) (hy : N.mkQ y = x.val) :
    (∑ b ∈ R, rightReg A (loc b) y) - c • y ∈ N ↔
    (∑ b ∈ R, h.rep (loc b) x) = c • x := by
  rw [← Submodule.Quotient.mk_eq_zero N,Subtype.ext_iff]
  change N.mkQ ((∑ b ∈ R, rightReg A (loc b) y) - c • y) = 0 ↔
    h.orbit.toSubmodule.subtype (∑ b ∈ R, h.rep (loc b) x) = h.orbit.toSubmodule.subtype (c • x)
  rw [map_sub,sub_eq_zero,map_sum,map_smul,map_sum,map_smul]
  change _ ↔ (∑ b ∈ R, h.relations.quotient (loc b) x.val) = c • x.val
  rw [← hy]
  rfl

theorem sourceFixed (h : Automorphic r f N) {I : Type} (loc : I → A) (K : Set I) :
    (∃ y ∈ cyclic f, y ∉ N ∧ ∀ b ∈ K, rightReg A (loc b) y - y ∈ N) ↔
    ∃ x : h.Space, x ≠ 0 ∧ ∀ b ∈ K, h.rep (loc b) x = x := by
  constructor
  · rintro ⟨y,hy,yn,fix⟩
    let x : h.Space := ⟨N.mkQ y,y,hy,rfl⟩
    refine ⟨x,?_,fun b hb => (h.class_fixed _ x y rfl).mp (fix b hb)⟩
    intro e
    exact yn ((Submodule.Quotient.mk_eq_zero N).mp (show N.mkQ y = 0 from congrArg Subtype.val e))
  · rintro ⟨x,hx,fx⟩
    obtain ⟨y,hy,ey⟩ := (show x.val ∈ (cyclic f).map N.mkQ from x.property)
    exact ⟨y,hy,fun yn => hx (Subtype.ext (ey.symm.trans ((Submodule.Quotient.mk_eq_zero N).mpr yn))),
      fun b hb => (h.class_fixed _ x y ey).mpr (fx b hb)⟩

theorem sourceEigen (h : Automorphic r f N) {I : Type} (loc : I → A) (K : Set I)
    (R : Finset I) (c : ℂ) :
    (∀ y ∈ cyclic f, (∀ b ∈ K, rightReg A (loc b) y - y ∈ N) →
      (∑ b ∈ R, rightReg A (loc b) y) - c • y ∈ N) ↔
    ∀ x : h.Space, (∀ b ∈ K, h.rep (loc b) x = x) →
      (∑ b ∈ R, h.rep (loc b) x) = c • x := by
  constructor
  · intro op x fix
    obtain ⟨y,hy,ey⟩ := (show x.val ∈ (cyclic f).map N.mkQ from x.property)
    exact (h.class_sum loc R c x y ey).mp (op y hy fun b hb =>
      (h.class_fixed _ x y ey).mpr (fix b hb))
  · intro op y hy fix
    let x : h.Space := ⟨N.mkQ y,y,hy,rfl⟩
    exact (h.class_sum loc R c x y rfl).mpr (op x fun b hb =>
      (h.class_fixed _ x y rfl).mp (fix b hb))
#print axioms sourceFixed
#print axioms sourceEigen
end
end LiuGlobalTransfer.Form.Automorphic
