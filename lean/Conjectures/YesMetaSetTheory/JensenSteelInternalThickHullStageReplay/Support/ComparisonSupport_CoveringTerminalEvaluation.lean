import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch

/-! # 终端比较的实际名字关系

在可分离的目标载体中，用同一个 Skolem 求值公式测试两个名字的值是否
互为成员。比较图逐点固定名字，并把原求值送到这张图所读取的值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 允许源枚举重复取值。目标求值由公式读取，可以在包含比较末端的传递
    载体中解释。把两次求值同一个成员测试合并成实际二元关系。 -/
theoremₛ js_cover_terminal_name_relation_l
    {ω S H Y R d j A f : M.Domain} (hω : M.IsOmega ω)
    (trans : M.TransitiveSet Y) (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y R) (hA : M.mem A Y) (inside : M.MemberSubset H Y)
    {ne : Nonempty {z // M.mem z Y}} {p : Nat}
    (evaluation : BinarySchema p) (ρ : Env (rt_model_l Y ne) p)
    (present : Fn0_d A S f) (comparison : Fn0_d S H j)
    (fixed : ∀ a, M.mem a A → Rd_entry_d a a j)
    (preserves : ∀ x y u v, Rd_entry_d x u j → Rd_entry_d y v j →
      (M.mem x y ↔ M.mem u v))
    (transport : ∀ (a u : (rt_model_l Y ne).Domain) x, Rd_entry_d a.val a.val j →
      Rd_entry_d a.val x f → Rd_entry_d x u.val j → evaluation.denote ρ a u)
    (single : ∀ (a u v : (rt_model_l Y ne).Domain), evaluation.denote ρ a u →
      evaluation.denote ρ a v → u = v) :
    ∃ Q, M.mem Q Y ∧ M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) Q A ∧
      ∀ a b x y, Rd_entry_d a x f → Rd_entry_d b y f → (Rd_entry_d a b Q ↔ M.mem x y) := by
  let N := rt_model_l Y ne
  let left : Fin (p + 2) → Fin (p + 4) :=
    Fin.cases 1 (Fin.cases 3 (fun i => i.succ.succ.succ.succ))
  let right : Fin (p + 2) → Fin (p + 4) :=
    Fin.cases 0 (Fin.cases 2 (fun i => i.succ.succ.succ.succ))
  let ψ : BinarySchema p := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]]
      .existsE (.existsE (.conj (evaluation.code.erase.rename left)
        (.conj (evaluation.code.erase.rename right) (.mem (.bound 1) .newest)))) }
  have readLeft (a b u v : N.Domain) :
      Formula.satisfies ((((ρ.push a).push b).push u).push v) (evaluation.code.erase.rename left) ↔
        evaluation.denote ρ a u := by
    apply Iff.trans _ (BinarySchema.denote_iff evaluation ρ a u).symm
    exact (Formula.satisfies_rename ..).trans (Formula.closed_env_l evaluation.code.erase evaluation.code.closed
      (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))
  have readRight (a b u v : N.Domain) :
      Formula.satisfies ((((ρ.push a).push b).push u).push v) (evaluation.code.erase.rename right) ↔
        evaluation.denote ρ b v := by
    apply Iff.trans _ (BinarySchema.denote_iff evaluation ρ b v).symm
    exact (Formula.satisfies_rename ..).trans (Formula.closed_env_l evaluation.code.erase evaluation.code.closed
      (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))
  have sat (a b : N.Domain) : ψ.denote ρ a b ↔ ∃ u v : N.Domain,
      evaluation.denote ρ a u ∧ evaluation.denote ρ b v ∧ N.mem u v := by
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      readLeft, readRight, Formula.satisfies_mem_iff]; rfl
  obtain_dep ⟨Q, hQ, relation, entries⟩ := sc_relation_relative_l Z hω trans owner theory ne ψ ρ hA
  refine ⟨Q, hQ, relation, fun a b x y ax by₀ => ?_⟩
  have ha := (present.bound_l ax).1
  have hb := (present.bound_l by₀).1
  let a' : N.Domain := ⟨a, trans A hA a ha⟩
  let b' : N.Domain := ⟨b, trans A hA b hb⟩
  obtain_dep ⟨u, hu, xu⟩ := comparison.2.1 x (present.bound_l ax).2
  obtain_dep ⟨v, hv, yv⟩ := comparison.2.1 y (present.bound_l by₀).2
  let u' : N.Domain := ⟨u, inside u hu⟩
  let v' : N.Domain := ⟨v, inside v hv⟩
  have au := transport a' u' x (fixed a ha) ax xu
  have bv := transport b' v' y (fixed b hb) by₀ yv
  have edge : Rd_entry_d a b Q ↔ ψ.denote ρ a' b' :=
    (entries a' b').trans ⟨fun h => h.2.2, fun h => ⟨ha, hb, h⟩⟩
  apply edge.trans ((sat a' b').trans ?_)
  constructor
  · rintro ⟨r, s, ar, bs, rs⟩
    have ur := single a' r u' ar au
    have vs := single b' s v' bs bv
    have memberEq : N.mem r s = N.mem u' v' := by rw [ur, vs]
    have targetMember : N.mem u' v' := Eq.mp memberEq rs
    exact (preserves x y u v xu yv).mpr targetMember
  · intro xy
    exact ⟨u', v', au, bv, (preserves x y u v xu yv).mp xy⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
