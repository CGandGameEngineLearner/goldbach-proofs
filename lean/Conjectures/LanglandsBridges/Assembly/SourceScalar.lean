import Conjectures.LanglandsBridges.Assembly.Core.SourceClass
import Conjectures.LanglandsBridges.Assembly.LocalScalar

open LiuAssembly LiuSynthesis
namespace V1Assembly
set_option maxHeartbeats 3000000
variable {I A C M H : Type} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup C] [Module ℂ C] [Group M]
  {G : I → Type} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)} [DecidableEq I]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  {τ : Representation ℂ (Adeles G K) A}
  {P : Subgroup (Adeles G K)} {m : P →* M} {σ : Representation ℂ M C}

theorem sourceScalar (D : Inducing τ P m σ)
    (hk : ∀ i, IsCompact (K i : Set (G i))) {U : Set I} (v : U)
    (test : G v.val → H → ℂ) (g : H) (pk : LocalPK G K P U)
    (h : ∀ u : C, (∀ r : P, r.val ∈ level G K U → σ (m r) u = u) →
      LocalSatakeInput (G v.val) C (P.comap (RestrictedProduct.mulSingleMonoidHom K v.val))
        (K v.val) u (fun y => Complex.exp (D.height ⟨RestrictedProduct.mulSingle K v.val y.val,y.property⟩) •
          σ (m ⟨RestrictedProduct.mulSingle K v.val y.val,y.property⟩) u) (fun a => test a g)) :
    D.ConstantTransform hk v test g := by
  classical
  intro a
  let B := cells G K hk v.val a
  obtain ⟨p,_,hp⟩ := parabolicReps pk v B.b
  refine ⟨p,hp,?_⟩
  intro u hu
  let loc := RestrictedProduct.mulSingleMonoidHom K v.val
  obtain ⟨r,hr,ev⟩ := localSatakeScalar _ _ _ _ _ _ _ (h u hu)
    (pk v.val v.property) a B.n B.b B.reps
  let q : Fin B.n → P := fun j => ⟨loc (r j).val, (r j).property⟩
  refine Eq.trans ?_ ev
  apply Finset.sum_congr rfl
  intro j _
  have hq : (q j).val⁻¹ * RestrictedProduct.mulSingle K v.val (B.b j) ∈ level G K U := by
    have he := fixedSingle G K U v _ (hr j)
    change loc _ ∈ level G K U at he
    rw [map_mul,map_inv] at he
    exact he
  let t := (q j)⁻¹ * p j
  have ht : t.val ∈ level G K U := by
    simpa [t,mul_assoc] using (level G K U).mul_mem hq ((level G K U).inv_mem (hp j))
  have hz := zeroHeight P _ D.closed (compactGoodLevel G K hk U) D.height D.cont D.add t ht
  have eq : p j = q j * t := by simp [t]
  rw [eq,D.add,hz,add_zero,map_mul,map_mul,mul_apply_eq_comp,hu _ ht]
  rfl

#print axioms sourceScalar
end V1Assembly
