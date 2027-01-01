import Conjectures.LanglandsBridges.Assembly.Core.SourceExpansion
import Conjectures.LanglandsBridges.Assembly.Core.LocalFamily
import Conjectures.LanglandsBridges.Assembly.Core.InputPlaces
open LiuAssembly DanusWeil.Places
namespace LiuSynthesis
variable {I X A C M H : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup C] [Module ℂ C] [Group M]
  {G : I → Type} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)} [DecidableEq I]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  {τ : Representation ℂ (Adeles G K) A}
  {P : Subgroup (Adeles G K)} {m : P →* M} {σ : Representation ℂ M C}

def SourceClass (π : Representation ℂ (Adeles G K) X)
    (hk : ∀ i, IsCompact (K i : Set (G i))) (v : I) (test : G v → H → ℂ) (g : H) : Prop :=
  ∀ x, (∀ k ∈ K v, π (RestrictedProduct.mulSingle K v k) x = x) →
    ∀ a, ∑ j, π (RestrictedProduct.mulSingle K v ((cells G K hk v a).b j)) x = test a g • x

def Inducing.ConstantTransform (D : Inducing τ P m σ)
    (hk : ∀ i, IsCompact (K i : Set (G i))) {U : Set I} (v : U)
    (test : G v.val → H → ℂ) (g : H) : Prop :=
  ∀ a,
    let B := cells G K hk v.val a
    ∃ p : Fin B.n → P, (∀ j, (p j).val⁻¹ * RestrictedProduct.mulSingle K v.val (B.b j) ∈ level G K U) ∧
      ∀ u : C, (∀ r : P, r.val ∈ level G K U → σ (m r) u = u) →
        ∑ j, Complex.exp (D.height (p j)) • σ (m (p j)) u = test a g • u

theorem Inducing.compareSource (D : Inducing τ P m σ)
    (hk : ∀ i, IsCompact (K i : Set (G i))) {U : Set I} (v : U)
    {π : Representation ℂ (Adeles G K) X} {x : X} (hx : x ≠ 0)
    (fix : ∀ a ∈ level G K U, π a x = x) (matchπ : D.MatchesSource π U x)
    {test : G v.val → H → ℂ} {g t : H} (hclass : SourceClass π hk v.val test g)
    (tr : D.ConstantTransform hk v test t) :
    ∀ a, test a g = test a t := by
  intro a
  let B := cells G K hk v.val a
  obtain ⟨p,_,hp,act⟩ := matchπ v a B.n B.b B.reps
  obtain ⟨q,hq,ev⟩ := tr a
  apply smul_left_injective ℂ hx
  change test a g • x = test a t • x
  rw [← hclass x (fun k h => fix _ (fixedSingle G K U v k h)) a]
  apply act
  intro u hu
  refine Eq.trans ?_ (ev u hu)
  apply Finset.sum_congr rfl
  intro j _
  let r := (q j)⁻¹ * (p j)
  have hr : r.val ∈ level G K U := by
    simpa [B,r,mul_assoc] using (level G K U).mul_mem (hq j) ((level G K U).inv_mem (hp j))
  have hz := zeroHeight P _ D.closed (compactGoodLevel G K hk U) D.height D.cont D.add r hr
  have eq : p j = q j * r := by simp [r]
  rw [eq,D.add,hz,add_zero,map_mul,map_mul,mul_apply_eq_comp,hu _ hr]
end LiuSynthesis
#print axioms LiuSynthesis.Inducing.compareSource
