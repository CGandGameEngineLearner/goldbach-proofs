import Conjectures.LanglandsBridges.Assembly.Core.RootRatio
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace LiuRoot
variable {Y Z X : Scheme.{0}} {I : Type}

theorem comp_restrict {A B : Y.Opens} (h : A ≤ B) (c : Γ(Y, ⊤)) :
    restr (Y := Y) h (atOpen B c) = atOpen A c := by
  let l := homOfLE (show B ≤ ⊤ from le_top)
  have e := Y.presheaf.map_comp l.op (homOfLE h).op
  exact congrArg (fun f : Γ(Y, ⊤) ⟶ Γ(Y, A) => f c) e.symm

theorem scale {V : I → Y.Opens} {d : ∀ i j, Γ(Y, V i ⊓ V j)}
    {v : ∀ i, Γ(Y, V i)} (h : Compatible V d v) (c : Γ(Y, ⊤)) :
    Compatible V d (fun i => atOpen (V i) c * v i) := by
  intro i j
  rw [map_mul,map_mul,comp_restrict,comp_restrict,h i j,mul_left_comm]

theorem pull_frame {V : I → Y.Opens} {d : ∀ i j, Γ(Y, V i ⊓ V j)}
    {v : ∀ i, Γ(Y, V i)} (h : Compatible V d v) (t : Z ⟶ Y) :
    Compatible (fun i => t ⁻¹ᵁ V i) (fun i j => t.app (V i ⊓ V j) (d i j))
      (fun i => t.app _ (v i)) := by
  intro i j
  have e := congrArg (t.app (V i ⊓ V j)).hom (h i j)
  rw [map_mul] at e
  exact (natural t (show V i ⊓ V j ≤ V i from inf_le_left) _).trans
    (e.trans (congrArg (t.app _ (d i j) * ·)
      (natural t (show V i ⊓ V j ≤ V j from inf_le_right) _).symm))

theorem cov {V : I → Y.Opens} (h : iSup V = ⊤) (t : Z ⟶ Y) :
    (⨆ i, t ⁻¹ᵁ V i) = ⊤ := by rw [← Scheme.Hom.preimage_iSup,h,Scheme.Hom.preimage_top]

variable {U : I → X.Opens} (D : Square U)
def TrivialFrame (p : Y ⟶ X) : Prop :=
  ∃ v : ∀ i, Γ(Y, p ⁻¹ᵁ U i), (∀ i, IsUnit (v i)) ∧
    Compatible (fun i => p ⁻¹ᵁ U i) (fun i j => p.app (U i ⊓ U j) (D.d i j)) v

theorem fiber_root (p : Y ⟶ X) (t : Z ⟶ Y)
    (rigid : Function.Bijective t.appTop.hom)
    (frame : TrivialFrame D p)
    (z : Root D (t ≫ p)) :
    ∃ x : Root D p, Over x t z := by
  obtain ⟨v,hv,h⟩ := frame
  let V (i : I) := p ⁻¹ᵁ U i
  let d (i j : I) := p.app (U i ⊓ U j) (D.d i j)
  have hV := cov D.cover p
  obtain ⟨c,hc⟩ := ratio _ (cov hV t) _ _ z.x
    (fun i => IsUnit.map (t.app (V i)).hom (hv i)) (pull_frame h t) z.glue
  obtain ⟨a,ha⟩ := rigid.2 c
  let w (i : I) := atOpen (V i) a * v i
  have hw (i) : (t.app (V i)).hom (w i) = z.x i := by
    unfold w
    rw [map_mul,← pull_const]
    change atOpen (t ⁻¹ᵁ V i) (t.appTop.hom a) * _ = _
    rw [ha]
    exact hc i
  have h2 : Compatible V (fun i j => d i j ^ 2) (fun i => v i ^ 2) := by
    intro i j
    rw [map_pow,map_pow,h i j]
    exact mul_pow (d i j) (restr (Y := Y) (show V i ⊓ V j ≤ V j from inf_le_right) (v j)) 2
  have h3 : Compatible V (fun i j => d i j ^ 2) (fun i => p.app (U i) (D.a i)) := by
    have he := pull_frame (V := U) (d := fun i j => D.d i j ^ 2) (v := D.a)
      (fun i j => (D.transition i j).2) p
    simp only [map_pow] at he
    exact he
  obtain ⟨r,hr⟩ := ratio V hV _ _ _ (fun i => (hv i).pow 2) h2 h3
  have e : a^2 = r := by
    apply rigid.1
    apply TopCat.Sheaf.eq_of_locally_eq' Z.sheaf _ ⊤ (fun i => homOfLE le_top)
      (cov hV t).ge
    intro i
    change atOpen (t ⁻¹ᵁ V i) _ = atOpen (t ⁻¹ᵁ V i) _
    rw [pull_const,pull_const]
    apply ((hv i).map (t.app (V i)).hom |>.pow 2).mul_right_cancel
    have hsq : (t.app (V i)).hom (atOpen (V i) a ^ 2 * v i ^ 2) =
        (t.app (V i)).hom (p.app (U i) (D.a i)) := by
      rw [← mul_pow,map_pow,hw]
      exact z.sq i
    rw [map_mul] at hsq
    simp only [map_pow] at hsq ⊢
    have htr := congrArg (t.app (V i)).hom (hr i)
    rw [map_mul,map_pow] at htr
    exact hsq.trans htr.symm
  refine ⟨⟨w,?_,scale h a⟩,rfl,fun i => heq_of_eq (hw i)⟩
  intro i
  unfold w
  rw [mul_pow,← map_pow,e]
  exact hr i
end LiuRoot
#print axioms LiuRoot.fiber_root
