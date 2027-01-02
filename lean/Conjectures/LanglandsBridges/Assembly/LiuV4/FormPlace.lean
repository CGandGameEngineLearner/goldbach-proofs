import Conjectures.LanglandsBridges.Assembly.LiuV4.FormIntegral
namespace LiuGlobalTransfer.Form
open TMA EnvB Extension
set_option maxHeartbeats 6000000
variable {F E I J N : Type} [Field F] [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
  [TopologicalSpace E] [T2Space E] [IsTopologicalDivisionRing E]
  {σ : G F →* Equiv.Perm J} {d : G F → U J (B F)}
  {H : Subgroup (U I (B F))} {Q : Subgroup (U J (B F))} {c : N → M J (B F)}
  {S : Set (MvPolynomial (ICv.Z J) ℤ)}
theorem atPlace (p : ℕ) [Fact p.Prime] [CharP F p] (ho : IsOpen (σ.ker : Set (G F)))
    (hH : ClosedModel H) (hQ : ClosedModel Q) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hc : Frame Q d σ c) (t : H ≃* Q) (f : Code I J (B F)) (b : Code J I (B F))
    (hf : Realizes f t) (hb : Realizes b t.symm)
    (sf : SeparableCode F f) (sb : SeparableCode F b)
    (hs : ∀ g : G F, Lifts t g.toRingHom (σ g) (d g))
    (e : B F →+* E) (j : U J E) (hj : ICv.good S j) (D : Subgroup (U J E))
    (hd : Chart e S d σ j D) :
    ∃ u : localGroup e hH ≃ₜ* D,
      (∀ (x : H) (v : localGroup e hH), v.val = ICv.mp e x.val ↔
        (u v).val = j * ICv.mp e (t x).val * j⁻¹) ∧
      (∀ W : ValuationSubring E, Integral e W f → Integral e W b → intPair W j →
        ∀ x, intPair W x.val ↔ intPair W (u x).val) := by
  obtain ⟨A,ha⟩ := chartExists e hq d σ 1
  have hm (x) : x ∈ A ↔ ICv.good S x ∧ x.val ∈ Loc d σ e := by
    rw [ha]
    simp
  obtain ⟨w,fw,bw,nat⟩ := localEquiv p ho hH hQ hq hc t f b hf hb sf sb hs e A hm
  obtain ⟨z,hz⟩ := chartConj e hq j hj A D ha hd
  refine ⟨w.trans z,?_,?_⟩
  · intro x v
    change _ ↔ (z (w v)).val = _
    rw [hz,mul_left_inj,mul_right_inj]
    refine ⟨nat x v,fun h => ?_⟩
    have eq := bw (w v)
    rw [w.symm_apply_apply,h,baseMap e t.symm b hb (t x),t.symm_apply_apply] at eq
    exact Units.ext (Matrix.ext fun i j => congrFun eq (true,i,j))
  · intro W hi hi' hj' x
    change _ ↔ intPair W (z (w x)).val
    rw [hz,intConj W j _ hj']
    refine ⟨integralImage e W f hi _ _ (fw x),?_⟩
    have eq := bw (w x)
    rw [w.symm_apply_apply] at eq
    exact integralImage e W b hi' _ _ eq
#print axioms atPlace
end LiuGlobalTransfer.Form
