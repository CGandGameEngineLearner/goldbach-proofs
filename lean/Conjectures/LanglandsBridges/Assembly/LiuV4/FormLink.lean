import Conjectures.LanglandsBridges.Assembly.LiuV4.FormAdeles
namespace LiuGlobalTransfer.Form
open TMA EnvB Extension Filter
open ResearchSupport.Defs.Ramanujan (Place)
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
variable {F : Type} [Field F] {m n : ℕ}
  {σ : G F →* Equiv.Perm (Fin n)}
  {H : Subgroup (U (Fin m) (B F))} {Q : Subgroup (U (Fin n) (B F))}
  {S : Set (MvPolynomial (ICv.Z (Fin n)) ℤ)}

def Link (H : Subgroup (U (Fin m) (B F))) (t : H ≃* Q)
    (V : Place F → ValuationSubring (B F)) (j : ∀ v, U (Fin n) (E (V v)))
    (D : ∀ v, Subgroup (U (Fin n) (E (V v)))) (K : ∀ v, Subgroup ↥(D v))
    (rat : Restricted (fun v => ↥(D v)) K → Prop) :=
    ∃ hH : ClosedModel H,
    let A := Original V hH
    let C := fun v => cut (A v) (O (V v))
    let X := Restricted (fun v => ↥(A v)) C
    let Y := Restricted (fun v => ↥(D v)) K
    ∃ (u : ∀ v, A v ≃ₜ* D v) (w : X ≃ₜ* Y),
      (∀ x v, w x v = u v (x v)) ∧
      (∀ᶠ v in cofinite, ∀ x, x ∈ C v ↔ u v x ∈ K v) ∧
      (∀ v (x : H) (a : A v), a.val = ICv.mp (coeV (V v)) x.val ↔
        (u v a).val = j v * ICv.mp (coeV (V v)) (t x).val * (j v)⁻¹) ∧
      ∀ x : X, (∃ a : H, (∀ i j, ∃ b : F, algebraMap F (B F) b = a.val.val i j) ∧
        ∀ v, (x v).val = ICv.mp (coeV (V v)) a.val) ↔
      rat (w x)

theorem link (p : ℕ) [Fact p.Prime] [CharP F p]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (ho : IsOpen (σ.ker : Set (G F))) (hH : ClosedModel H) (hQ : ClosedModel Q)
    (hq : ∀ x, x ∈ Q ↔ ICv.good S x) (st : stable Q σ)
    (t : H ≃* Q) (hf : SepPoly F t) (hb : SepPoly F t.symm)
    (d : G F → Q) (ld : IsLocallyConstant d) :
    let a := fun g => (d g).val
    let twist := fun (g : G F) (x : M (Fin n) (B F)) => (a g).val *
      (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (a g).inv
    (∀ g : G F, ∀ x : H, ∃ y : H, (∀ i j, y.val.val i j = g (x.val.val i j)) ∧
      (t y).val.val = twist g (t x).val.val) →
    (∀ g x, x ∈ Q → sep F x.val → sep F (twist g x.val)) →
    (∀ g k x, x ∈ Q → twist (g*k) x.val = twist g (twist k x.val)) →
    ∀ (V : Place F → ValuationSubring (B F)), (∀ v, (V v).comap (algebraMap F (B F)) = v.val) →
    ∀ (j : ∀ v, U (Fin n) (E (V v))) (D : ∀ v, Subgroup (U (Fin n) (E (V v)))) (K : ∀ v, Subgroup ↥(D v)),
    let desc := fun x => sep F x ∧ ∀ g, twist g x=x
    let loc := fun v => closure {x : M (Fin n) (E (V v)) | ∃ y, desc y ∧
      ∀ i k, x i k=coeV (V v) (y i k)}
    let rat := fun x : Restricted (fun v => ↥(D v)) K => ∃ y, desc y ∧ ∀ v,
      (x v).val.val = (j v).val * (Matrix.of fun i k => coeV (V v) (y i k)) * (j v).inv
    (∀ v, ICv.good S (j v)) →
    (∀ᶠ v in cofinite, ∀ i k, (j v).val i k ∈ O (V v) ∧ (j v).inv i k ∈ O (V v)) →
    (∀ v g, g ∈ D v ↔ ICv.good S g ∧ (j v).inv * g.val * (j v).val ∈ loc v) →
    (∀ v, ∀ g : D v, g ∈ K v ↔ ∀ i k, g.val.val i k ∈ O (V v) ∧ g.val.inv i k ∈ O (V v)) →
    Link H t V j D K rat := by
  intro a twist eq hs hm V hv j D K desc loc rat hj ij hd hk
  have ht : twist = fun g x => tw a σ g x := by
    funext g x
    unfold twist
    rw [map_inv]
    rfl
  rw [ht] at eq hs hm
  have des : desc = fixM a σ := by
    unfold desc
    rw [ht]
    rfl
  have hloc (v) : loc v = Loc a σ (coeV (V v)) := by
    unfold loc Loc source
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq,des]
    exact exists_congr fun y => and_congr_right fun _ => ⟨Matrix.ext,fun h i k => congrArg (fun z => z i k) h⟩
  have chart (v) : Chart (coeV (V v)) S a σ (j v) (D v) := by
    intro x
    rw [hd,hloc]
  have lev (v) (x : D v) : x ∈ K v ↔ intPair (O (V v)) x.val := by
    rw [hk]
    exact ⟨fun h => ⟨fun i k => (h i k).1,fun i k => (h i k).2⟩,fun h i k => ⟨h.1 i k,h.2 i k⟩⟩
  have hint := ij.mono (fun v h => show intPair (O (V v)) (j v) from
    ⟨fun i k => (h i k).1,fun i k => (h i k).2⟩)
  obtain ⟨u,w,hw,levels,nat,ratEq⟩ := adelicForms p ho hH hQ hq st t hf hb d ld hs hm eq V hv j hj hint D K chart lev
  refine ⟨hH,u,w,hw,levels,nat,?_⟩
  intro x
  unfold rat
  rw [des]
  exact ratEq x
#print axioms link
end LiuGlobalTransfer.Form
