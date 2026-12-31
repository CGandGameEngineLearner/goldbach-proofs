import Conjectures.LanglandsBridges.Assembly.Core.BorelInverse
import Conjectures.LanglandsBridges.Assembly.Core.Levi
noncomputable section
namespace LiuAssembly
variable {I J V : Type} [AddCommGroup V] [Module ℂ V]
    {H : I → Module.End ℂ V} {c : I → ℂ} {B : Submodule ℂ V}

theorem BoundaryCriterion.pullTests (f : J → I)
    (h : BoundaryCriterion (H ∘ f) (c ∘ f) B) : BoundaryCriterion H c B := by
  have action (w : List J) (y : V) :
      wordAction H (w.map f) y = wordAction (H ∘ f) w y := by
    induction w with
    | nil => rfl
    | cons i w ih => exact congrArg (H (f i)) ih
  have value (w : List J) : wordValue c (w.map f) = wordValue (c ∘ f) w := by
    simp [wordValue]
  rcases h with ⟨n,w,a,ha,hc⟩ | ⟨E,Λ,Y,fE,cE,tE,rE,sE,gL,tL,ι,n,U,F,T,hu,su,ht,detect⟩
  · left
    refine ⟨n,fun i => (w i).map f,a,?_,?_⟩
    · simpa only [action] using (show ∀ y ∈ B,
        (∑ j, a j • wordAction (H ∘ f) (w j) y) = 0 from ha)
    · simpa only [value] using hc
  right
  let T' (v : Y) (i : ℕ) : HeckeTest I :=
    ⟨(T v i).n,fun j => ((T v i).word j).map f,(T v i).weight⟩
  refine ⟨E,Λ,Y,fE,cE,tE,rE,sE,gL,tL,ι,n,U,F,T',hu,su,?_,?_⟩
  · simpa only [T',HeckeTest.eval,value] using ht
  intro y hy hn he
  obtain ⟨a,ha⟩ := he
  obtain ⟨A,S,ℓ,hA,sa,hl,hd,hne,hℓ⟩ :=
    detect y hy hn ⟨a ∘ f, fun j => ha (f j)⟩
  refine ⟨A,S,ℓ,hA,sa,hl,hd,hne,?_⟩
  simpa only [T',HeckeTest.op,action] using hℓ

variable {P : Type} (G : P → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [Fact (∀ i, IsOpen (K i : Set (G i)))]
    (hK : ∀ i, IsCompact (K i : Set (G i))) (U : Set P)
    (X : P → Type) [∀ i, CommGroup (X i)]
    (T : ∀ v : U, BorelData (K v.val) (X v.val))

theorem satake_inversion (v : U) (h : (T v).HalfModulus) (a : G v.val)
    (t : X v.val →* ℂˣ) :
    satakeValue G K hK U X T v.val a⁻¹ t =
    satakeValue G K hK U X T v.val a t⁻¹ := by
  rw [satakeValue_good G K hK U X T v,satakeValue_good G K hK U X T v]
  exact (T v).inverse (fun _ => small _
    ((Fact.out : ∀ i, IsOpen (K i : Set (G i))) v.val) (hK v.val)) h t a
end LiuAssembly
#print axioms LiuAssembly.BoundaryCriterion.pullTests
#print axioms LiuAssembly.satake_inversion
