import Conjectures.LanglandsBridges.Assembly.Core.RootDescent
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace LiuRoot
variable {Y T : Scheme.{0}} {I : Type}

abbrev restr {Y : Scheme.{0}} {A B : Y.Opens} (h : A ≤ B) :=
  (Y.presheaf.map (homOfLE h).op).hom

abbrev atOpen (V : Y.Opens) := restr (Y := Y) (show V ≤ ⊤ from le_top)

theorem natural (f : T ⟶ Y) {A B : Y.Opens} (h : A ≤ B) (x : Γ(Y, B)) :
    restr (Y := T) (show f ⁻¹ᵁ A ≤ f ⁻¹ᵁ B from fun _ hx => h hx) (f.app B x) =
      f.app A (restr (Y := Y) h x) :=
  congrArg (fun l : Γ(Y, B) ⟶ Γ(T, f ⁻¹ᵁ A) => l x) (f.naturality (homOfLE h).op).symm

theorem pull_const (f : T ⟶ Y) (V : Y.Opens) (x : Γ(Y, ⊤)) :
    atOpen (f ⁻¹ᵁ V) (f.appTop x) = f.app V (atOpen V x) :=
  natural f (A := V) le_top x

def Compatible (U : I → Y.Opens) (d : ∀ i j, Γ(Y, U i ⊓ U j))
    (v : ∀ i, Γ(Y, U i)) : Prop :=
  ∀ i j, restr (Y := Y) (show U i ⊓ U j ≤ U i from inf_le_left) (v i) =
    d i j * restr (Y := Y) (show U i ⊓ U j ≤ U j from inf_le_right) (v j)

theorem ratio (U : I → Y.Opens) (hU : iSup U = ⊤)
    (d : ∀ i j, Γ(Y, U i ⊓ U j)) (v w : ∀ i, Γ(Y, U i))
    (hv : ∀ i, IsUnit (v i)) (h : Compatible U d v) (k : Compatible U d w) :
    ∃ c : Γ(Y, ⊤), ∀ i, atOpen (U i) c * v i = w i := by
  choose a ha using fun i => (hv i).exists_right_inv
  let z (i : I) := w i * a i
  have hz (i) : z i * v i = w i := by
    unfold z
    rw [mul_assoc,mul_comm (a i),ha,mul_one]
  have he : TopCat.Presheaf.IsCompatible Y.presheaf U z := by
    intro i j
    let l := restr (Y := Y) (show U i ⊓ U j ≤ U i from inf_le_left)
    let r := restr (Y := Y) (show U i ⊓ U j ≤ U j from inf_le_right)
    change l (z i) = r (z j)
    apply (IsUnit.map l (hv i)).mul_right_cancel
    rw [← map_mul,hz]
    change l (w i) = r (z j) * l (v i)
    have hl : l (v i) = d i j * r (v j) := h i j
    have hk : l (w i) = d i j * r (w j) := k i j
    rw [hl,hk,mul_left_comm (r (z j)),← map_mul,hz]
  obtain ⟨c,hc,_⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf U ⊤ (fun i => homOfLE le_top)
    hU.ge z he
  exact ⟨c,fun i => (congrArg (· * v i) (hc i)).trans (hz i)⟩
end LiuRoot
#print axioms LiuRoot.ratio
