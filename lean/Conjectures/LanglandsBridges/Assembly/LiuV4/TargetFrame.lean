import Conjectures.LanglandsBridges.Assembly.LiuV4.TargetRootAction
namespace LiuGlobalTransfer.Target
open RPar RPar.Roots TcV
set_option maxHeartbeats 8000000
variable {n r : ℕ} {F B : Type} [Field F] [Field B] [Algebra F B] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ} {w u : Fin n → X r} {D : Finset (X r × X r)}
    {h : X r} {σ τ : (B ≃ₐ[F] B) →* Equiv.Perm (Fin n)}
theorem frame [Algebra.IsAlgebraic F B] (H : Shape G w D) (hi : Integral G)
    (hu : Span u) (pres : Pres σ τ w u)
    (hp : ∀ g,∀ x ∈ G,∃ y ∈ G,∀ i j,y.val (σ g i) (σ g j) = x.val i j)
    (fix : ∀ g i, degree w h (σ g i) = degree w h i)
    (faith : ∀ g, (∀ i, w (σ g i)=w i) → σ g=1)
    (op : IsOpen (σ.ker : Set (B ≃ₐ[F] B))) :
    ∃ β : (B ≃ₐ[F] B) →* Autom r, Acts σ β w D h ∧ Frame σ (pts G) (degree w h) := by
  have hw : Span w := H.2.2.2.1
  obtain ⟨α,wt,_⟩ := TcV.action hw hu pres
  have flip : Pres τ σ u w := by
    intro g i j
    rw [pair_comm,pair_comm (u i)]
    exact pres g j i
  obtain ⟨β,_,bp⟩ := TcV.action hu hw flip
  have deg (g) (b) (i) : degree w (β g b) (σ g i) = degree w b i := by
    unfold degree
    rw [pair_comm,pair_comm (w i)]
    exact bp g b i
  have act := dominance H hp β deg fix
  have fh (g) : β g h = h := by
    apply hw.sep
    intro j
    obtain ⟨i,rfl⟩ := (σ g).surjective j
    rw [pair_comm,pair_comm h]
    exact (deg g h i).trans (fix g i).symm
  have ker (g) : σ g = 1 ↔ α g = 1 := by
    constructor
    · intro e
      apply LinearEquiv.ext
      intro x
      obtain ⟨a,rfl⟩ := hw.sum x
      change α g (each w a) = each w a
      simp only [each,map_sum,map_zsmul,wt,e,Equiv.Perm.one_apply]
    · intro e
      apply faith
      intro i
      rw [← wt,e]
      rfl
  have o : IsOpen (α.ker : Set (B ≃ₐ[F] B)) := by
    convert op using 1
    exact Set.ext fun g => (ker g).symm
  exact ⟨β,act,buildFrame H hi act fh (α:=α) o ker hp⟩
#print axioms frame
end LiuGlobalTransfer.Target
