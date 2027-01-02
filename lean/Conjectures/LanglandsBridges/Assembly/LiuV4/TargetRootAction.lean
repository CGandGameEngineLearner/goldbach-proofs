import Conjectures.LanglandsBridges.Assembly.LiuV4.MeasuredTargets
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Roots
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4SeparableTorusRootExtraction
namespace LiuGlobalTransfer.Target
open RPar RPar.Roots TcV
set_option maxHeartbeats 8000000
variable {n r : ℕ} {F B : Type} [Field F] [Field B] [Algebra F B] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ} {w u : Fin n → X r} {D : Finset (X r × X r)}
    {h : X r} {σ τ : (B ≃ₐ[F] B) →* Equiv.Perm (Fin n)}
theorem dominance (H : Shape G w D)
    (perm : ∀ g,∀ x ∈ G,∃ y ∈ G,∀ i j,y.val (σ g i) (σ g j) = x.val i j)
    (β : (B ≃ₐ[F] B) →* Autom r)
    (deg : ∀ g b i, degree w (β g b) (σ g i) = degree w b i)
    (fix : ∀ g i, degree w h (σ g i) = degree w h i) : Acts σ β w D h := by
  refine ⟨deg,?_⟩
  intro b hb g d hd pos
  obtain ⟨⟨nz,y,hy⟩,_⟩ := (H.2.2.2.2.2.2 d.1 d.2).mp hd
  obtain ⟨i,j,ne,eq⟩ := pinEntry hy
  let s := σ g
  have hs : ∀ x ∈ G, ∃ z ∈ G, z.val = SatakeLeading.rot s x.val := by
    intro x hx
    obtain ⟨z,hz,t⟩ := perm g⁻¹ x hx
    refine ⟨z,hz,Matrix.ext fun l m => ?_⟩
    simpa only [s,map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply,SatakeLeading.rot,Matrix.of_apply] using t (σ g l) (σ g m)
  have act : SatakeData.WeylStep.Active G (s.symm i) (s.symm j) := by
    refine ⟨fun he => nz ?_,_,SatakeData.pin_rot_lie s hs hy,?_⟩
    · rw [← eq,s.symm.injective he,sub_self]
    · simpa only [SatakeLeading.rot,Matrix.of_apply,Equiv.apply_symm_apply] using ne
  obtain ⟨c,hc⟩ := SatakeData.WeylStep.active_root (w:=w) (D:=D) H act
  have test (a : X r) :
      pair d.1 (β g a) = pair (w (s.symm i) - w (s.symm j)) a := by
    rw [← eq,pair_sub,pair_sub]
    have z (k) : pair (w k) (β g a) = pair (w (s.symm k)) a := by
      simpa only [degree,s,Equiv.apply_symm_apply] using deg g a (s.symm k)
    rw [z,z]
  rw [test]
  apply hb _ hc
  rw [← eq,pair_sub] at pos
  have z (k) : pair (w k) h = pair (w (s.symm k)) h := by
    simpa only [degree,s,Equiv.apply_symm_apply] using fix g (s.symm k)
  change 0 < pair (w (s.symm i) - w (s.symm j)) h
  rw [pair_sub,← z,← z]
  exact pos
#print axioms dominance
end LiuGlobalTransfer.Target
