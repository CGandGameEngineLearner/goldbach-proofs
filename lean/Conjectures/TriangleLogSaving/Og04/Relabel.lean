import Conjectures.TriangleLogSaving.Og04.Witness

open Finset BalancedCuts PhaseRows
open TapeRigidity (pts)

namespace OGWitness.JD04

/-- Relabel the support of the three-point tests explicitly, so the atom
formulas hold on the entire domain of each transported signal. -/
private lemma lift_pair {f : ℕ → ℕ} (hQ : pts.image f = rowset)
    (hf : Set.InjOn f (↑pts : Set ℕ)) {w v : Signal} (ht : TestPair pts w v) :
    ∃ W V : Signal, TestPair rowset W V ∧
      (∀ i ∈ pts, W (f i) = w i) ∧ (∀ i ∈ pts, V (f i) = v i) := by
  rcases ht with ⟨hw,hv⟩ | ⟨x,hx,y,hy,z,hz,xy,xz,yz,rfl,rfl⟩
  · let g := Function.invFunOn f (↑pts : Set ℕ)
    have hg : ∀ i ∈ pts, g (f i) = i := fun _ hi => hf.leftInvOn_invFunOn hi
    have sub (p : ℕ) (hp : p ∈ rowset) : g p ∈ pts := by
      rw [← hQ] at hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact Function.invFunOn_apply_mem (f := f) (s := (↑pts : Set ℕ)) hi
    exact ⟨w ∘ g, v ∘ g, .inl ⟨fun p hp => hw _ (sub p hp), fun p hp => hv _ (sub p hp)⟩,
      fun i hi => congrArg w (hg i hi), fun i hi => congrArg v (hg i hi)⟩
  · have mem (i : ℕ) (hi : i ∈ pts) : f i ∈ rowset := hQ ▸ mem_image_of_mem f hi
    have eq (c : ℝ) (i : ℕ) (hi : i ∈ pts) :
        atom (f x) (f y) (f z) c (f i) = atom x y z c i := by
      simp only [atom, hf.eq_iff hi hx, hf.eq_iff hi hy, hf.eq_iff hi hz]
    exact ⟨atom (f x) (f y) (f z) 1, atom (f x) (f y) (f z) 2,
      .inr ⟨f x,mem x hx,f y,mem y hy,f z,mem z hz,
      fun e => xy (hf hx hy e), fun e => xz (hf hx hz e), fun e => yz (hf hy hz e),
      rfl,rfl⟩, eq 1, eq 2⟩

lemma indexed {f : ℕ → ℕ} {M : Family} (hQ : pts.image f = rowset)
    (hf : Set.InjOn f (↑pts : Set ℕ)) (hr : Actual rowset M) :
    Indexed M (JEight.stand f) := by
  let g := Function.invFunOn f (↑pts : Set ℕ)
  have hg : ∀ i ∈ pts, g (f i) = i := fun _ hi => hf.leftInvOn_invFunOn hi
  have transfer (s : Block) (hs : s ∈ M) (w W : Signal) (hw : ∀ i ∈ pts, W (f i) = w i) :
      read rowset (JRSeven.cut s) W ^ 2 = read pts (JEight.stand f s) w ^ 2 := by
    have e : read rowset (JRSeven.cut s) W = read rowset (JRSeven.cut s) (w ∘ g) := by
      unfold BalancedCuts.read
      apply sum_congr rfl
      intro p hp
      rw [← hQ] at hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      rw [Function.comp_apply, hg i hi, hw i hi]
    have sub : JEight.stand f s ⊆ pts := (JEight.canonicalNorm f M s hs).1
    rw [e]
    refine (JEight.signed_eq hQ hf hg w s).trans ?_
    rw [read_eq,sum_ite_mem,inter_eq_right.mpr sub]
    rfl
  intro E hE w v ht he i hi
  obtain ⟨W,V,hWV,hw,hv⟩ := lift_pair hQ hf ht
  rw [← hw i hi, ← hv i hi]
  refine hr E hE W V hWV ?_ (f i) (hQ ▸ mem_image_of_mem f hi)
  intro s hs
  have sm := (mem_erase.mp hs).2
  exact (transfer s sm w W hw).trans ((he s hs).trans (transfer s sm v V hv).symm)

end OGWitness.JD04
