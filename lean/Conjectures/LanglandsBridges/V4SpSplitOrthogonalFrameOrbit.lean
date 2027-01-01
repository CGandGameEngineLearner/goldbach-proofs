import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Group
import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Sign
import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Orbit
import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Flags

theorem Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit : (by
  classical
  exact
    ∀ (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
      (m : ℕ) (last : Fin m) (c : F),
    let I := Fin m
    let J := I ⊕ I
    let H := (Matrix J J F)ˣ
    let L := (Matrix I I F)ˣ
    let X := Matrix J I F
    let Q := fun x : J → F => ∑ i : I, x (Sum.inl i) * x (Sum.inr i)
    let special := fun g : H =>
      (∀ x : J → F, Q (g.val.mulVec x) = Q x) ∧
      Even (Matrix.of fun i j : I => g.val (Sum.inr i) (Sum.inl j)).rank
    let upper := fun a : Matrix I I F =>
      (∀ i, a i i = 1) ∧ ∀ i j, j < i → a i j = 0
    let flag := fun g : H =>
      (∀ i j : I, g.val (Sum.inr i) (Sum.inl j) = 0) ∧
      upper (Matrix.of fun i j : I => g.val (Sum.inl i) (Sum.inl j))
    let Z : X := Matrix.of fun a j => Sum.elim
      (fun i => if i = j then 1 else 0)
      (fun i => if i = last ∧ j = last then c else 0) a
    let frames := {M : X | LinearIndependent F (fun i : I => fun a : J => M a i) ∧
      ∀ v : I → F, Q (M.mulVec v) = c * (v last)^2}
    2 ≤ m → (∀ i : I, i ≤ last) → c ≠ 0 →
    ∃ (G : Subgroup H) (N : Subgroup L) (U : Subgroup G) (p : U →* N),
      (∀ g : H, g ∈ G ↔ special g) ∧ IsClosed (G : Set H) ∧
      (∀ a : L, a ∈ N ↔ upper a.val) ∧ IsClosed (N : Set L) ∧
      (∀ g : G, g ∈ U ↔ flag g.val) ∧ IsClosed (U : Set G) ∧
      let z := fun y : N => Z * y.val.val
      Set.range (fun g : G => g.val.val * Z) = frames ∧ IsLocallyClosed frames ∧
      Continuous p ∧ Function.Surjective p ∧ Continuous z ∧ Function.Injective z ∧
      (∀ u : U, u.val.val.val * Z = z (p u)) ∧
      (∀ g : G, g.val.val * Z = Z ↔ ∃ u : U, u.val = g ∧ p u = 1)) := by
  classical
  intro F _ _ m last c I J H L X Q special upper flag Z frames hm hl hc
  obtain ⟨G,hg,hclosed⟩ := SFrame.groupExist F m
  obtain ⟨N,U,p,hN,hNc,hU,hUc,hp⟩ := SFrame.flags last c hm hl hc G hg
  refine ⟨G,N,U,p,hg,hclosed,hN,hNc,hU,hUc,?_,
    SFrame.localFrame last c,hp⟩
  ext M
  constructor
  · rintro ⟨g,rfl⟩
    exact SFrame.act_frame ((hg _).mp g.property).1 (SFrame.zframe last c)
  · intro hM
    obtain ⟨g,hi,he⟩ := SFrame.align last c M hM
    by_cases hh : Even (SFrame.C g).rank
    · exact ⟨⟨g,(hg g).mpr ⟨hi,hh⟩⟩,he⟩
    obtain ⟨s,hs,hr,hz⟩ := SFrame.switch last c hc
    have h : Even (SFrame.C (g*s)).rank := by
      rw [Nat.even_iff,SFrame.parity hi hs,hr]
      rw [Nat.even_iff] at hh
      omega
    refine ⟨⟨g*s,(hg _).mpr ⟨SFrame.mulIso hi hs,h⟩⟩,?_⟩
    change (g*s).val * SFrame.Z last c = M
    rw [Units.val_mul,Matrix.mul_assoc,hz,he]
