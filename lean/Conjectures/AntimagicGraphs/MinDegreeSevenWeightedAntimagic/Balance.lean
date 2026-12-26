import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Relation
namespace WAM.CutWitness.Reserved
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p) {W : Finset C.X} (P : R.ctrl.Roots W)

def Loose (z : V → ZMod 3) : Prop :=
  (∀ x ∈ P.A, z x = 0) ∧ (∀ x ∈ P.B, z x ≠ 0) ∧ (∀ y : C.Y, z y = 0)

theorem loose_start : ∃ z, R.Loose P z := by
  let z := fun v => if v ∈ P.B.image Subtype.val then (1:ZMod 3) else 0
  refine ⟨z,?_,?_,?_⟩
  · intro x hx
    have ha := P.A_pos hx
    have hb : x ∉ P.B := by rw [P.B_iff];omega
    have h : (x : V) ∉ P.B.image Subtype.val := by
      intro hh
      obtain ⟨x',hx',he⟩ := mem_image.mp hh
      exact hb ((Subtype.ext he : x' = x) ▸ hx')
    simp only [z,if_neg h]
  · intro x hx
    dsimp only [z]
    rw [if_pos (mem_image_of_mem Subtype.val hx)]
    exact one_ne_zero
  · intro y
    have h : (y : V) ∉ P.B.image Subtype.val := by
      intro hh
      obtain ⟨x',hx',he⟩ := mem_image.mp hh
      exact disjoint_left.mp C.disjoint x'.property (he.symm ▸ y.property)
    simp only [z,if_neg h]

theorem loose_change {z : V → ZMod 3} (hz : R.Loose P z) {x : C.X}
    (hx : R.ctrl.deg x = 0) {c : ZMod 3} (hc : c ≠ 0) :
    R.Loose P (Function.update z (x : V) c) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have hn : (t:V) ≠ x := by
      intro e
      obtain rfl : t = x := Subtype.ext e
      exact Nat.zero_ne_one (hx.symm.trans (P.A_pos ht))
    rw [Function.update_of_ne hn]
    exact hz.1 _ ht
  · intro y hy
    by_cases he : (y:V) = x
    · rw [he,Function.update_self];exact hc
    rw [Function.update_of_ne he]
    exact hz.2.1 _ hy
  · intro y
    have hn : (y:V) ≠ x := fun h =>
      disjoint_left.mp C.disjoint x.property (h ▸ y.property)
    rw [Function.update_of_ne hn]
    exact hz.2.2 _

def mass (h z w : V → ZMod 3) := ∑ v, h v * (z v - w v)

theorem mass_change (h z w : V → ZMod 3) (x : V) (hx : h x = 1) (c : ZMod 3) :
    mass h (Function.update z x c) w = mass h z w + c - z x := by
  have he : ∑ v ∈ (univ.erase x), h v * (Function.update z x c v - w v) =
      ∑ v ∈ (univ.erase x), h v * (z v - w v) := by
    exact sum_congr rfl fun v hv => by rw [Function.update_of_ne (mem_erase.mp hv).1]
  unfold mass
  rw [← sum_erase_add _ _ (mem_univ x), ← sum_erase_add _ (fun v => h v * (z v - w v)) (mem_univ x),
    he,Function.update_self,hx]
  ring

theorem balance_two (h : V → ZMod 3) (w : V → ℤ) (x y : C.X)
    (hx : R.ctrl.deg x = 0) (hy : R.ctrl.deg y = 0) (hne : y ≠ x)
    (h1 : h x = 1) (h2 : h y = 1) :
    ∃ z, R.Loose P z ∧ mass h z (R.weight w false) = R.total := by
  obtain ⟨z,hz⟩ := R.loose_start P
  let d := R.total - mass h z (R.weight w false) + z x + z y
  obtain ⟨a,b,ha,hb,he⟩ := (by decide :
    ∀ d : ZMod 3, ∃ a b : ZMod 3, a ≠ 0 ∧ b ≠ 0 ∧ a+b=d) d
  refine ⟨_,R.loose_change P (R.loose_change P hz hx ha) hy hb,?_⟩
  rw [mass_change _ _ _ _ h2,mass_change _ _ _ _ h1,
    Function.update_of_ne (show (y:V) ≠ (x:V) from fun e => hne (Subtype.ext e))]
  unfold d at he
  linear_combination he

theorem nonzero_shift (hp : p = none) (h : V → ZMod 3) (w : V → ℤ)
    (hr : R.Relates h 1) (x : C.X)
    (hx : R.ctrl.deg x = 0) (h1 : h x = 1)
    (hu : ∀ y : C.X, h y ≠ 0 → y = x) (z : V → ZMod 3) :
    mass h z (R.weight w true) ≠ mass h z (R.weight w false) := by
  have ht : C.dt R.f x ≤ 2 := by
    refine R.iso_terminal hp x hx ?_
    intro y hxy u huy
    have hh := R.same_common hxy huy h 1 hr
    exact hu _ (by rw [← hh,h1];exact one_ne_zero)
  have ht' : 0 < C.dt R.f x := card_pos.mpr ⟨C.m x,mem_filter.mpr ⟨mem_univ _,R.matched x⟩⟩
  have hc : (R.corr x : ZMod 3) ≠ 0 := by
    change C.dj R.a R.b x = 0 at hx
    have hval : C.dt R.f x = 1 ∨ C.dt R.f x = 2 := by omega
    have hv : R.corr x = - 2 * (C.dt R.f x : ℤ) := by
      simp [corr,x.property,hx]
    rw [hv]
    rcases hval with hval|hval <;> rw [hval] <;> decide
  have hs : ∑ v ∈ (univ.erase (x:V)), h v * (z v - R.weight w true v) =
      ∑ v ∈ (univ.erase (x:V)), h v * (z v - R.weight w false v) := by
    refine sum_congr rfl fun v hv => ?_
    by_cases hX : v ∈ C.X
    · have h0 : h v = 0 := by
        by_contra hn
        exact (mem_erase.mp hv).1 (congrArg Subtype.val (hu ⟨v,hX⟩ hn))
      simp [h0]
    simp [weight,corr,hX]
  unfold mass
  rw [← sum_erase_add _ _ (mem_univ (x:V)),← sum_erase_add _
    (fun v => h v * (z v - R.weight w false v)) (mem_univ (x:V)), hs,h1]
  simp [weight,hc]

theorem balance_one (hp : p = none) (h : V → ZMod 3) (w : V → ℤ)
    (hr : R.Relates h 1) (x : C.X) (hx : R.ctrl.deg x = 0) (h1 : h x = 1)
    (hu : ∀ y : C.X, h y ≠ 0 → y = x) :
    ∃ adj z, R.Loose P z ∧ mass h z (R.weight w adj) = R.total := by
  obtain ⟨z,hz⟩ := R.loose_start P
  have hn := R.nonzero_shift hp h w hr x hx h1 hu z
  have he : ∃ adj : Bool, R.total - mass h z (R.weight w adj) + z x ≠ 0 := by
    by_contra! h'
    apply hn
    linear_combination h' false - h' true
  obtain ⟨adj,ha⟩ := he
  refine ⟨adj,_,R.loose_change P hz hx ha,?_⟩
  rw [mass_change _ _ _ _ h1]
  ring

end WAM.CutWitness.Reserved
