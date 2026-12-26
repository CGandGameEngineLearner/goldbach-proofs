import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Relation

namespace WAM.CutWitness.Reserved
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

lemma designated_relation (hd : ∀ v, 7 ≤ G.degree v)
    (hp : C.designateOk p) (hs : p ≠ none) (h : V → ZMod 3) (c : ZMod 3)
    (hr : R.Relates h c) (hred : R.Reduced h) :
    ∀ v, h v = if v ∈ C.Y then c else 0 := by
  obtain ⟨hc, hm⟩ := hp hs
  let g := fun v => if v ∈ C.Y then c else 0
  have hg : R.Relates g c := by
    intro u v huv
    have he : s(u, v) ∈ G.edgeFinset := (mem_sdiff.mp huv).1
    have ha : G.Adj u v := by simpa using he
    by_cases hx : u ∈ C.X
    · have hn : u ∉ C.Y := disjoint_left.mp C.disjoint hx
      simp [g, hn, (hc u v ha).mp hx]
    · have hu : u ∈ C.Y := by
        have hh : u ∈ C.X ∪ C.Y := by rw [C.cover]; exact mem_univ _
        exact (mem_union.mp hh).resolve_left hx
      have hv : v ∉ C.Y := mt (hc u v ha).mpr hx
      simp [g, hu, hv]
  have hdiff : R.Relates (fun v => h v - g v) 0 := by
    intro u v huv
    dsimp only
    linear_combination hr u v huv - hg u v huv
  have hdiff' : R.Reduced (fun v => h v - g v) := by
    constructor
    · intro x hx
      have hn : (x : V) ∉ C.Y := disjoint_left.mp C.disjoint x.property
      simp [g, hn, hred.1 x hx]
    · intro y hy
      exact (hy (hm y)).elim
  intro v
  exact sub_eq_zero.mp (R.rel_zero hd hp hdiff hdiff' v)

theorem designated (hd : ∀ v, 7 ≤ G.degree v) (hp : C.designateOk p) (hs : p ≠ none)
    (w : V → ℤ) {W : Finset C.X} (P : R.ctrl.Roots W)
    (hred : ∀ (h : V → ZMod 3) (c : ZMod 3), R.Relates h c →
      (∀ v, R.Slack P.A P.B v → h v = 0) → R.Reduced h) :
    R.Demands w P.A P.B := by
  classical
  obtain ⟨x₀, hx₀⟩ := Option.ne_none_iff_exists'.mp hs
  let q := R.total + ∑ y : C.Y, (w y : ZMod 3)
  obtain ⟨α, hα, hαq⟩ := (by decide : ∀ u : ZMod 3, ∃ a : ZMod 3, a ≠ 0 ∧ a ≠ u) q
  let z := fun v : V =>
    if v = (C.m x₀ : V) then q else if v ∈ P.B.image Subtype.val then α else 0
  have hzX (x : C.X) : z x = if x ∈ P.B then α else 0 := by
    have hb : (x : V) ∈ P.B.image Subtype.val ↔ x ∈ P.B := by
      constructor
      · intro h
        obtain ⟨x', hx', he⟩ := mem_image.mp h
        exact Subtype.ext he ▸ hx'
      · exact mem_image_of_mem _
    unfold z
    rw [ite_eq_right (xy_ne C x (C.m x₀))]
    simp only [hb]
  have hzY (y : C.Y) : z y = if y = C.m x₀ then q else 0 := by
    have hn : (y : V) ∉ P.B.image Subtype.val := by
      intro h
      obtain ⟨x, -, he⟩ := mem_image.mp h
      exact xy_ne C x y he
    unfold z
    rw [ite_eq_right hn]
    simp
  refine ⟨false, α, z, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hn : x ∉ P.B := by
      intro hb
      have h1 := P.A_pos hx
      rcases (P.B_iff x).mp hb with h0 | ⟨-, h2⟩ <;> omega
    rw [hzX, ite_eq_right hn]
  · intro x hx
    rw [hzX, ite_eq_left hx]
    exact hα
  · intro x
    by_cases he : x = x₀
    · exact .inr (he.symm ▸ hx₀)
    exact .inl (by rw [hzY, ite_eq_right (fun h => he (C.inj h))])
  · intro x hx
    rw [hzX, ite_eq_left (P.B_iso (R.degree_zero hx))]
    exact ⟨rfl, hα, hαq⟩
  · intro h c hr h0
    have he := R.designated_relation hd hp hs h c hr (hred h c hr h0)
    let g : V → ZMod 3 := fun v => h v * (z v - R.weight w false v)
    have hu : (∑ v, g v) = ∑ y : C.Y, g y := by
      calc
        _ = ∑ v ∈ C.Y, g v := by
          symm
          apply sum_subset (subset_univ _)
          intro v _ hv
          simp [g, he v, hv]
        _ = _ := (sum_attach C.Y g).symm
    change (∑ v, g v) = c * R.total
    rw [hu]
    have hy (y : C.Y) : g y = c * ((if y = C.m x₀ then q else 0) - (w y : ZMod 3)) := by
      simp [g, hzY y, he y, y.property, weight]
    simp_rw [hy]
    rw [← mul_sum, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
    unfold q
    congr 1
    abel

theorem side_hits (h : V → ZMod 3) (hs : R.IdSide h)
    (hne : ¬(C.allCross ∧ Function.Surjective C.m)) :
    ∃ x : C.X, h x ≠ 0 := by
  by_contra! hz
  have hy (y : C.Y) : h y = 1 := by
    obtain ⟨x, hxy⟩ := R.rem_exists y
    simpa only [hz x, zero_add] using hs.1 x y hxy
  have hcov (v : V) : v ∈ C.X ∨ v ∈ C.Y :=
    mem_union.mp (show v ∈ C.X ∪ C.Y by rw [C.cover]; exact mem_univ _)
  apply hne
  constructor
  · intro u v huv
    constructor
    · intro hu
      apply (hcov v).resolve_left
      intro hv
      have he := hs.1 u v ((R.residual_xx ⟨u, hu⟩ ⟨v, hv⟩).mpr huv)
      rw [show h u = 0 from hz ⟨u, hu⟩, show h v = 0 from hz ⟨v, hv⟩] at he
      exact (by decide : (0 : ZMod 3) + 0 ≠ 1) he
    · intro hv
      apply (hcov u).resolve_right
      intro hu
      have he := hs.1 u v ((R.residual_yy ⟨u, hu⟩ ⟨v, hv⟩).mpr huv)
      rw [show h u = 1 from hy ⟨u, hu⟩, show h v = 1 from hy ⟨v, hv⟩] at he
      exact (by decide : (1 : ZMod 3) + 1 ≠ 1) he
  · intro y
    by_contra hm
    exact one_ne_zero ((hy y).symm.trans (hs.2.2 y hm))

end WAM.CutWitness.Reserved
