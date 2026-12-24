import Conjectures.Bsd.ClosureDotPort03.DOT3_R532_PointFrame
namespace Dot3Private
open Conjectures.Bsd.SeedEcTower AG AG.Space
open CategoryTheory
theorem sect_pt_const_R533 {A : Type} [CommRing A] [IsLocalRing A]
    {X : Space A} [X.ProperConnected] {L : Line (pt A)} {s : X.Fn}
    (hs : s ∈ (L.pull X.toPt).sects) (x y : X (LR.self A)) : s x = s y := by
  obtain ⟨t,ht,ht₁⟩ := point_line_section_one_R532 (-L)
  have hreg := Line.mul_mem hs ((-L).comap_mem X.toPt ht)
  rw [Line.pull_neg,add_neg_cancel] at hreg
  have h := reg_const (Line.mem_zero.mp hreg) x y
  change s x * t (R := LR.self A) () = s y * t (R := LR.self A) () at h
  simpa only [ht₁,mul_one] using h
theorem fiber_const_aux_R533 {A : Type} [CommRing A] [IsLocalRing A]
    {X Y : Space A} [X.ProperConnected] [Space.Group (X := X)] [Space.Group (X := Y)]
    {π : X ⟶ Y} {i : Y ⟶ X} {L : Line Y}
    (hπ : π.Additive) (hi : i ≫ π = 𝟙 _) {s : X.Fn}
    (hs : s ∈ (L.pull π).sects) {x y : X (LR.self A)} (he : π x = π y) : s x = s y := by
  let p : pt A ⟶ Y := ofValue (π x)
  let e : X ⟶ X := 𝟙 X - (π ≫ i) + (X.toPt ≫ p ≫ i)
  let F := hπ.postcompAddHom X
  have heπ : e ≫ π = X.toPt ≫ p := by
    change F (𝟙 X - (π ≫ i) + (X.toPt ≫ p ≫ i)) = _
    rw [map_add,map_sub]
    change (𝟙 X ≫ π) - ((π ≫ i) ≫ π) + ((X.toPt ≫ p ≫ i) ≫ π) = _
    simp only [Category.assoc,hi,Category.id_comp,Category.comp_id,sub_self,zero_add]
  have hfix (z : X (LR.self A)) (hz : π x = π z) : e z = z := by
    change z - i (π z) + i (value (ofValue (π x))) = z
    rw [value_ofValue,hz,sub_add_cancel]
  have h := (L.pull π).comap_mem e hs
  rw [← Line.pull_comp,heπ,Line.pull_comp] at h
  have hc : s (e x) = s (e y) := sect_pt_const_R533 h x y
  rwa [hfix x rfl,hfix y he] at hc
theorem fiber_const_R533 {A : Type} [CommRing A]
    {X Y : Space A} [X.ProperConnected] [Space.Group (X := X)] [Space.Group (X := Y)]
    {π : X ⟶ Y} {i : Y ⟶ X} {L : Line Y}
    (hπ : π.Additive) (hi : i ≫ π = 𝟙 _) {s : X.Fn}
    (hs : s ∈ (L.pull π).sects) {R} {x y : X R} (he : π x = π y) : s x = s y := by
  induction R using LR.induction_self with
  | step B f =>
    exact fiber_const_aux_R533 (L := L.base f) (hπ.base f)
      (show i.base f ≫ π.base f = _ from congrArg (fun u => Hom.base u f) hi)
      ((L.pull π).extend_mem f hs) (x := x) (y := y) he
end Dot3Private
