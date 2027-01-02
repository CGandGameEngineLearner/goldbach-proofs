-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.ModelLines in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob f8f10da58ba147bcd10b47e512c263ca109996d0.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.IsoRoots
import Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.TorusDirect
import Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.GraphActions

/- Direct bridge to the matrix sections of the verified FullLevi sources. -/
namespace PinLines
noncomputable section
open Orbit4 PinnedJet PinBundle
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 FL

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (Sq K n)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)} {Δ : Finset (Xr r)}
    {a b : Xr r} {Y : Sq K n}

theorem geom (h : Model G w R) : GeomReductive G := by
  obtain ⟨hc,hi,hr⟩ := PinMatrix.geometric_entry G h.1 h.2.1 h.2.2.1
  exact ⟨hc,hi,fun U _ _ hN hu => hr U hN.1 hN.2 hu⟩

theorem torus (h : Model G w R) :
    ∃ T : TorusChart r G, ∀ t, (T.t t).val = tor w t := by
  obtain ⟨τ,he,hin,hi,hr,hinv,hm⟩ :=
    PinMatrix.torus_entry G w h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
  exact ⟨⟨τ,hin,hi,hr,hinv,hm⟩,he⟩

theorem tangent_bridge (G : Subgroup (Sq K n)ˣ) (Y : Sq K n) :
    (∀ f, (∀ x ∈ G, MvPolynomial.eval (point x) f = 0) →
      jet (base K n) (dir Y) f = 0) ↔ Y ∈ FL.tangent G := by
  rw [mem_tangent_iff]
  exact PinMatrix.jet_iff G Y

variable [IsAlgClosed K] {T : TorusChart r G}

theorem pin_iff (ht : ∀ t, (T.t t).val = tor w t) :
    pinning G w a Y ↔ Y ≠ 0 ∧ Y ∈ FL.tangent G ∧ weight T a Y := by
  have hu : (∀ i j, Y i j ≠ 0 → w i - w j = a) ↔ weight T a Y :=
    PinMatrix.weight_iff T.t ht a Y
  unfold pinning
  rw [hu,tangent_bridge]
  exact and_congr_right fun _ => and_comm

theorem full (h : GeomReductive G) {u : K → MatGroup n K} (hu : RootMap T G a u) :
    Set.range u = (posStream T G a : Set (MatGroup n K)) := by
  obtain ⟨B,hB,ht⟩ := borel_exists T h.1 h.2.1
  exact (reflection_exists h T).full_ray h hB ht hu

/-- The first root found on a positive ray has the original weight. -/
theorem positive (h : GeomReductive G) (ha : a ≠ 0) (ho : occurs T G a) :
    Positive T G a := by
  have st := stable_of_le T.inside
  obtain ⟨i,hi,u,hu⟩ := ray_root h.2.1 h.1 st ha ho
  have hr : a ∈ posRay (i • a) := posRay_symm (ray_subset_posRay a ⟨i,hi,rfl⟩)
  have he : a = i • a := no_ray_multiple hu h.2.1 h.1 st (full h hu) hr ho
  refine ⟨u,?_⟩
  rw [he]
  exact hu

theorem same_root (h : GeomReductive G) {Z : Sq K n}
    (ha : a ≠ 0) (hn : Y ≠ 0) (hy : Y ∈ FL.tangent G) (hwy : weight T a Y)
    (hz : Z ∈ FL.tangent G) (hwz : weight T a Z) : ∃ c : K, Z = c • Y := by
  have st := stable_of_le T.inside
  obtain ⟨u,hu⟩ := positive h ha (show occurs T G a from ⟨Y,hy,hn,hwy⟩)
  obtain ⟨A,_,_,hspan⟩ := tangent_range_span hu (full h hu)
  have ys := tangent_posStream h.2.1 h.1 st ha hy hwy
  have zs := tangent_posStream h.2.1 h.1 st ha hz hwz
  rw [hspan,Submodule.mem_span_singleton] at ys zs
  obtain ⟨y,ey⟩ := ys
  obtain ⟨z,ez⟩ := zs
  have hne : y ≠ 0 := by
    intro eq
    rw [eq,zero_smul] at ey
    exact hn ey.symm
  refine ⟨z/y,?_⟩
  rw [← ey,← ez,smul_smul,div_mul_cancel₀ _ hne]

/-- Proportionality for any nonzero weight, without choosing a chamber. -/
theorem proportional (h : Model G w R) (ha : a ≠ 0) {Z : Sq K n}
    (hy : pinning G w a Y) (hz : pinning G w a Z) : ∃ c : K, Z = c • Y := by
  obtain ⟨T,ht⟩ := torus h
  obtain ⟨hn,hY,hwy⟩ := (pin_iff ht).mp hy
  obtain ⟨_,hZ,hwz⟩ := (pin_iff ht).mp hz
  exact same_root (geom h) ha hn hY hwy hZ hwz

theorem lines (h : Model G w R) (hΔ : ∀ x ∈ Δ, ∃ y, (x,y) ∈ R) : Lines G w Δ := by
  intro x hx s t hs ht
  obtain ⟨y,hy⟩ := hΔ x hx
  exact proportional h (((h.2.2.2.2.2.2 x y).mp hy).1.1) hs ht

theorem exact_dimension (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (ha : a ≠ 0) (hy : pinning G w a Y) :
    Module.finrank K (FL.tangent (posStream T G a)) = 1 := by
  obtain ⟨hn,hY,hwy⟩ := (pin_iff ht).mp hy
  obtain ⟨u,hu⟩ := positive (geom h) ha (show occurs T G a from ⟨Y,hY,hn,hwy⟩)
  exact tangent_range_dim hu (full (geom h) hu)

theorem prescribed (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (ha : a ≠ 0) (hy : pinning G w a Y) :
    ∃ g : ST.GroupMatrices n (Polynomial K), Curve T G a Y g ∧
      RootMap T G a (fun x : K => plug x g) ∧
      Set.range (fun x : K => plug x g) = (posStream T G a : Set (MatGroup n K)) := by
  have gr := geom h
  have st := stable_of_le T.inside
  obtain ⟨hn,hY,hwy⟩ := (pin_iff ht).mp hy
  obtain ⟨u,hu⟩ := positive gr ha (show occurs T G a from ⟨Y,hY,hn,hwy⟩)
  obtain ⟨g,hg⟩ := curve T G gr.2.1 gr.1 st ha hY hwy
  have hr := hg.rootMap gr.1 ha hn (no_multiple hu gr.2.1 gr.1 st (full gr hu))
  exact ⟨g,hg,hr,full gr hr⟩

theorem negative (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (ha : a ≠ 0) (hy : pinning G w a Y) :
    ∃ Z : Sq K n, pinning G w (-a) Z ∧
      ∃ g : ST.GroupMatrices n (Polynomial K), Curve T G (-a) Z g ∧
        RootMap T G (-a) (fun x : K => plug x g) ∧
        Set.range (fun x : K => plug x g) = (posStream T G (-a) : Set (MatGroup n K)) := by
  obtain ⟨hn,hY,hwy⟩ := (pin_iff ht).mp hy
  have hp := positive (geom h) ha (show occurs T G a from ⟨Y,hY,hn,hwy⟩)
  have hm := pos_neg T (L := G) (fun x hx => (reflection_exists (geom h) T).coroot x hx) hp
  obtain ⟨Z,hz,hzn,hwz⟩ := positive_occurs hm
  have hz' := (pin_iff ht).mpr ⟨hzn,hz,hwz⟩
  exact ⟨Z,hz',prescribed h ht (neg_ne_zero.mpr ha) hz'⟩

end
end PinLines
