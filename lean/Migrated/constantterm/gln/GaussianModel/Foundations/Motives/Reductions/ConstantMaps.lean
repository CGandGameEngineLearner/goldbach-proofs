-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.Reductions.Layer

noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem Local.image_le {K K' : Lin} (φ : Lax K K') {R : K.Sub (ι ⊕ κ)} {f : K'.Map ι κ} {X : K.Sub ι} {Y : K.Sub κ} (g : φ R ≤ f.graph)
    (x : φ X ≤ (φ R).map .fst) (y : R ≤ Y.comap .snd) : f.image (φ X) ≤ φ Y := fun _ h => by
  obtain ⟨u, k, rfl⟩ := Lin.Map.mem_image.1 h
  obtain ⟨z, m, rfl⟩ := x k
  simpa [Lin.Map.mem_graph.1 (g m)] using φ.le_comap y m

theorem Local.graph_inf_le (f : L.Map ι κ) (X : L.Sub ι) : f.graph ⊓ X.comap .fst ≤ (f.image X).comap .snd := fun z m =>
  Lin.Map.mem_image.2 ⟨_, mem_comap.1 m.2, by simpa using Lin.Map.mem_graph.1 m.1⟩

variable [World L] [Sheaves L] [Places L] [Locals L] (v : L.Place) (a : ℝ) {s b : ℝ} {S : Set Site}

def mapAt (f : L.Map ι κ) : (Loc v a).Map ι κ := (redConst v a).onMap f

variable {v a} {f : L.Map ι κ}

theorem graph_mapAt (n : Neutral.HasMap f) : (mapAt v a f).graph = redAt v a f.graph := PHom.graph_onMap _ n

theorem mapAt_redAt (n : Neutral.HasMap f) (X : L.Sub ι) : (mapAt v a f).image (redAt v a X) ≤ redAt v a (f.image X) := by
  refine Local.image_le (redAt v a).toLax (graph_mapAt (v := v) n ▸ Lax.mono _ inf_le_left) ?_ (Local.graph_inf_le f X)
  rw [(keeps_redAt .fst n).inf_comap (by simp), map_inf_comap, ← graph_mapAt n]; simp

theorem mapAt_twistAt (n : Neutral.HasMap f) (t) : (mapAt v a f).image ((twistAt v a t).pow ι) ≤ (twistAt v a t).pow κ := by
  suffices ((mapAt v a f).graph ⊓ (twistAt v a t).pow _).map .fst = (twistAt v a t).pow ι from
    Local.image_le (Hom.id _).toLax (R := (mapAt v a f).graph ⊓ (twistAt v a t).pow _) inf_le_left this.ge (inf_le_right.trans (pow_le_comap ..))
  refine eq_of_le_of_rk_le (map_le_iff.2 (inf_le_right.trans (pow_le_comap ..))) ?_
  rw [rk_map_eq, graph_mapAt n, rk_redAt_inf_twistAt, Reduction.rk_graph (u := f) fun _ _ => Lin.Map.rel_graph, rk_pow, mul_comm]
  intro z m e
  have := Lin.Map.mem_graph.1 m.1
  simp_all [funext_iff, eq_comm]

namespace Aut
open Lin.Map
variable (τ : Aut L) (Z Z' : (Loc v a).Sub Unit)

instance : MulAction (Aut L) ((Loc v a).Sub Unit) where
  smul τ Z := (mapAt v a τ.1.1).image Z
  one_smul Z := show (mapAt v a 1).image Z = Z by rw [mapAt, PHom.onMap_one, image_one]
  mul_smul σ τ Z := show (mapAt v a (σ.1.1.comp τ.1.1)).image Z = _ by rw [mapAt, PHom.onMap_comp _ σ.2.1 τ.2.1, image_comp]; rfl

theorem smul_loc : τ • Z = (mapAt v a τ.1.1).image Z := rfl

@[simp] theorem loc_smul_le {Z Z' : (Loc v a).Sub Unit} : τ • Z ≤ τ • Z' ↔ Z ≤ Z' :=
  ⟨fun h => by simpa using show τ⁻¹ • τ • Z ≤ τ⁻¹ • τ • Z' from image_mono _ h, image_mono _⟩

variable (v a) in
def locIso : (Loc v a).Sub Unit ≃o (Loc v a).Sub Unit := ⟨MulAction.toPerm τ, loc_smul_le τ⟩

@[simp] theorem loc_smul_inf : τ • (Z ⊓ Z') = τ • Z ⊓ τ • Z' := (locIso v a τ).map_inf Z Z'
@[simp] theorem loc_smul_sup : τ • (Z ⊔ Z') = τ • Z ⊔ τ • Z' := (locIso v a τ).map_sup Z Z'
@[simp] theorem loc_smul_top : τ • (⊤ : (Loc v a).Sub Unit) = ⊤ := (locIso v a τ).map_top
@[simp] theorem loc_smul_bot : τ • (⊥ : (Loc v a).Sub Unit) = ⊥ := (locIso v a τ).map_bot

@[simp] theorem rk_loc_smul : rk (τ • Z) = rk Z :=
  have h (τ : Aut L) (Z : (Loc v a).Sub Unit) : rk (τ • Z) ≤ rk Z := rk_image_le ..
  (h τ Z).antisymm (by simpa using h τ⁻¹ (τ • Z))

@[simp] theorem dist_loc_smul : dist (τ • Z) (τ • Z') = dist Z Z' := by simp only [dist_eq_rk, ← loc_smul_inf, ← loc_smul_sup, rk_loc_smul]

theorem loc_smul_eq {α : Type*} [MulAction (Aut L) α] (φ : α → (Loc v a).Sub Unit) (h : ∀ (τ : Aut L) x, τ • φ x ≤ φ (τ • x)) (x) :
    τ • φ x = φ (τ • x) := (h τ x).antisymm ((loc_smul_le τ⁻¹).1 ((h ..).trans_eq (by simp)))

@[simp] theorem smul_redAt (X : L.Sub Unit) : τ • redAt v a X = redAt v a (τ • X) :=
  loc_smul_eq τ (fun X : L.Sub Unit => redAt v a X) (fun τ => mapAt_redAt τ.2.1) X

@[simp] theorem smul_twistAt (t) : τ • twistAt v a t = twistAt v a t :=
  have h (τ : Aut L) : τ • twistAt v a t ≤ twistAt v a t := by simpa only [pow_unit, smul_loc] using mapAt_twistAt (v := v) (a := a) τ.2.1 t
  (h τ).antisymm ((loc_smul_le τ⁻¹).1 ((h _).trans_eq (inv_smul_smul ..).symm))

variable (v a) in
def locMap : Flag.Map ((Loc v a).Sub Unit) ((Loc v a).Sub Unit) := .ofRk (τ • ·) (locIso v a τ).monotone (loc_smul_top τ) (rk_loc_smul τ)

@[simp] theorem locMap_apply : locMap v a τ Z = τ • Z := rfl

variable (v a) in
theorem isEmb_locMap : (locMap v a τ).IsEmb := ⟨⟨rk_loc_smul τ⟩, loc_smul_inf τ⟩

theorem map_locMap (y : L.SubspaceFlag) : (y.map (redMap v a)).map (locMap v a τ) = (τ • y).map (redMap v a) := by ext1; simp

end Aut

variable (v a) in
def permAt (g : Equiv.Perm Site) : Flag.Map ((Loc v a).Sub Unit) ((Loc v a).Sub Unit) :=
  .ofRk (fun Z => perm g Z) (fun _ _ => Lax.mono _) (by simp) (by simp)

@[simp] theorem permAt_apply (g Z) : permAt v a g Z = perm g Z := rfl

variable (v a) in
theorem isEmb_permAt (g) : (permAt v a g).IsEmb := ⟨⟨by simp⟩, by simp⟩

namespace RegularPlace
variable (r : RegularPlace v) (p : 0 < a) (τ : Aut L)
include r p

end RegularPlace
end GaussianFoundations.Motives
