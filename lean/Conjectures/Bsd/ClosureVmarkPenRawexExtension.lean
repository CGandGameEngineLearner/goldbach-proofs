import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureVmarkPenRawexExtension.Total
import Conjectures.Bsd.ClosureVmarkPenRawexExtension.Represent

/- Adapted from OpenAI math, BSD/RADCOM/Pencil, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Cofinal descent of linearity and extension theorem for the verified tower and sheet definitions. -/
noncomputable section

open Conjectures.Bsd.SeedEcTower hiding KB
open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomMegaC07C08.PenExt

namespace Conjectures.Bsd.TowerUnified.Pen

variable {T : Tower} [T.Laws] {C : Sheet} {F G : Pen T C}

lemma linear_of_le [C.Linear KB] {u v : HMat ℕ} (h : Lex F) (hu : u ∈ F.dom) (hv : v ∈ F.dom)
    (hle : u ≤ v) (a : KB)
    (ha : F.map v v (algebraMap KB T.A a) = (F.obj v).sca a) :
    F.map u u (algebraMap KB T.A a) = (F.obj u).sca a := by
  let z := algebraMap KB T.A a
  refine h.toDomain.walk_down (P := fun w => F.map w w z = (F.obj w).sca a) hu hv hle ha ?_
  intro w hw d hd hs hwd
  have hd' := h.toDomain.add_step hw hd hs
  have hz (u) : z ∈ T.H (u-u) := by rw [sub_self]; exact T.scalar_mem a
  have eq {r} (hr : r ∈ T.H (w+d-w)) :
      (F.map w (w+d) r).comp (F.map w w z) = (F.map w (w+d) r).comp ((F.obj w).sca a) := by
    rw [h.map_comp hw hw hd' (hz w) hr, mul_comm,
      ← h.map_comp hw hd' hd' hr (hz (w+d)), hwd,
      Arr.sca_comp _ (tgt_map ..), Arr.comp_sca _ (src_map ..)]
  obtain ⟨s, t, p⟩ := T.exists_pencil hs
  have hsA := (F.obj w).sca_on a
  exact Arr.ext ((F.src_map ..).trans hsA.src.symm) ((F.tgt_map ..).trans hsA.tgt.symm) fun x =>
    (h.lexAt hw hd hs p).inj (F.map_mem _ _ _ x) (hsA.apply_mem x)
      (Arr.congr_apply (eq (p.left_at w)) x)
      (Arr.congr_apply (eq (p.right_at w)) x)

theorem RawEx.extension_linear (h : F.RawEx) (hd : G.dom = all F.supp)
    (e : G.EqOn F F.dom) (g : Lex G) [C.Linear KB] (hf : Conjectures.Bsd.RadcomMegaC07C08.PenExt.Linear F) :
    Conjectures.Bsd.RadcomMegaC07C08.PenExt.Linear (G.overDom (hull F.supp F.dom)) := by
  constructor
  intro u hu a
  change u ∈ hull F.supp F.dom at hu
  obtain ⟨v,hv,hw,hle⟩ := h.cofinal ⟨_,hu.2.choose_spec.1⟩ u hu.1
  have hu' : u ∈ G.dom := by rw [hd]; exact hu.1
  have hv' : v ∈ G.dom := by rw [hd]; exact hw
  apply linear_of_le g hu' hv' hle a
  rw [e.map hv hv (T.scalar_at v a), e.obj hv, hf.map_sca hv a]

end Conjectures.Bsd.TowerUnified.Pen

theorem Conjectures.Bsd.ClosureVmarkPenRawexExtension : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] {C : Conjectures.Bsd.SeedC03.Sheet} [C.Reg] {F : Conjectures.Bsd.TowerUnified.Pen T C}, Conjectures.Bsd.TowerUnified.Pen.Grid F.supp F.dom → F.Act → (∀ i ∈ F.supp, ∃ q : ℚ, ∃ s t : T.A, 0 < q ∧ T.Pencil (q • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) s t ∧ ∀ u ∈ F.dom, Conjectures.Bsd.RadcomMegaC07C08.PenExt.ExAt F u (q • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) s t) → ∃ G : Conjectures.Bsd.TowerUnified.Pen T C, G.supp = F.supp ∧ G.dom = Conjectures.Bsd.TowerUnified.Pen.hull F.supp F.dom ∧ G.EqOn F F.dom ∧ Conjectures.Bsd.RadcomMegaC07C08.PenExt.Ex G ∧ ∀ [C.Linear Conjectures.Bsd.SeedC03.KB], Conjectures.Bsd.RadcomMegaC07C08.PenExt.Linear F → Conjectures.Bsd.RadcomMegaC07C08.PenExt.Linear G) := by
  intro T _ C _ F gr act axes
  have h : F.RawEx :=
    { toGrid := gr, map_one := act.map_one, map_add := act.map_add,
      map_comp := act.map_comp, exists_ex := fun {i} hi => axes i hi }
  obtain ⟨G, hs, hd, e, g⟩ := Pen.Proof.extension_lex h.rawLex
  refine ⟨G.overDom (Pen.hull F.supp F.dom), hs, rfl, ?_, Pen.Proof.extension_ex h hs hd e g, ?_⟩
  · exact ⟨fun hu => e.obj hu, fun hu hv => e.map hu hv⟩
  · intro _ hf
    exact h.extension_linear hd e g hf
