import Undo119
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
open Field GroupModel InnerForms
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
variable {G : QuasiSplitModel F n} {a : InnerCocycle G.group} (P : InnerPresentation a)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (K : BundleLevel G.group.adelic)

theorem remove_translate (y : P.model.points F) (g : G.group.adelic)
    (hd : DeepCusp k P K.group (P.transfer (P.model.diagonal k y) * g)) :
    RadicalWitness (G := G) P k K g := by
  obtain ⟨R,U,hr,⟨B,hb,hl⟩,hu,j,h⟩ := hd
  have fm := fixed _ (bar_mem y)
  have hr' := strict (bar y.val) hr
  have hb' := borel (bar y.val) hb
  rw [fm] at hr' hb'
  have hu' : IsUnipotentRadicalOf (moved y.val U).geom (moved y.val R).geom := by
    rw [moved_geom,moved_geom]
    exact radical _ hu
  have lt : (moved y.val R).geom < P.model.geom := by rwa [moved_geom]
  refine ⟨moved y.val R,lt,⟨pull (bar y.val) B,hb',by rw [moved_geom]; exact mono _ hl⟩,
    ⟨moved y.val U,hu'.2.2.1.1.trans lt.le,hu'⟩,?_⟩
  intro V l hv u
  exact move_element P k K y g j h (same_radical hu' hv) l u

#print axioms remove_translate
