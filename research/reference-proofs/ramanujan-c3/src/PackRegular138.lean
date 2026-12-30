import ClosedPack138
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
attribute [local instance] analytic analytic_group analytic_t2
open ModelSpace
variable {R : ℝ} (x : packed B R)

theorem eval_cont (m : ℕ) (s : SL) : Continuous (fun a : Pack m => a.1 s) :=
  (continuous_apply s).comp continuous_fst

theorem in_group (s : SL) : x.val.1 s ∈ B.J :=
  extend_closed x (closed_neutral analytic_coeff B) (eval_cont m s) (fun _ _ hi => hi s)

def intoGroup : SL →* B.G where
  toFun s := ⟨x.val.1 s,B.sub (in_group x s)⟩
  map_one' := Subtype.ext (extend_eq x (eval_cont m 1) (continuous_const (y := (1 : (End ℂ (Fin m → ℂ))ˣ)))
    (fun k => k.f.map_one))
  map_mul' s t := Subtype.ext (extend_eq x (eval_cont m (s*t))
    ((eval_cont m s).mul (eval_cont m t)) (fun k => k.f.map_mul s t))

def sampleMap (m : ℕ) : Dual ℂ (wide m) →ₗ[ℂ] (SL → ℂ) where
  toFun l s := l (coordEv m s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dual_fin (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    FiniteDimensional ℂ (Dual ℂ E) := by infer_instance

theorem pack_regular (v : (Fin m → ℂ)) (l : Dual ℂ (Fin m → ℂ)) : ∃ p : Poly, ∀ s,
    l ((x.val.1 s).val v) = MvPolynomial.eval (entries s) p := by
  let f := fun a : Pack m => fun s => l ((a.1 s).val v)
  have hf : Continuous f := continuous_pi fun s =>
    (analytic_coeff (l.comp (LinearMap.applyₗ (R := ℂ) v))).comp (eval_cont m s)
  let _ : FiniteDimensional ℂ (wide m) := wideFinite m
  let _ : FiniteDimensional ℂ (Dual ℂ (wide m)) := dual_fin ↥(wide m)
  let _ := LinearMap.finiteDimensional_range (sampleMap m)
  have hs := (sampleMap m).range.isClosed_of_finiteDimensional
  obtain ⟨r,hr⟩ := extend_closed x hs hf (fun k _ _ => ⟨readAt k v l,rfl⟩)
  obtain ⟨p,hp⟩ := dual_regular r
  exact ⟨p,fun s => (congrFun hr s).symm.trans (hp s)⟩

#print axioms pack_regular
#print axioms intoGroup
