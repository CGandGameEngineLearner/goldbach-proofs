import AlgebraicOrbit137
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
variable {n : ℕ} (B : DualFrame W (Fin m → ℂ)) (U : Set (End ℂ (Fin m → ℂ))ˣ) (k : Fin n → Kind m)

def locus : Set (Fin n × U) :=
  {a | ∀ s, orbitMap (k a.1) a.2.val s ∈ B.J}

def point (x : locus B U k) : SL →* B.G :=
  (orbitMap (k x.val.1) x.val.2.val).codRestrict B.G (fun s => B.sub (x.property s))

variable [TopologicalSpace (End ℂ (Fin m → ℂ))ˣ] [IsTopologicalGroup (End ℂ (Fin m → ℂ))ˣ]

theorem orbit_cont (s : SL) :
    Continuous (fun a : Fin n × U => orbitMap (k a.1) a.2.val s) := by
  have h : Continuous (fun a : Fin n × U => a.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have e : Continuous (fun i => (k i).f s) := continuous_of_discreteTopology
  exact (h.mul (e.comp continuous_fst)).mul h.inv

theorem point_cont (s : SL) : Continuous (fun x : locus B U k => point B U k x s) :=
  ((orbit_cont U k s).comp continuous_subtype_val).subtype_mk _

theorem compact_locus (hc : ∀ l : Dual ℂ (End ℂ (Fin m → ℂ)), Continuous fun u : (End ℂ (Fin m → ℂ))ˣ => l u.val)
    (hu : IsCompact U) : IsCompact (locus B U k) := by
  let _ := isCompact_iff_compactSpace.mp hu
  apply IsClosed.isCompact
  unfold locus
  exact ModelSpace.closed_all fun s => (closed_neutral hc B).preimage (orbit_cont U k s)

#print axioms compact_locus
#print axioms point_cont
