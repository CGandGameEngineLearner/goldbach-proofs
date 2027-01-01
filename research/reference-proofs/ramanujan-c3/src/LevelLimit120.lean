import EntryLimit120
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
noncomputable section
open GroupModel Filter Topology
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)

theorem adelic_limit (x : ℕ → H.adelic) (h : EntryLimit H x) :
    Tendsto x atTop (𝓝 1) := by
  classical
  let S := fun v : Place F => (H.level v : Set (H.localPoints v))
  let y : ℕ → ∀ v, S v := fun m v =>
    if e : x m v ∈ H.level v then ⟨x m v,e⟩ else ⟨1,(H.level v).one_mem⟩
  let z : ∀ v, S v := fun v => ⟨1,(H.level v).one_mem⟩
  have ey : ∀ᶠ m in atTop, ∀ v, (y m v).val = x m v := by
    filter_upwards [all_integral H x h] with m e v
    simp only [y,dite_eq_left (e v)]
  have hy : Tendsto y atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro v
    apply tendsto_subtype_rng.mpr
    exact (place_limit H x h v).congr' (ey.mono fun m hm => (hm v).symm)
  have c : Continuous (RestrictedProduct.structureMap (fun v => ↥(H.localPoints v)) S cofinite) :=
    RestrictedProduct.isEmbedding_structureMap.continuous
  apply ((c.tendsto z).comp hy).congr'
  filter_upwards [ey] with m hm
  exact RestrictedProduct.ext _ _ hm

theorem level_limit (K : BundleLevel H.adelic) (x : ℕ → H.adelic) (h : EntryLimit H x) :
    ∀ᶠ m in atTop, x m ∈ K.group :=
  (adelic_limit H x h).eventually (K.op.eventually_mem K.group.one_mem)
#print axioms level_limit
