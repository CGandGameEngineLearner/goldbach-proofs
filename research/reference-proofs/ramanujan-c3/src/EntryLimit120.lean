import AxisAgreement119
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
noncomputable section
open GroupModel Filter Topology
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)

def EntryLimit (x : ℕ → H.adelic) : Prop :=
  ∀ i, Tendsto (fun m => slot H (x m) i) atTop (𝓝 (slot H 1 i))

theorem matrix_limit {E : Type} [Field E] [TopologicalSpace E]
    (x : ℕ → MatGroup n E) (y : MatGroup n E)
    (h : ∀ i, Tendsto (fun m => entriesInv (x m) i) atTop (𝓝 (entriesInv y i))) :
    Tendsto x atTop (𝓝 y) := by
  have hu : Tendsto (fun m => (x m).val) atTop (𝓝 y.val) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h (true,i,j)
  have hv : Tendsto (fun m => ((x m)⁻¹).val) atTop (𝓝 (y⁻¹).val) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h (false,i,j)
  exact Units.isEmbedding_embedProduct.isInducing.tendsto_nhds_iff.mpr
    (hu.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp hv))

theorem place_limit (x : ℕ → H.adelic) (h : EntryLimit H x) (v : Place F) :
    Tendsto (fun m => x m v) atTop (𝓝 (1 : H.localPoints v)) := by
  apply tendsto_subtype_rng.mpr
  apply matrix_limit
  intro i
  have hev : Continuous (fun a : Adeles F => a v) := RestrictedProduct.continuous_eval v
  exact (hev.tendsto _).comp (h i)

theorem all_integral (x : ℕ → H.adelic) (h : EntryLimit H x) :
    ∀ᶠ m in atTop, ∀ v, x m v ∈ H.level v := by
  have ho : IsOpen {a : Adeles F | ∀ v, a v ∈ LocalIntegers v} :=
    RestrictedProduct.isOpen_forall_mem fun v => Valued.isOpen_valuationSubring _
  have he (i : MatrixSlot n) : ∀ᶠ m in atTop, ∀ v, slot H (x m) i v ∈ LocalIntegers v := by
    apply (h i).eventually (ho.eventually_mem ?_)
    intro v
    rcases i with ⟨b,i,j⟩
    cases b
    · exact (H.level v).one_mem.2 i j
    · exact (H.level v).one_mem.1 i j
  filter_upwards [eventually_all.mpr he] with m hm v
  exact ⟨fun i j => hm (true,i,j) v, fun i j => hm (false,i,j) v⟩

#print axioms all_integral
