import Conjectures.LanglandsBridges.Assembly.LiuV4.CrossCR
import Conjectures.LanglandsBridges.Assembly.LiuV4.CrossMatch
import Conjectures.LanglandsBridges.Assembly.LiuV4.CocycleField
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Arithmetic
namespace LiuGlobalTransfer.Dual
open LB4 Filter
set_option maxHeartbeats 6000000

abbrev Places (F : Type) [Field F] := {v : ValuationSubring F // IsDiscreteValuationRing v}

theorem pushWeil (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
    [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι : k ≃+* ℂ)
    {n m : ℕ} {G : Subgroup (M k n)ˣ} {H : Subgroup (M k m)ˣ}
    {σ : Aut F →* Equiv.Perm (Fin n)} {τ : Aut F →* Equiv.Perm (Fin m)}
    (V : Places F → ValuationSubring (AlgebraicClosure F))
    (hV : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (U : Set (Places F)) (hU : Uᶜ.Finite)
    (A : Stable G σ) (B : Stable H τ) (o : IsOpen (τ.ker : Set (Aut F)))
    (f : G →* H) (hf : RegularHom f) (a : Aut F → H) (ρ : Aut F → G)
    (h : Compatible (Weil p F) σ τ f a)
    (ca : Cocy (Weil p F) τ a)
    (ct : ∀ i j, ContinuousOn (fun g => ι ((a g).val.val i j)) (Geometric p F))
    (cr : Cocy (Weil p F) σ ρ) (hr : Geom (Geometric p F) ρ)
    (hss : ∀ g ∈ Weil p F, TwSS τ g (a g).val.val)
    (red : Complete (Weil p F) σ ρ)
    (ur : ∀ v ∈ U, ∀ g ∈ (V v).inertiaSubgroup F, ρ g.val = 1) :
    let T := {v ∈ U | ∀ g ∈ (V v).inertiaSubgroup F, τ g.val = 1 ∧ a g.val = 1}
    let ψ := fun g => f (ρ g) * a g
    Tᶜ.Finite ∧ Cocy (Weil p F) τ ψ ∧ Geom (Geometric p F) ψ ∧
    Defined (Padic l) (Weil p F) ψ ∧ Complete (Weil p F) τ ψ ∧
    (∀ g ∈ Weil p F, ∀ u s : G, Jord σ g (ρ g) u s →
      Jord τ g (ψ g) (f u) (f s * a g)) ∧
    (∀ v ∈ T, ∀ g ∈ (V v).inertiaSubgroup F, τ g.val = 1 ∧ ψ g.val = 1) ∧
    ∀ g ∈ Weil p F, ∀ t : G, Sat σ g (ρ g) t.val.val →
      Sat τ g (ψ g) (f t * a g).val.val := by
  classical
  intro T ψ
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap (Padic l) k).injective
  have ca' : ∀ g ∈ Weil p F, ∀ t ∈ Weil p F, (a (g*t)).val.val = (a g).val.val *
      Matrix.of (fun i j => (a t).val.val (τ g⁻¹ i) (τ g⁻¹ j)) := by
    intro g hg t ht
    rw [map_inv]
    exact ca g hg t ht
  obtain ⟨L,ho,hl,hk⟩ := AC.geomKernel p l m F k ι H τ a o ca' ct
  obtain ⟨hfin,hc⟩ := AC.finiteGeom p l m F k ι H τ a L ca' ho hk
  have ac : Geom (Geometric p F) a := by
    intro i j
    have cv : Continuous (fun b : H => b.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    exact (cv.matrix_elem i j).comp_continuousOn hc
  have cp := pushCocy A B f a ρ h ca cr
  have gp := pushGeom _ f hf a ρ ac hr
  have rd : Complete (Weil p F) τ ψ := by
    apply pushComplete ι (Trace.group p F) f hf a ρ ca cr red cp
    intro N q hN ht hq
    apply AC.crA p l m F k ι H τ a N q hN ht hq hfin
    intro g hg
    obtain ⟨d,hd,htd,hs⟩ := hss g hg
    refine ⟨d,hd,htd,?_⟩
    simpa only [map_inv,SS,PinEquivariant.act] using hs
  refine ⟨?_,cp,gp,Trace.fieldOfCocycle p l F k τ ψ cp gp,rd,
    fun g hg => pushJordan A f hf a h g hg (hss g hg) (ρ g),?_,?_⟩
  · have u : ∀ᶠ v in cofinite, v ∈ U := hU
    have t : ∀ᶠ v in cofinite, v ∈ T := by
      filter_upwards [u,WP.openInertia V hV (WP.poles p F) L ho] with v hv hL
      exact ⟨hv,fun g hg => ⟨hl (hL g hg),hk _ (hL g hg) (WP.inertiaGeom p F (V v) ⟨g,hg⟩)⟩⟩
    exact t
  · intro v hv g hg
    obtain ⟨ht,ha⟩ := hv.2 g hg
    exact ⟨ht,by dsimp only [ψ]; rw [ur v hv.1 g hg,ha,map_one,mul_one]⟩
  · intro g hg t
    exact pushSat A B f hf a h g hg (ρ g) t

#print axioms pushWeil
end LiuGlobalTransfer.Dual
