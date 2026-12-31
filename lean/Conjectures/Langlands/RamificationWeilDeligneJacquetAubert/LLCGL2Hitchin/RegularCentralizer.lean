
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.SpectralCurveBNR



noncomputable section
open Polynomial Module
namespace LanglandsGaloisGeo.LLCGL2Hitchin

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {P : R[X]} {T : End R M}

/-- Global cyclicity, with the length specified even over the zero ring. -/
def Cyclic (n : ℕ) (T : End R M) : Prop :=
  ∃ (v : M) (b : Basis (Fin n) R M), ∀ i, b i = (T ^ i.val) v

/-- Evaluation at a candidate generator of the spectral module. -/
def orbit (h : aeval T P = 0) (v : M) : SpectralRing P →ₗ[R] M :=
  (spectralAction T h).toLinearMap.flip v

theorem orbit_apply (h : aeval T P = 0) (v : M) (x : SpectralRing P) :
    orbit h v x = spectralAction T h x v := rfl

theorem orbit_basis (hp : P.Monic) (h : aeval T P = 0) (v : M) (i : Fin P.natDegree) :
    orbit h v ((AdjoinRoot.powerBasis' hp).basis i) = (T ^ i.val) v := by
  erw [orbit_apply, (AdjoinRoot.powerBasis' hp).basis_eq_pow i, map_pow, AdjoinRoot.powerBasis'_gen,
    action_root]

theorem cyclic_iff_orbit (hp : P.Monic) (h : aeval T P = 0) :
    Cyclic P.natDegree T ↔ ∃ v, Function.Bijective (orbit h v) := by
  let b := (AdjoinRoot.powerBasis' hp).basis
  constructor
  · rintro ⟨v, c, hc⟩
    let e := b.equiv c (Equiv.refl _)
    have he : orbit h v = e.toLinearMap := by
      apply b.ext
      intro i
      rw [LinearEquiv.coe_coe, show e (b i) = c i from b.equiv_apply i c _]
      exact (orbit_basis hp h v i).trans (hc i).symm
    exact ⟨v, he.symm ▸ e.bijective⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, b.map (LinearEquiv.ofBijective _ hv), fun i => ?_⟩
    erw [Basis.map_apply]
    exact orbit_basis hp h v i

/-- Global triviality as a module over the spectral ring. -/
def FreeSpectralLine (h : aeval T P = 0) : Prop :=
  letI := spectralModule h
  Nonempty (SpectralRing P ≃ₗ[SpectralRing P] M)

theorem freeLine_iff_cyclic (hp : P.Monic) (h : aeval T P = 0) :
    FreeSpectralLine h ↔ Cyclic P.natDegree T := by
  let _ := spectralModule h
  rw [cyclic_iff_orbit hp h]
  constructor
  · rintro ⟨e⟩
    have he : (⇑(orbit h (e 1))) = e := by
      funext x
      change x • e 1 = e x
      rw [← e.map_smul, smul_eq_mul, mul_one]
    exact ⟨e 1, he.symm ▸ e.bijective⟩
  · rintro ⟨v, hv⟩
    exact ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton (SpectralRing P) M v) hv⟩

theorem action_faithful (hp : P.Monic) (h : aeval T P = 0) (hc : Cyclic P.natDegree T) :
    Function.Injective (spectralAction T h) := by
  obtain ⟨v, hi, _⟩ := (cyclic_iff_orbit hp h).mp hc
  exact fun _ _ he => hi (LinearMap.congr_fun he v)

theorem centralizer_eq_range (hp : P.Monic) (h : aeval T P = 0) (hc : Cyclic P.natDegree T) :
    Subalgebra.centralizer R ({T} : Set (End R M)) = (spectralAction T h).range := by
  ext f
  rw [Subalgebra.mem_centralizer_iff, Set.forall_mem_singleton, AlgHom.mem_range]
  constructor
  · intro hf
    obtain ⟨v, _, hs⟩ := (cyclic_iff_orbit hp h).mp hc
    obtain ⟨a, ha⟩ := hs (f v)
    refine ⟨a, LinearMap.ext fun x => ?_⟩
    obtain ⟨b, rfl⟩ := hs x
    rw [orbit_apply, intertwine_spectral h h f (fun y => LinearMap.congr_fun hf.symm y),
      ← ha, orbit_apply, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← map_mul, ← map_mul, mul_comm]
  · rintro ⟨a, rfl⟩
    calc
      _ = spectralAction T h (AdjoinRoot.root P * a) := by rw [map_mul, action_root]
      _ = _ := by rw [mul_comm, map_mul, action_root]

theorem action_range (h : aeval T P = 0) :
    (spectralAction T h).range = Algebra.adjoin R {T} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨AdjoinRoot.mk P p, rfl⟩

theorem regularCentralizer (hp : P.Monic) (h : aeval T P = 0) (hc : Cyclic P.natDegree T) :
    Subalgebra.centralizer R ({T} : Set (End R M)) = Algebra.adjoin R {T} :=
  (centralizer_eq_range hp h hc).trans (action_range h)

def centralizerEquiv (hp : P.Monic) (h : aeval T P = 0) (hc : Cyclic P.natDegree T) :
    SpectralRing P ≃ₐ[R] Subalgebra.centralizer R ({T} : Set (End R M)) :=
  (AlgEquiv.ofInjective _ (action_faithful hp h hc)).trans
    (Subalgebra.equivOfEq _ _ (centralizer_eq_range hp h hc).symm)

end LanglandsGaloisGeo.LLCGL2Hitchin

