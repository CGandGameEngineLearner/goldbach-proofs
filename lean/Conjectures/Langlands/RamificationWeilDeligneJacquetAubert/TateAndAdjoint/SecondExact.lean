
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.SecondPrincipal

/-! # Compact-open exhaustion for the upper root group of GL₂ -/

noncomputable section
namespace LanglandsAutomorphic.TateAndAdjoint.RankTwo.Chart
open Matrix Casselman Jacquet Representation

variable {R K : Type*} [CommRing R] [Field K] [TopologicalSpace (GL₂ K)]
    [IsTopologicalGroup (GL₂ K)] (C : Chart R K)
    (L : Levels (GL₂ K)) (d : T K →* ℂˣ)

def conjugate (n : ℕ) : (plus.parabolic d).U →* GL₂ K :=
  (MulAut.conj (a C.z ^ n)).toMonoidHom.comp
    ((plus.parabolic d).P.subtype.comp (plus.parabolic d).U.subtype)

omit [TopologicalSpace (GL₂ K)] [IsTopologicalGroup (GL₂ K)] in
theorem conjugate_eq (n : ℕ) (u : (plus.parabolic d).U) :
    C.conjugate d n u = a C.z ^ n * u.val * (a C.z ^ n)⁻¹ := rfl

theorem continuous_conjugate (n : ℕ) : Continuous (C.conjugate d n) :=
  (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const

def stage (n : ℕ) : OpenSubgroup (plus.parabolic d).U :=
  OpenSubgroup.comap (C.conjugate d n) (C.continuous_conjugate d n) (L.K 0)

theorem stage_compact
    (he : Topology.IsClosedEmbedding (fun u : (plus.parabolic d).U => (u.val : GL₂ K)))
    (n : ℕ) : IsCompact (C.stage L d n : Set (plus.parabolic d).U) :=
  ((Homeomorph.mulRight ((a C.z ^ n)⁻¹)).isClosedEmbedding.comp
    ((Homeomorph.mulLeft (a C.z ^ n)).isClosedEmbedding.comp he)).isCompact_preimage (L.compact 0)

variable (hL : (L.K 0).toSubgroup = C.group 1)

include hL in
theorem increasing : Monotone (C.stage L d) := by
  intro n m h u hu
  obtain ⟨x,hx⟩ := u.property
  have e (i : ℕ) : C.conjugate d i u = up (C.z.val ^ i * x) := by
    rw [conjugate_eq, hx]
    change _ * up x * _ = _
    rw [pow_up, mul_inv_cancel_right]
  change C.conjugate d n u ∈ (L.K 0).toSubgroup at hu
  change C.conjugate d m u ∈ (L.K 0).toSubgroup
  rw [hL, e] at hu
  rw [hL, e]
  obtain ⟨g,hg,eg⟩ := hu
  have he : C.f (g.val 0 1) = C.z.val ^ n * x :=
    congrArg (fun t : GL₂ K => t.val 0 1) eg
  have hk := C.up_group (dvd_mul_of_dvd_right (mem_level.mp hg).2.1 (C.π^(m-n)))
  rw [map_mul, map_pow, he] at hk
  change up (C.z.val ^ (m-n) * (C.z.val ^ n * x)) ∈ C.group 1 at hk
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel h] at hk

/-- The stages are the preimages of the first principal congruence subgroup
by the n-fold positive conjugation. -/
def exhaustion (hL : (L.K 0).toSubgroup = C.group 1)
    (he : Topology.IsClosedEmbedding (fun u : (plus.parabolic d).U => (u.val : GL₂ K))) :
    Exhaustion (plus.parabolic d).U ℕ where
  K := C.stage L d
  compact := C.stage_compact L d he
  directed := (C.increasing L d hL).directed_le
  cover u := by
    obtain ⟨x,hx⟩ := u.property
    obtain ⟨b,hb⟩ := C.contraction x 1
    refine ⟨b, ?_⟩
    change C.conjugate d b u ∈ (L.K 0).toSubgroup
    rw [conjugate_eq,hx,hL]
    exact (hb b le_rfl).1

variable {V W X : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]

include hL in
theorem exact (he : Topology.IsClosedEmbedding (fun u : (plus.parabolic d).U => (u.val : GL₂ K)))
    {ρ : Representation ℂ (GL₂ K) V} {σ : Representation ℂ (GL₂ K) W}
    {τ : Representation ℂ (GL₂ K) X} (h : Smooth ρ) (k : Smooth σ) (l : Smooth τ)
    (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap τ)
    (hf : Function.Injective f) (heq : Function.Exact f g) (hg : Function.Surjective g) :
    let P := plus.parabolic d
    let _ := P.normal
    let F := normalizedMap P.U P.m P.d (onRadical P.P f)
    let H := normalizedMap P.U P.m P.d (onRadical P.P g)
    Function.Injective F ∧ Function.Exact F H ∧ Function.Surjective H := by
  let P := plus.parabolic d
  let _ := P.normal
  exact normalized_exact P.U P.m P.d (C.exhaustion L d hL he)
    (h.restrict P.P) (k.restrict P.P) (l.restrict P.P)
    (onRadical P.P f) (onRadical P.P g) hf heq hg

end LanglandsAutomorphic.TateAndAdjoint.RankTwo.Chart
