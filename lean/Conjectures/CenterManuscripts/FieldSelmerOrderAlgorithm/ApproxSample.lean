import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.ApproxRoot

namespace PRank
noncomputable section
open scoped Classical
open WeierstrassCurve NumberField IsDedekindDomain

namespace Approx
open Filter Topology Polynomial

variable {K V D A : Type} [Field K] [Field V] [NormedField D] [CommRing A] [Algebra K D]
    [Algebra K A]

namespace Sample
def Good (K : Type) [Field K] [Algebra K D] [Algebra K A] (s : Sample A D) :=
  (∀ n, ∃ f : A →ₐ[K] K, s.atN n = (algebraMap K D).comp f.toRingHom) ∧
    ∀ x : D, ∃ p : A[X], p ≠ 0 ∧ p.eval₂ s.incl x = 0

variable {s : Sample A D}
lemma Good.const [Nontrivial A] (h : s.Good K) {x : D} (hx : IsAlgebraic K x) :
    s.Near (fun _ => x) x := by
  obtain ⟨p,hp,he⟩ := hx
  refine ⟨s.alg_iff.mpr ⟨p.map (algebraMap K A),Polynomial.map_ne_zero hp,?_⟩,tendsto_const_nhds⟩
  apply Eventually.of_forall
  intro n
  obtain ⟨f,hf⟩ := h.1 n
  rw [eval₂_map,hf,RingHom.comp_assoc,show f.toRingHom.comp (algebraMap K A) = RingHom.id K from
    RingHom.ext f.commutes,RingHom.comp_id]
  exact he

lemma Good.choose [IsAlgClosed D] (h : s.Good K) {F : Type} [Field F] [IsAlgClosed F]
    [Algebra K F] (i : F →ₐ[K] D) (x : D) :
    ∃ f : ℕ → F, s.Near (fun n => i (f n)) x := by
  refine s.realize i.toRingHom ?_ (h.2 x)
  intro n
  obtain ⟨g,hg⟩ := h.1 n
  exact ⟨(algebraMap K F).comp g.toRingHom,hg.trans (RingHom.ext fun y => (i.commutes _).symm)⟩

lemma Near.transform (h : s.Good K) {f : ℕ → D} {x y : D}
    (hf : s.Near f x) (τ : ℕ → D →ₐ[K] D) (ht : ∀ n, Isometry (τ n))
    (hy : ∀ᶠ n in u, τ n x = y) : s.Near (fun n => τ n (f n)) y := by
  obtain ⟨p,hp,he⟩ := s.alg_iff.mp hf.1
  refine ⟨s.alg_iff.mpr ⟨p,hp,?_⟩,Metric.tendsto_nhds.mpr ?_⟩
  · filter_upwards [he] with n hn
    have hfix : (τ n).toRingHom.comp (s.atN n) = s.atN n := by
      obtain ⟨g,hg⟩ := h.1 n
      rw [hg];exact RingHom.ext fun _ => (τ n).commutes _
    have hh := p.hom_eval₂ (s.atN n) (τ n).toRingHom (f n)
    rw [hn,hfix,map_zero] at hh
    exact hh.symm
  intro ε hε
  filter_upwards [hy,Metric.tendsto_nhds.mp hf.2 ε hε] with n hn he
  rw [← hn,(ht n).dist_eq];exact he
end Sample

variable [Algebra K V] [Algebra V D] [IsScalarTower K V D] [Algebra.IsAlgebraic V D]

lemma samples (K V D : Type) [Field K] [Field V] [NormedField D] [Algebra K V]
    [Algebra K D] [Algebra V D] [IsScalarTower K V D] [Algebra.IsAlgebraic V D]
    (dense : ∀ x : V, ∃ f : ℕ → K,
      Tendsto (fun n => algebraMap K D (f n)) u (𝓝 (algebraMap V D x))) :
    ∃ A : Type, ∃ (_ : CommRing A) (_ : IsDomain A) (_ : Algebra K A) (s : Sample A D),
      s.Good K := by
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis K V
  let b : T → V := Subtype.val
  let A := Algebra.adjoin K (Set.range b)
  let e : MvPolynomial T K ≃ₐ[K] A := hT.1.aevalEquiv
  have hA : Algebra.IsAlgebraic A V := hT.isAlgebraic
  have hD : Algebra.IsAlgebraic A D := Algebra.IsAlgebraic.trans A V D
  choose f hf using dense
  let g (n : ℕ) := (MvPolynomial.aeval (fun t : T => f (b t) n)).comp e.symm.toAlgHom
  let i (n : ℕ) := (algebraMap K D).comp (g n).toRingHom
  have hn (a : A) : Tendsto (fun n => i n a) u (𝓝 (algebraMap A D a)) := by
    obtain ⟨p,rfl⟩ := e.surjective a
    rw [IsScalarTower.algebraMap_apply A V D,show algebraMap A V (e p) = MvPolynomial.aeval b p from
      hT.1.algebraMap_aevalEquiv p]
    simp only [i,g,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply]
    induction p using MvPolynomial.induction_on with
    | C c => simp [← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp only [map_add];exact hp.add hq
    | mul_X p t hp =>
      simp only [map_mul,MvPolynomial.aeval_X];exact hp.mul (hf _)
  have hi : Function.Injective (algebraMap A D) := by
    rw [IsScalarTower.algebraMap_eq A V D]
    exact (algebraMap V D).injective.comp (show Function.Injective (algebraMap A V) from
      Subtype.val_injective)
  exact ⟨A,inferInstance,inferInstance,inferInstance,⟨_,hi,i,hn⟩,fun n => ⟨g n,rfl⟩,
    fun x => Algebra.IsAlgebraic.isAlgebraic x⟩

end Approx

end
end PRank
