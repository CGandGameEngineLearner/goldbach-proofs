import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section
namespace JanVertex
open MvPolynomial PrimeSpectrum Module TensorProduct
open scoped Classical

lemma descend {S C:Type} [CommRing S] [CommRing C] [Algebra S C] [FaithfullyFlat S C]
    {Y:Type} (u:LocallyConstant (PrimeSpectrum C) Y)
    (h:∀ z, u (comap (Algebra.TensorProduct.includeLeft : C →ₐ[S] C ⊗[S] C).toRingHom z) =
        u (comap (Algebra.TensorProduct.includeRight : C →ₐ[S] C ⊗[S] C).toRingHom z))
    (y:Y) :
    ∃ s:S, IsIdempotentElem s ∧ ∀ x:PrimeSpectrum C, u x=y ↔ algebraMap S C s ∉ x.asIdeal := by
  obtain ⟨e,he,hu⟩ := exists_idempotent_basicOpen_eq_of_isClopen
    (u.isLocallyConstant.isClopen_fiber y)
  have mem (x:PrimeSpectrum C) : u x = y ↔ e ∉ x.asIdeal :=
    Set.ext_iff.mp hu x
  let l : C →ₐ[S] C ⊗[S] C := Algebra.TensorProduct.includeLeft
  let r : C →ₐ[S] C ⊗[S] C := Algebra.TensorProduct.includeRight
  have eq : l e = r e := by
    apply basicOpen_injOn_isIdempotentElem (he.map l) (he.map r)
    ext z
    change e ∉ (comap l.toRingHom z).asIdeal ↔ e ∉ (comap r.toRingHom z).asIdeal
    rw [←mem,←mem]
    exact iff_of_eq (congrArg (· = y) (h z))
  let M := LinearMap.range (Algebra.linearMap S C)
  let q := M.mkQ
  have qz : q 1 = 0 := (Submodule.Quotient.mk_eq_zero M).mpr ⟨1,map_one (algebraMap S C)⟩
  have hq : q e = 0 := by
    apply (FaithfullyFlat.one_tmul_eq_zero_iff S _ (A:=C) _).mp
    change e ⊗ₜ[S] (1:C) = (1:C) ⊗ₜ[S] e at eq
    simpa only [LinearMap.lTensor_tmul,qz,tmul_zero] using congrArg (q.lTensor C) eq.symm
  obtain ⟨s,hs⟩ := (Submodule.Quotient.mk_eq_zero M).mp hq
  change algebraMap S C s = e at hs
  refine ⟨s,?_,by rw [hs];exact mem⟩
  unfold IsIdempotentElem
  apply FaithfulSMul.algebraMap_injective S C
  rw [map_mul,hs]
  exact he

lemma det {D τ:Type} [CommRing D] (e:MvPolynomial τ D) (he:IsIdempotentElem e)
    (x:PrimeSpectrum (MvPolynomial τ D)) :
    e ∈ x.asIdeal ↔ C (constantCoeff e) ∈ x.asIdeal := by
  let m := Ideal.Quotient.mk x.asIdeal
  let j := m.comp (C : D →+* MvPolynomial τ D)
  have sub : RingHom.ker (map j : MvPolynomial τ D →+* MvPolynomial τ _) ≤ x.asIdeal := by
    rw [ker_map,Ideal.map_le_iff_le_comap]
    intro a ha
    change C a ∈ x.asIdeal
    exact Ideal.Quotient.eq_zero_iff_mem.mp (show m (C a) = 0 from ha)
  have t : e - C (constantCoeff e) ∈ x.asIdeal := by
    apply sub
    rw [RingHom.mem_ker,map_sub,map_C,← constantCoeff_map]
    rcases (he.map (map j)).eq_zero_or_one with p|p <;> simp [p]
  exact ⟨fun h => by simpa using x.asIdeal.sub_mem h t,
    fun h => by simpa using x.asIdeal.add_mem t h⟩

lemma go {D S C τ:Type} [CommRing D] [CommRing S] [Algebra D S] [CommRing C] [Algebra S C]
    [FaithfullyFlat S C] (e:S ≃ₐ[D] MvPolynomial τ D)
    {Y:Type} (u:LocallyConstant (PrimeSpectrum C) Y)
    (h:∀ z, u (comap (Algebra.TensorProduct.includeLeft : C →ₐ[S] C ⊗[S] C).toRingHom z) =
        u (comap (Algebra.TensorProduct.includeRight : C →ₐ[S] C ⊗[S] C).toRingHom z)) :
    ∃! v:LocallyConstant (PrimeSpectrum D) Y, ∀ x, u x = v (comap (algebraMap D S)
      (comap (algebraMap S C) x)) := by
  let p := comap (algebraMap D S) ∘ comap (algebraMap S C)
  have sur : Function.Surjective p := by
    have hp : Function.Surjective (comap (algebraMap D S)) := by
      let q := constantCoeff.comp e.toRingHom
      intro x
      refine ⟨comap q x,?_⟩
      have id : q.comp (algebraMap D S) = RingHom.id D := by
        ext a
        change constantCoeff (e (algebraMap D S a)) = a
        rw [e.commutes]
        exact constantCoeff_C τ a
      rw [← comap_comp_apply,id]; rfl
    exact hp.comp comap_surjective_of_faithfullyFlat
  choose a ha using sur
  have fibres (y:Y) : ∃ c:D, ∀ x, u x=y ↔ p x ∈ basicOpen c := by
    obtain ⟨s,hs,mem⟩ := descend u h y
    refine ⟨constantCoeff (e s),?_⟩
    intro x
    rw [mem]
    let b := comap (algebraMap S C) x
    have m := det (e s) (hs.map e) (comap e.symm.toRingHom b)
    change e.symm (e s) ∈ b.asIdeal ↔ e.symm (MvPolynomial.C (constantCoeff (e s))) ∈ b.asIdeal at m
    rw [e.symm_apply_apply] at m
    have z (w:D) : e.symm (MvPolynomial.C w) = algebraMap D S w := e.symm.commutes w
    rw [z] at m
    exact not_congr m
  have lc : IsLocallyConstant (fun d => u (a d)) := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro y
    obtain ⟨c,hc⟩ := fibres y
    have hset : (fun d => u (a d)) ⁻¹' {y} = (basicOpen c:Set (PrimeSpectrum D)) :=
      Set.ext fun d => (hc (a d)).trans (by rw [ha];rfl)
    rw [hset]
    exact (basicOpen c).isOpen
  have ex (x) : u x = u (a (p x)) := by
    obtain ⟨c,hc⟩ := fibres (u x)
    exact ((hc _).mpr (by rw [ha];exact (hc x).mp rfl)).symm
  refine ⟨⟨_,lc⟩,ex,?_⟩
  intro v hv
  apply LocallyConstant.ext
  intro y
  obtain ⟨x,rfl⟩ := show ∃ x, p x=y from ⟨a y,ha y⟩
  exact (hv x).symm.trans (ex x)

lemma free {B:Type} [CommRing B] (R:CommAlgCat.{0} B) (n:ℕ) (v:Fin n → R)
    (h:∀ A:CommAlgCat.{0} B, Function.Bijective (fun x:R →ₐ[B] A => fun k => x (v k))) :
    Nonempty (R ≃ₐ[B] MvPolynomial (Fin n) B) := by
  obtain ⟨f,hf⟩ := (h (CommAlgCat.of B (MvPolynomial (Fin n) B))).2 MvPolynomial.X
  change R →ₐ[B] MvPolynomial (Fin n) B at f
  have hf' (i) : f (v i) = X i := congrFun hf i
  refine ⟨AlgEquiv.ofAlgHom f (aeval v) ?_ ?_⟩
  · apply MvPolynomial.algHom_ext
    intro i
    simp [hf']
  · apply (h R).1
    funext i
    change aeval v (f (v i)) = v i
    rw [hf',aeval_X]

end JanVertex
end

open JanVertex


set_option maxHeartbeats 900000 in

theorem Conjectures.LanglandsBridges.V4TraceVertexAutomorphismDescent : (by
  classical
  exact
    ∀ (B : Type) [CommRing B] (r : ℕ) (d : ℕ → ℕ)
      (R : ℕ → CommAlgCat.{0} B) (j : ∀ i, R i →ₐ[B] R (i+1)),
    let P := fun (i : ℕ) (A : CommAlgCat.{0} B) => R i →ₐ[B] A
    let res := fun i (A : CommAlgCat.{0} B) (x : P (i+1) A) => x.comp (j i)
    ∀ (act : ∀ i (A : CommAlgCat.{0} B), (Fin (d i) → A) → P (i+1) A → P (i+1) A),
    (∀ A : CommAlgCat.{0} B, ∃! x : P 0 A, True) →
    (∀ i, i < r → ∀ A, Function.Surjective (res i A)) →
    (∀ i, i < r → ∀ A x, act i A 0 x = x) →
    (∀ i, i < r → ∀ A v w x, act i A (v+w) x = act i A v (act i A w x)) →
    (∀ i, i < r → ∀ A v x, res i A (act i A v x) = res i A x) →
    (∀ i, i < r → ∀ A x y, res i A x = res i A y → ∃! v, act i A v x = y) →
    (∀ i, i < r → ∀ (A A' : CommAlgCat.{0} B) (f : A →ₐ[B] A') v x,
      f.comp (act i A v x) = act i A' (fun k => f (v k)) (f.comp x)) →
    (∀ i, i ≤ r → Nonempty (R i ≃ₐ[B] MvPolynomial (Fin (∑ a ∈ Finset.range i, d a)) B)) ∧
    ∀ (D : Type) [CommRing D] [Algebra B D],
      let S := TensorProduct B D (R r)
      ∀ (C : Type) [CommRing C] [Algebra S C] [Module.FaithfullyFlat S C],
      let left : C →ₐ[S] TensorProduct S C C := Algebra.TensorProduct.includeLeft
      let right : C →ₐ[S] TensorProduct S C C := Algebra.TensorProduct.includeRight
      let p := PrimeSpectrum.comap (algebraMap D S) ∘ PrimeSpectrum.comap (algebraMap S C)
      (∀ (Y : Type) (u : LocallyConstant (PrimeSpectrum C) Y),
        (∀ z, u (PrimeSpectrum.comap left.toRingHom z) = u (PrimeSpectrum.comap right.toRingHom z)) →
        ∃! v : LocallyConstant (PrimeSpectrum D) Y, ∀ x, u x = v (p x)) ∧
      ∀ (E V : Type) [Field E] [AddCommGroup V] [Module E V]
        (T : PrimeSpectrum C → V ≃ₗ[E] V),
        (∀ w, IsLocallyConstant (fun x => T x w)) →
        (∀ z, T (PrimeSpectrum.comap left.toRingHom z) = T (PrimeSpectrum.comap right.toRingHom z)) →
        ∀ x y, p x = p y → ∀ F : V ≃ₗ[E] V,
          (T x).trans F = (T y).trans F ∧ (F.trans (T x)).symm = (F.trans (T y)).symm) := by
  classical
  intro B _ r d R j P res act hbase lift _ _ hres ht hn
  let N (i:ℕ) := ∑ a ∈ Finset.range i, d a
  have gen (i:ℕ) (hi:i ≤ r) : ∃ v:Fin (N i) → R i, ∀ A:CommAlgCat.{0} B,
      Function.Bijective (fun x:P i A => fun k => x (v k)) := by
    induction i with
    | zero =>
      have n : N 0 = 0 := by simp [N]
      rw [n]
      refine ⟨Fin.elim0,fun A => ?_⟩
      obtain ⟨x,_,hx⟩ := hbase A
      exact ⟨fun {y z} _ => (hx y trivial).trans (hx z trivial).symm,
        fun _ => ⟨x,funext fun i => i.elim0⟩⟩
    | succ i ih =>
      change i<r at hi
      obtain ⟨v,hv⟩ := ih hi.le
      obtain ⟨s,hs⟩ := lift i hi (R i) (AlgHom.id B _)
      change s.comp (j i) = AlgHom.id B (R i) at hs
      let b (A:CommAlgCat.{0} B) (x:P i A) : P (i+1) A := x.comp s
      have split (A) (x:P i A) : res i A (b A x) = x := by
        change (x.comp s).comp (j i) = x
        rw [AlgHom.comp_assoc,hs,AlgHom.comp_id]
      obtain ⟨u,hu,_⟩ := ht i hi (R (i+1)) (b _ (j i)) (AlgHom.id B _) (split _ _)
      have eq (A) (x:P (i+1) A) :
          act i A (fun k => x (u k)) (b A (res i A x)) = x := by
        have e := hn i hi _ A x u (b _ (j i))
        rw [hu] at e
        exact e.symm
      have ni : N (i+1) = N i + d i := Finset.sum_range_succ _ _
      rw [ni]
      refine ⟨Fin.append (fun k => j i (v k)) u, fun A => ⟨?_,?_⟩⟩
      · intro x y e
        have q : res i A x = res i A y := by
          apply (hv A).1
          funext k
          have z := congrFun e (Fin.castAdd (d i) k)
          dsimp only at z
          rw [Fin.append_left] at z
          exact z
        have t : (fun k => x (u k)) = (fun k => y (u k)) := by
          funext k
          have z := congrFun e (Fin.natAdd (N i) k)
          dsimp only at z
          rw [Fin.append_right] at z
          exact z
        exact (eq A x).symm.trans (by rw [q,t,eq])
      · intro w
        obtain ⟨x,hx⟩ := (hv A).2 fun k => w (Fin.castAdd (d i) k)
        let t := fun k => w (Fin.natAdd (N i) k)
        let y := act i A t (b A x)
        have q : res i A y = x := (hres i hi A t _).trans (split A x)
        have t' : (fun k => y (u k)) = t :=
          (ht i hi A (b A x) y ((split A x).trans q.symm)).unique
            (by have eg := eq A y;rw [q] at eg;exact eg) rfl
        refine ⟨y,?_⟩
        funext z
        refine Fin.addCases (fun k => ?_) (fun k => ?_) z
        · dsimp only
          rw [Fin.append_left]
          exact (congrArg (fun g:P i A => g (v k)) q).trans (congrFun hx k)
        · dsimp only
          rw [Fin.append_right]
          exact congrFun t' k
  have iso (i) (hi:i≤r) : Nonempty (R i ≃ₐ[B] MvPolynomial (Fin (N i)) B) := by
    obtain ⟨v,hv⟩ := gen i hi
    exact JanVertex.free _ _ v hv
  refine ⟨iso,?_⟩
  intro D _ _ S C _ _ _ left right p
  obtain ⟨z⟩ := iso r le_rfl
  let e : S ≃ₐ[D] MvPolynomial (Fin (N r)) D :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=D) (A₁:=D)) z).trans
      (MvPolynomial.algebraTensorAlgEquiv B D)
  refine ⟨fun _ u h => JanVertex.go e u h,?_⟩
  intro E V _ _ _ T hT h x y hp F
  have eq : T x = T y := by
    apply LinearEquiv.ext
    intro w
    obtain ⟨v,hv,_⟩ := JanVertex.go e (⟨fun a => T a w,hT w⟩ : LocallyConstant _ V)
      (fun a => congrArg (fun l:V ≃ₗ[E] V => l w) (h a))
    change T x w = T y w
    exact (hv x).trans ((congrArg v hp).trans (hv y).symm)
  rw [eq]
  exact ⟨rfl,rfl⟩
