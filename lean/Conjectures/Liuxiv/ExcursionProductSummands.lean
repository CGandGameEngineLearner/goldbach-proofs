import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section
namespace Liuxiv.ExcursionProductSummands
open scoped Classical
open PiTensorProduct

variable {k I : Type} [Field k] [Fintype I]
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    {C X : I → Type}
    (T : ∀ i, C i → Module.End k (V i))
    (D : ∀ i, X i → Module.End k (V i))
    (χ : ∀ i, X i → k) (P : ∀ i, Module.End k (V i))

def single (i : I) (f : Module.End k (V i)) :
    Module.End k (PiTensorProduct k V) :=
  PiTensorProduct.map (Function.update (fun j => (1 : Module.End k (V j))) i f)

def factor (i : I) : Submodule k (V i) :=
  (⨅ c, LinearMap.ker (T i c)) ⊓
  (⨅ x, (D i x).maxGenEigenspace (χ i x)) ⊓
  LinearMap.ker (P i - 1)

def joint : Submodule k (PiTensorProduct k V) :=
  (⨅ i, ⨅ c, LinearMap.ker (single i (T i c))) ⊓
  (⨅ i, ⨅ x, (single i (D i x)).maxGenEigenspace (χ i x)) ⊓
  LinearMap.ker (PiTensorProduct.map P - 1)

/- Jihao Liu, 2612.0205v1, Theorem 4.3 (4), pp. 29 and 34.
We follow the coordinate strategy in T000268. Each slice will work for
all endomorphisms of its active factor, without any finiteness condition
on the family of tests. -/

private def act (i : I) : Module.End k (V i) →ₐ[k] Module.End k (PiTensorProduct k V) :=
  AlgHom.ofLinearMap
    { toFun := single i
      map_add' := fun f g => PiTensorProduct.map_update_add _ i f g
      map_smul' := fun c f => PiTensorProduct.map_update_smul _ i c f }
    (by
      change single (V := V) (k := k) i 1 = 1
      unfold single
      rw [Function.update_eq_self, PiTensorProduct.map_one])
    (by
      intro f g
      change single i (f * g) = single i f * single i g
      unfold single
      rw [← PiTensorProduct.map_mul]
      congr 1
      funext j
      by_cases h : j = i
      · subst j
        simp only [Function.update_self]
      · simp only [Function.update_of_ne h, one_mul])

omit [Fintype I] in
private theorem power (i : I) (f : Module.End k (V i)) (μ : k) (n : ℕ) :
    (single i f - μ • 1) ^ n = single i ((f - μ • 1) ^ n) := by
  change (act (V := V) i f - μ • 1) ^ n = act (V := V) i ((f - μ • 1) ^ n)
  rw [map_pow, map_sub, map_smul, map_one]

omit [Fintype I] in
private theorem memFactor (i : I) (u : V i) :
    u ∈ factor T D χ P i ↔
      (∀ c, T i c u = 0) ∧
      (∀ x, ∃ n : ℕ, ((D i x - χ i x • 1) ^ n) u = 0) ∧ P i u = u := by
  simp only [factor, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    Module.End.mem_maxGenEigenspace, LinearMap.sub_apply, one_apply_eq_self,
    sub_eq_zero, and_assoc]

omit [Fintype I] in
private theorem memJoint (z : PiTensorProduct k V) :
    z ∈ joint T D χ P ↔
      (∀ i c, single i (T i c) z = 0) ∧
      (∀ i x, ∃ n : ℕ, single i ((D i x - χ i x • 1) ^ n) z = 0) ∧
      PiTensorProduct.map P z = z := by
  simp only [joint, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    Module.End.mem_maxGenEigenspace, power, LinearMap.sub_apply, one_apply_eq_self,
    sub_eq_zero, and_assoc]

omit [Fintype I] in
private theorem vanish (i : I) (f : Module.End k (V i)) (v : ∀ j, V j) (h : f (v i) = 0) :
    single i f (tprod k v) = 0 := by
  rw [single, map_tprod]
  apply MultilinearMap.map_coord_zero _ i
  simpa only [Function.update_self] using h

omit [Fintype I] in
private theorem pureMem (v : ∀ i, V i) (hv : ∀ i, v i ∈ factor T D χ P i) :
    tprod k v ∈ joint T D χ P := by
  have h := fun i => (memFactor T D χ P i (v i)).mp (hv i)
  refine (memJoint T D χ P _).mpr ⟨fun i c => vanish i _ v ((h i).1 c), ?_, ?_⟩
  · intro i x
    obtain ⟨n, hn⟩ := (h i).2.1 x
    exact ⟨n, vanish i _ v hn⟩
  · rw [map_tprod, show (fun i => P i (v i)) = v from funext fun i => (h i).2.2]

private theorem pureNe (v : ∀ i, V i) (hv : ∀ i, v i ≠ 0) : tprod k v ≠ 0 := by
  let b := fun i => Module.Free.chooseBasis k (V i)
  have he (i : I) : ∃ a, (b i).repr (v i) a ≠ 0 :=
    Finsupp.ne_iff.mp (map_ne_zero_iff _ (b i).repr.injective |>.mpr (hv i))
  choose p hp using he
  have h : (Basis.piTensorProduct b).repr (tprod k v) p ≠ 0 := by
    rw [Basis.piTensorProduct_repr_tprod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  intro hz
  exact h (by rw [hz, map_zero]; rfl)

/- Fix all output coordinates except the one at i. The same vector u
represents this slice after applying any operator f at i. -/
private theorem slice {κ : I → Type} (b : ∀ j, Module.Basis (κ j) k (V j))
    (z : PiTensorProduct k V) (i : I) (p : ∀ j, κ j) :
    ∃ u : V i, ∀ (f : Module.End k (V i)) (a : κ i),
      (Basis.piTensorProduct b).repr (single i f z) (Function.update p i a) =
        (b i).repr (f u) a := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    let d := ∏ j ∈ Finset.univ.erase i, (b j).repr (v j) (p j)
    refine ⟨r • d • v i, fun f a => ?_⟩
    simp only [map_smul, single, map_tprod, Finsupp.smul_apply, smul_eq_mul,
      Basis.piTensorProduct_repr_tprod_apply]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1, one_apply_eq_self]
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨u + v, fun f a => ?_⟩
    simp only [map_add, Finsupp.add_apply, hu, hv]

omit [Fintype I] in
private theorem singleProj (proj : ∀ i, P i * P i = P i)
    (z : PiTensorProduct k V) (hz : PiTensorProduct.map P z = z) (i : I) :
    single i (P i) z = z := by
  have e : single i (P i) * PiTensorProduct.map P = PiTensorProduct.map P := by
    rw [single, ← PiTensorProduct.map_mul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      rw [Function.update_self, proj]
    · rw [Function.update_of_ne h, one_mul]
  calc
    _ = (single i (P i) * PiTensorProduct.map P) z := by rw [mul_apply_eq_comp, hz]
    _ = z := by rw [e, hz]

private theorem fixedSingle (proj : ∀ i, P i * P i = P i)
    (z : PiTensorProduct k V) (hz : z ∈ joint T D χ P) (i : I)
    (A : Module.End k (V i)) (ha : ∀ u ∈ factor T D χ P i, A u = u) :
    single i A z = z := by
  let b := fun j => Module.Free.chooseBasis k (V j)
  apply (Basis.piTensorProduct b).ext_elem
  intro p
  obtain ⟨u, hu⟩ := slice b z i p
  have liftEq (f g : Module.End k (V i)) (hfg : single i f z = single i g z) : f u = g u := by
    apply (b i).ext_elem
    intro a
    rw [← hu f, ← hu g, hfg]
  have liftZero (f : Module.End k (V i)) (hf : single i f z = 0) : f u = 0 := by
    apply (b i).ext_elem
    intro a
    rw [← hu f, hf, map_zero, map_zero]
    rfl
  have h1 : single (V := V) (k := k) i 1 = 1 := map_one (act (V := V) (k := k) i)
  obtain ⟨hT, hD, hP⟩ := (memJoint T D χ P z).mp hz
  have hmem : u ∈ factor T D χ P i := by
    refine (memFactor T D χ P _ _).mpr ⟨fun c => liftZero _ (hT i c), ?_, ?_⟩
    · intro x
      obtain ⟨n, hn⟩ := hD i x
      exact ⟨n, liftZero _ hn⟩
    · exact liftEq (P i) 1 (by rw [h1, one_apply_eq_self, singleProj P proj z hP])
  have he := hu A (p i)
  have hid := hu 1 (p i)
  rw [Function.update_eq_self, ha u hmem] at he
  rw [Function.update_eq_self, h1, one_apply_eq_self, one_apply_eq_self] at hid
  exact he.trans hid.symm

private theorem fixedMap (z : PiTensorProduct k V) (A : ∀ i, Module.End k (V i))
    (ha : ∀ i, single i (A i) z = z) : PiTensorProduct.map A z = z := by
  let F := fun (s : Finset I) (j : I) => if j ∈ s then A j else 1
  have h (s : Finset I) : PiTensorProduct.map (F s) z = z := by
    induction s using Finset.induction_on with
    | empty => simp only [F, Finset.notMem_empty, ite_false, PiTensorProduct.map_one,
        one_apply_eq_self]
    | @insert i s hi ih =>
      have e : PiTensorProduct.map (F (insert i s)) = single i (A i) * PiTensorProduct.map (F s) := by
        rw [single, ← PiTensorProduct.map_mul]
        congr 1
        funext j
        by_cases hji : j = i
        · subst j
          simp [F, hi]
        · simp [F, hji]
      rw [e, mul_apply_eq_comp, ih, ha]
  simpa only [F, Finset.mem_univ, ite_true] using h Finset.univ

/- Reindex the finite support of a tensor basis expansion. -/
private theorem expansion (z : PiTensorProduct k V) :
    ∃ n : ℕ, ∃ v : Fin n → ∀ i, V i, ∃ a : Fin n → k,
      z = ∑ j, a j • tprod k (v j) := by
  let b := fun i => Module.Free.chooseBasis k (V i)
  let B := Basis.piTensorProduct b
  let c := B.repr z
  let e := (Fintype.equivFin ↥c.support).symm
  refine ⟨_, fun j i => b i ((e j).val i), fun j => c (e j).val, ?_⟩
  have h : ∑ p : ↥c.support, c p.val • B p.val = z := by
    rw [Finset.sum_coe_sort c.support (fun p => c p • B p)]
    exact B.linearCombination_repr z
  refine h.symm.trans (Fintype.sum_equiv e.symm _ _ ?_)
  intro p
  simp only [Equiv.apply_symm_apply, B, Basis.piTensorProduct_apply]

private theorem imageEq (proj : ∀ i, P i * P i = P i) :
    let F := fun i => factor T D χ P i
    let inc := PiTensorProduct.map (fun i => (F i).subtype)
    Function.Injective inc ∧ LinearMap.range inc = joint T D χ P := by
  intro F inc
  choose r hr using fun i => (F i).subtype.exists_leftInverse_of_injective (F i).ker_subtype
  have left : Function.LeftInverse (PiTensorProduct.map r) inc := by
    intro y
    change (PiTensorProduct.map r ∘ₗ PiTensorProduct.map (fun i => (F i).subtype)) y = y
    simp only [← PiTensorProduct.map_comp, hr, PiTensorProduct.map_id, LinearMap.id_apply]
  refine ⟨left.injective, le_antisymm ?_ ?_⟩
  · unfold inc
    rw [PiTensorProduct.map_range_eq_span_tprod]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact pureMem T D χ P _ fun i => (v i).property
  · intro z hz
    refine ⟨PiTensorProduct.map r z, ?_⟩
    change (PiTensorProduct.map (fun i => (F i).subtype) ∘ₗ PiTensorProduct.map r) z = z
    rw [← PiTensorProduct.map_comp]
    apply fixedMap
    intro i
    apply fixedSingle T D χ P proj z hz i
    intro u hu
    have hu' := LinearMap.congr_fun (hr i) (⟨u, hu⟩ : F i)
    exact congrArg (F i).subtype hu'

theorem assemble (proj : ∀ i, P i * P i = P i) :
    (∃ e : PiTensorProduct k (fun i => ↥(factor T D χ P i)) ≃ₗ[k] ↥(joint T D χ P),
      ∀ z, (e z).val = PiTensorProduct.map (fun i => (factor T D χ P i).subtype) z) ∧
    (joint T D χ P ≠ ⊥ ↔ ∀ i, factor T D χ P i ≠ ⊥) ∧
    (∀ v : ∀ i, V i, (∀ i, v i ∈ factor T D χ P i) → (∀ i, v i ≠ 0) →
      PiTensorProduct.tprod k v ∈ joint T D χ P ∧ PiTensorProduct.tprod k v ≠ 0) ∧
    ∀ z ∈ joint T D χ P, ∃ n : ℕ, ∃ v : Fin n → ∀ i, V i,
      ∃ a : Fin n → k, (∀ j i, v j i ∈ factor T D χ P i) ∧
      z = ∑ j, a j • PiTensorProduct.tprod k (v j) := by
  let F := fun i => factor T D χ P i
  let inc := PiTensorProduct.map (fun i => (F i).subtype)
  obtain ⟨hinj, heq⟩ := imageEq T D χ P proj
  refine ⟨⟨(LinearEquiv.ofInjective inc hinj).trans (LinearEquiv.ofEq _ _ heq), fun _ => rfl⟩,
    ⟨?_, ?_⟩, fun v hv hn => ⟨pureMem T D χ P v hv, pureNe v hn⟩, ?_⟩
  · intro hj i hbot
    obtain ⟨z, hz, hn⟩ := (Submodule.ne_bot_iff _).mp hj
    have fixed := fixedSingle T D χ P proj z hz i 0 (by
      intro u hu
      rw [hbot, Submodule.mem_bot] at hu
      rw [hu, map_zero])
    have zero : single (V := V) (k := k) i 0 = 0 := map_zero (act (V := V) (k := k) i)
    exact hn (fixed.symm.trans (by rw [zero]; rfl))
  · intro h
    choose v hv hn using fun i => (Submodule.ne_bot_iff _).mp (h i)
    exact (Submodule.ne_bot_iff _).mpr ⟨_, pureMem T D χ P v hv, pureNe v hn⟩
  · intro z hz
    rw [← heq] at hz
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨n, v, a, hv⟩ := expansion y
    refine ⟨n, fun j i => (v j i).val, a, fun j i => (v j i).property, ?_⟩
    rw [hv]
    simp only [map_sum, map_smul, map_tprod, Submodule.subtype_apply]

end Liuxiv.ExcursionProductSummands
end
