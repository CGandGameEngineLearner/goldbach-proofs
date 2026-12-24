import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskAction
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskPartitions
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.BlockDecomposition
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.ShiftedCarryCup
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.SingleSupportedPrime
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.SmallTargetCochains

/-
Adapted from Pablo Soberón's formalization of A. Lopez and P. Soberón,
Asymptotically sharp bounds for the number of Tverberg partitions, arXiv:2612.22686.
SPDX-License-Identifier: Apache-2.0
License: https://www.apache.org/licenses/LICENSE-2.0
Source and license at the exact revision:
https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e
Each named section corresponds to the source file of that name in AsymptoticSierksma.
Changed module boundaries, library interfaces, selected proofs and instances for
the 4.36 environment. The quantitative prime input is furnished separately by
the public SubfishMediumPnt theorem. Only the affine lower bounds are targeted.
-/

/-! ### PrimeCountFromPrimitive -/
section PortPrimeCountFromPrimitive
noncomputable section
namespace AsymptoticSierksma

/-- The finite primitive-to-support interface in any positive top dimension. -/
theorem supported_top_cochain_of_zeroFree_list_primitive
    (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (n : ℕ) (hn : 0< n) {D : Type*} (f : RealSimplex (Fin (n+1)) → D → ℝ)
    (reference : OrderedJoinCochain F H n n)
    (φ : List (Fin (n+1) × H) → F)
    (hinv : ∀ (σ : OrderedJoinFace n (n-1) H), zeroFreeOrderedFace n f (n-1) σ →
      ∀ t : H, φ (σ.translate t).vertexWord = φ σ.vertexWord)
    (hprimitive : ∀ (σ : OrderedJoinFace n n H), zeroFreeOrderedFace n f n σ →
      reference σ = evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    ∃ (u : OrderedJoinCochain F H n n) (v : OrderedJoinCochain F H n (n-1)),
      u = reference - topCoboundary F H n hn v ∧
      ∀ w : Fin (n+1) → H, u (OrderedJoinFace.top w) ≠ 0 →
        SuccessfulColoring (Fin (n+1)) H f w := by
  cases n with
  | zero => omega
  | succ b =>
    simpa only [Nat.succ_sub_one,topCoboundary,
      cochainDegreeEquiv,LinearEquiv.refl_toLinearMap,LinearMap.id_comp] using
      supported_cochain_of_zeroFree_list_primitive F H b f reference φ hinv hprimitive

/-- All finite counting is discharged once the explicitly stated geometric
list primitive has been constructed. This is a conditional theorem, not an
end-to-end assertion of the primitive's existence. -/
theorem prime_count_of_zeroFree_list_primitive (p k : ℕ) [Fact p.Prime]
    (hp : 2< p) (hk : 0< k) {D : Type*}
    (f : RealSimplex (Fin (2*k+1)) → D → ℝ)
    (φ : List (Fin (2*k+1) × ZMod p) → ZMod p)
    (hinv : ∀ (σ : OrderedJoinFace (2*k) (2*k-1) (ZMod p)),
      zeroFreeOrderedFace (2*k) f (2*k-1) σ →
      ∀ t : ZMod p, φ (σ.translate t).vertexWord = φ σ.vertexWord)
    (hprimitive : ∀ (σ : OrderedJoinFace (2*k) (2*k) (ZMod p)),
      zeroFreeOrderedFace (2*k) f (2*k) σ →
      carryCupCoefficient p k σ.colors =
        evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    p^(2*k) ≤ 4^(2*k) * (Nat.factorial (p-1) *
      (successfulColoringPartitions (0 : Fin (2*k+1)) (0 : ZMod p)
        (SuccessfulColoring (Fin (2*k+1)) (ZMod p) f)).card) := by
  obtain ⟨u,v,hu,hs⟩ := supported_top_cochain_of_zeroFree_list_primitive
    (ZMod p) (ZMod p) (2*k) (Nat.mul_pos (Nat.succ_pos 1) hk) f
    (carryCupCochain p k) φ hinv hprimitive
  have hb := prime_partition_count_of_supported_cochain p k hp hk f u 1 one_ne_zero
    (by
      refine ⟨-v, ?_⟩
      rw [map_neg,one_smul]
      simpa only [sub_eq_add_neg] using hu)
    (fun w => hs (Fin.cons 0 w))
  apply (nat_rank_bound_iff_rational p (2*k) _).mpr
  simpa only [Nat.cast_mul] using hb

end AsymptoticSierksma
end
end PortPrimeCountFromPrimitive

/-! ### PrimeSierksma -/
section PortPrimeSierksma
/-! The continuous prime-case count, using the constructed zero-free primitive. -/

noncomputable section
namespace AsymptoticSierksma

/-- End-to-end bound in an explicitly even top dimension. No supported
representative or cohomology hypothesis is assumed. -/
theorem continuous_prime_count_even (p k : ℕ) [Fact p.Prime] (hp : 2< p)
    {D : Type*} [Fintype D]
    (hdim : 2*(k+1)=Fintype.card (Option D)*(p-1))
    (f : RealSimplex (Fin (2*(k+1)+1)) → D → ℝ) (hf : Continuous f) :
    p^(2*(k+1)) ≤ 4^(2*(k+1)) * (Nat.factorial (p-1) *
      (successfulColoringPartitions (0 : Fin (2*(k+1)+1)) (0 : ZMod p)
        (SuccessfulColoring (Fin (2*(k+1)+1)) (ZMod p) f)).card) := by
  classical
  have hcell {q : ℕ} (σ : OrderedJoinFace (2*(k+1)) q (ZMod p))
      (hσ : zeroFreeOrderedFace (2*(k+1)) f q σ) :
      IsOrderedComplexWord (zeroFreeComplex (Fin (2*(k+1)+1)) (ZMod p) f) σ.vertexWord := by
    refine ⟨σ.vertexWord_nodup,Or.inr ?_⟩
    change σ.vertexSet ∈ zeroFreeComplex (Fin (2*(k+1)+1)) (ZMod p) f at hσ
    convert hσ using 1
    ext v
    simp [OrderedJoinFace.vertexSet]
  obtain ⟨φ,hinv,hprimitive⟩ := exists_zeroFree_list_carry_primitive
    (Fin (2*(k+1)+1)) D p k hdim f hf
  apply prime_count_of_zeroFree_list_primitive p (k+1) hp (by omega) f φ
  · intro σ hσ t
    rw [OrderedJoinFace.vertexWord_translate]
    have hi := hinv (Multiplicative.ofAdd t) σ.vertexWord
      (by simp; omega) (hcell σ hσ)
    simpa [colorVertex_smul,add_comm] using hi
  · intro σ hσ
    rw [←listCarryCochain_vertexWord]
    exact hprimitive σ.vertexWord σ.vertexWord_length (hcell σ hσ)

end AsymptoticSierksma
end
end PortPrimeSierksma

/-! ### PartitionRelabel -/
section PortPartitionRelabel
noncomputable section
namespace AsymptoticSierksma

/-- Relabeling colors retains exactly the same blocks of original labels. -/
theorem coloringPartition_equiv {I C D : Type*} (e : C ≃ D) (c : I→ C) :
    coloringPartition (e ∘ c) = coloringPartition c := by
  apply Setoid.ext
  intro i j
  exact e.injective.eq_iff

/-- Equality of the actual sets of partitions under a root-preserving color
bijection and the corresponding relabeling of the success predicate. -/
theorem successfulColoringPartitions_equiv {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] (i₀ : I) (c₀ : C) (d₀ : D)
    (e : C≃D) (he : e c₀=d₀)
    (SC : (I→ C)→ Prop) (SD : (I→ D)→ Prop)
    (hS : ∀c,SC c ↔ SD (e ∘ c)) :
    successfulColoringPartitions i₀ c₀ SC = successfulColoringPartitions i₀ d₀ SD := by
  classical
  ext P
  simp only [successfulColoringPartitions,Finset.mem_image]
  constructor
  · rintro ⟨c,hc,hP⟩
    refine ⟨e ∘ c,?_,(coloringPartition_equiv e c).trans hP⟩
    simp only [rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and] at hc ⊢
    exact ⟨by simp [Function.comp_apply,hc.1,he],(hS c).mp hc.2⟩
  · rintro ⟨d,hd,hP⟩
    refine ⟨e.symm ∘ d,?_,(coloringPartition_equiv e.symm d).trans hP⟩
    simp only [rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and] at hd ⊢
    refine ⟨?_,(hS (e.symm ∘ d)).mpr ?_⟩
    · simp [Function.comp_apply,hd.1,←he]
    · simpa only [Function.comp_def,e.apply_symm_apply] using hd.2

/-- Common-image points are transported by the inverse color bijection;
original vertex labels and their actual blocks remain fixed. -/
theorem SuccessfulColoring.equiv_iff {I C D Y : Type*}
    [Fintype I] [Fintype C] [Fintype D]
    (f : RealSimplex I→ Y) (e : C≃D) (c : I→ C) :
    SuccessfulColoring I C f c ↔ SuccessfulColoring I D f (e ∘ c) := by
  constructor
  · rintro ⟨x,hx,hf⟩
    refine ⟨fun d=>x (e.symm d),?_,fun d d'=>hf _ _⟩
    intro d i hi
    apply hx (e.symm d) i
    intro h
    exact hi (by simp [Function.comp_apply,h])
  · rintro ⟨x,hx,hf⟩
    refine ⟨fun c=>x (e c),?_,fun c c'=>hf _ _⟩
    intro d i hi
    exact hx (e d) i (fun he=>hi (e.injective he))

/-- The partition finsets themselves, not just their cardinalities, are
independent of the names and representation of the color type. -/
theorem geometric_partitions_equiv {I C D Y : Type*}
    [Fintype I] [Fintype C] [Fintype D]
    (f : RealSimplex I→ Y) (i₀ : I) (c₀ : C) (d₀ : D)
    (e : C≃D) (he : e c₀=d₀) :
    successfulColoringPartitions i₀ c₀ (SuccessfulColoring I C f) =
      successfulColoringPartitions i₀ d₀ (SuccessfulColoring I D f) :=
  successfulColoringPartitions_equiv i₀ c₀ d₀ e he _ _
    (fun c=>SuccessfulColoring.equiv_iff f e c)

/-- Changing the distinguished root color also retains the exact partition set. -/
theorem geometric_partitions_root_color {I C Y : Type*} [Fintype I] [Fintype C]
    (f : RealSimplex I→ Y) (i₀ : I) (c₀ d₀ : C) :
    successfulColoringPartitions i₀ c₀ (SuccessfulColoring I C f) =
      successfulColoringPartitions i₀ d₀ (SuccessfulColoring I C f) := by
  classical
  exact geometric_partitions_equiv f i₀ c₀ d₀ (Equiv.swap c₀ d₀) (by simp)

/-- A finite color type can be identified with `Fin r` while sending any
specified root color to zero. -/
def rootedColorEquivFin {C : Type*} [Fintype C] (c₀ : C)
    (r : ℕ) [NeZero r] (hcard : Fintype.card C=r) : C≃Fin r :=
  let e := Fintype.equivFinOfCardEq hcard
  e.trans (Equiv.swap (e c₀) 0)

@[simp] theorem rootedColorEquivFin_root {C : Type*} [Fintype C] (c₀ : C)
    (r : ℕ) [NeZero r] (hcard : Fintype.card C=r) :
    rootedColorEquivFin c₀ r hcard c₀=0 := by
  simp [rootedColorEquivFin]

/-- Canonical comparison to the original-label partition set using `Fin r`. -/
theorem geometric_partitions_fin {I C Y : Type*} [Fintype I] [Fintype C]
    (f : RealSimplex I→ Y) (i₀ : I) (c₀ : C) (r : ℕ) [NeZero r]
    (hcard : Fintype.card C=r) :
    successfulColoringPartitions i₀ c₀ (SuccessfulColoring I C f) =
      successfulColoringPartitions i₀ (0:Fin r) (SuccessfulColoring I (Fin r) f) :=
  geometric_partitions_equiv f i₀ c₀ 0 (rootedColorEquivFin c₀ r hcard)
    (rootedColorEquivFin_root c₀ r hcard)

end AsymptoticSierksma
end
end PortPartitionRelabel

/-! ### PrimePowerDegrees -/
section PortPrimePowerDegrees
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual coordinate dimensions in the prime-power representation. -/
def manuscriptDegrees (p k d : ℕ) (i : Fin k) : ℕ := (d+1)*(p-1)*p^i.val

/-- The half-degrees of the winding cup powers at an odd prime. -/
def manuscriptHalfDegrees (p k d : ℕ) (i : Fin k) : ℕ := (d+1)*((p-1)/2)*p^i.val

/-- Integral geometric series, including `p=1` and an empty coordinate set. -/
theorem sum_pred_mul_pow (p k : ℕ) (hp : 1≤ p) :
    (∑ i : Fin k,(p-1)*p^i.val)=p^k-1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,pow_succ]
    have hpk : 1≤ p^k := one_le_pow₀ hp
    have hp' : p-1+1=p := Nat.sub_add_cancel hp
    have hpk' : p^k-1+1=p^k := Nat.sub_add_cancel hpk
    have hprod : 1≤ p^k*p := by simpa using Nat.mul_le_mul hpk hp
    have hprod' := Nat.sub_add_cancel hprod
    nlinarith

/-- The factor dimensions sum to the original deleted-join dimension. -/
theorem sum_manuscriptDegrees (p k d : ℕ) (hp : 1≤ p) :
    (∑ i,manuscriptDegrees p k d i)=(p^k-1)*(d+1) := by
  simp only [manuscriptDegrees,mul_assoc,←Finset.mul_sum,sum_pred_mul_pow p k hp]
  exact Nat.mul_comm _ _

theorem manuscriptDegrees_pos (p k d : ℕ) (hp : 2≤ p) (i : Fin k) :
    0< manuscriptDegrees p k d i := by
  unfold manuscriptDegrees
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos d) (by omega)) (pow_pos (by omega) _)

/-- The odd coordinate dimensions are twice exactly the displayed cup degrees. -/
theorem twice_manuscriptHalfDegrees (p k d : ℕ) [Fact p.Prime] (hp : 2< p) :
    (fun i=>2*manuscriptHalfDegrees p k d i)=manuscriptDegrees p k d := by
  funext i
  have he := prime_top_dimension_even p 0 hp
  simp only [Nat.zero_add,Nat.mul_one] at he
  simp only [manuscriptHalfDegrees,manuscriptDegrees]
  calc
    2*((d+1)*((p-1)/2)*p^i.val) = (d+1)*(2*((p-1)/2))*p^i.val := by ring
    _ = _ := by rw [he]

/-- The odd cup factors have exactly the required total top dimension. -/
theorem sum_twice_manuscriptHalfDegrees (p k d : ℕ) [Fact p.Prime] (hp : 2< p) :
    (∑ i,2*manuscriptHalfDegrees p k d i)=(p^k-1)*(d+1) := by
  rw [twice_manuscriptHalfDegrees p k d hp]
  exact sum_manuscriptDegrees p k d (by omega)

theorem manuscriptHalfDegrees_pos (p k d : ℕ) (hp : 2< p) (i : Fin k) :
    0< manuscriptHalfDegrees p k d i := by
  unfold manuscriptHalfDegrees
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos d) (by omega)) (pow_pos (by omega) _)

/-- The binary sign degrees are exactly `(d+1)2^i`, with no parity restriction. -/
theorem manuscriptDegrees_two (k d : ℕ) :
    manuscriptDegrees 2 k d = fun i=>(d+1)*2^i.val := by
  funext i
  simp [manuscriptDegrees]

end AsymptoticSierksma
end PortPrimePowerDegrees

/-! ### ProductCochains -/
section PortProductCochains
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

/-- Finite face data are precisely their increasing positions and colors. -/
def orderedJoinFaceEquiv (N q : ℕ) (H : Type*) :
    OrderedJoinFace N q H ≃ (Fin (q+1) ↪o Fin (N+1)) × (Fin (q+1) → H) where
  toFun σ := (σ.positions,σ.colors)
  invFun t := ⟨t.1,t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (N q : ℕ) (H : Type*) [Fintype H] : Fintype (OrderedJoinFace N q H) :=
  Fintype.ofEquiv _ (orderedJoinFaceEquiv N q H).symm

/-- The unique representative of a face orbit whose first vertex has color zero. -/
abbrev RootedJoinFace (N q : ℕ) (H : Type*) [AddCommGroup H] :=
  {σ : OrderedJoinFace N q H // σ.colors 0 = 0}

instance (N q : ℕ) (H : Type*) [AddCommGroup H] [Fintype H] :
    Fintype (RootedJoinFace N q H) := by
  classical
  unfold RootedJoinFace
  infer_instance

/-- Normalize an actual face by translating its first color to zero. -/
def normalizeJoinFace {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N q H) : RootedJoinFace N q H :=
  ⟨σ.translate (-σ.colors 0), by simp⟩

@[simp]
theorem normalizeJoinFace_translate {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N q H) (t : H) : normalizeJoinFace (σ.translate t) = normalizeJoinFace σ := by
  apply Subtype.ext
  apply OrderedJoinFace.ext
  · rfl
  · funext i
    simp [normalizeJoinFace, OrderedJoinFace.translate]

@[simp]
theorem normalizeJoinFace_rooted {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : RootedJoinFace N q H) : normalizeJoinFace σ.val = σ := by
  apply Subtype.ext
  simp [normalizeJoinFace, σ.property]

/-- Orbit cochains are all functions on the canonical rooted orbit cells. -/
def cochainRootEquiv (F H : Type*) [Field F] [AddCommGroup H] (N q : ℕ) :
    OrderedJoinCochain F H N q ≃ₗ[F] (RootedJoinFace N q H → F) where
  toFun u σ := u σ.val
  invFun f := ⟨fun σ => f (normalizeJoinFace σ), by intro σ t; simp⟩
  left_inv u := by
    apply Subtype.ext
    funext σ
    exact u.property σ (-σ.colors 0)
  right_inv f := by funext σ; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual product cells are tuples of ordered quotient-factor cells. -/
abbrev ProductJoinCell {I : Type*} (N q : I → ℕ) (H : Type*) :=
  ∀ i, OrderedJoinFace (N i) (q i) H

/-- All cochains on product orbit cells, represented as invariant tuple-functions. -/
def productJoinCochains (F H I : Type*) [Field F] [AddCommGroup H]
    (N q : I → ℕ) : Submodule F (ProductJoinCell N q H → F) := by
  refine ⟨⟨⟨{u | ∀ σ (t : I → H), u (fun i => (σ i).translate (t i)) = u σ}, ?_⟩, ?_⟩, ?_⟩
  · intro u v hu hv σ t
    change u (fun i => (σ i).translate (t i))+v (fun i => (σ i).translate (t i))=u σ+v σ
    rw [hu σ t,hv σ t]
  · simp
  · intro c u hu σ t
    change c•u (fun i => (σ i).translate (t i))=c•u σ
    rw [hu σ t]

abbrev ProductJoinCochain (F H I : Type*) [Field F] [AddCommGroup H] (N q : I → ℕ) :=
  ↥(productJoinCochains F H I N q)

instance (F H I : Type*) [Field F] [AddCommGroup H] (N q : I → ℕ) :
    CoeFun (ProductJoinCochain F H I N q) (fun _ => ProductJoinCell N q H → F) := ⟨fun u => u.val⟩

/-- Every invariant product cochain is an arbitrary function on tuples of
rooted orbit cells; no decomposability hypothesis is imposed. -/
def productCochainRootEquiv (F H I : Type*) [Field F] [AddCommGroup H] (N q : I → ℕ) :
    ProductJoinCochain F H I N q ≃ₗ[F] ((∀ i,RootedJoinFace (N i) (q i) H) → F) where
  toFun u σ := u (fun i => (σ i).val)
  invFun f := ⟨fun σ => f (fun i=>normalizeJoinFace (σ i)), by intro σ t; simp⟩
  left_inv u := by
    apply Subtype.ext
    funext σ
    exact u.property σ (fun i=>-(σ i).colors 0)
  right_inv f := by funext σ; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical delta-function basis on orbit cells. -/
def orderedJoinCochainBasis (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (N q : ℕ) : Module.Basis (RootedJoinFace N q H) F (OrderedJoinCochain F H N q) :=
  Module.Basis.ofEquivFun (cochainRootEquiv F H N q)

/-- Full finite-cell tensor comparison: the tensor product of factor
cochain spaces is equivalent to ALL invariant functions on product cells. -/
def productCochainEquiv (F H I : Type*) [Field F] [AddCommGroup H] [Fintype H]
    [Fintype I] [DecidableEq I] (N q : I → ℕ) :
    (⨂[F] i, OrderedJoinCochain F H (N i) (q i)) ≃ₗ[F] ProductJoinCochain F H I N q :=
  (Basis.piTensorProduct (fun i => orderedJoinCochainBasis F H (N i) (q i))).equivFun.trans
    (productCochainRootEquiv F H I N q).symm

/-- Under the full comparison, a pure cochain tensor evaluates by the
ordinary product of its factor face values. -/
theorem productCochainEquiv_tprod (F H I : Type*) [Field F] [AddCommGroup H] [Fintype H]
    [Fintype I] [DecidableEq I] (N q : I → ℕ)
    (u : ∀ i,OrderedJoinCochain F H (N i) (q i)) (σ : ProductJoinCell N q H) :
    productCochainEquiv F H I N q (PiTensorProduct.tprod F u) σ = ∏ i,u i (σ i) := by
  simp only [productCochainEquiv, LinearEquiv.trans_apply, productCochainRootEquiv,
    LinearEquiv.coe_symm_mk, Module.Basis.equivFun_apply,
    Basis.piTensorProduct_repr_tprod_apply]
  apply Finset.prod_congr rfl
  intro i hi
  change (orderedJoinCochainBasis F H (N i) (q i)).repr (u i) (normalizeJoinFace (σ i)) = _
  simp [orderedJoinCochainBasis, Module.Basis.ofEquivFun, cochainRootEquiv, normalizeJoinFace]
  exact (u i).property _ _

end AsymptoticSierksma
end
end PortProductCochains

/-! ### PartialNorm -/
section PortPartialNorm
/-! A norm in one tensor factor is killed without any invariance condition
on the other factors, including arbitrary (not necessarily pure) errors. -/


noncomputable section
open scoped TensorProduct
namespace AsymptoticSierksma
variable {R I : Type*} [CommSemiring R] [DecidableEq I]
  {M N : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]

/-- Apply an endomorphism in exactly one factor. -/
def tensorPartialMap (i : I) (T : M i →ₗ[R] M i) :
    (⨂[R] j, M j) →ₗ[R] (⨂[R] j, M j) :=
  PiTensorProduct.map (Function.update (fun j => LinearMap.id : ∀ j, M j →ₗ[R] M j) i T)

/-- Killing a factor kills the entire corresponding single-factor-norm operator. -/
theorem piTensorMap_comp_partial_eq_zero (L : ∀ j, M j →ₗ[R] N j)
    (i : I) (T : M i →ₗ[R] M i) (h : (L i).comp T = 0) :
    (PiTensorProduct.map L).comp (tensorPartialMap i T) = 0 := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    tensorPartialMap, PiTensorProduct.map_tprod, LinearMap.zero_apply]
  apply (PiTensorProduct.tprod R).map_coord_zero i
  simpa only [Function.update_self, LinearMap.comp_apply, LinearMap.zero_apply]
    using LinearMap.congr_fun h (v i)

/-- The whole image of a one-factor norm lies in the product evaluator's
kernel. Other tensor factors are completely unrestricted. -/
theorem partialNorm_range_le_ker (L : ∀ j, M j →ₗ[R] N j)
    (i : I) (T : M i →ₗ[R] M i) (h : (L i).comp T = 0) :
    LinearMap.range (tensorPartialMap i T) ≤ LinearMap.ker (PiTensorProduct.map L) := by
  rintro z ⟨x,rfl⟩
  exact LinearMap.congr_fun (piTensorMap_comp_partial_eq_zero L i T h) x

/-- All sums of single-factor-norm images are killed by the same evaluator. -/
theorem partialNorm_iSup_le_ker (L : ∀ j, M j →ₗ[R] N j)
    (T : ∀ i, M i →ₗ[R] M i) (h : ∀ i, (L i).comp (T i) = 0) :
    (⨆ i, LinearMap.range (tensorPartialMap i (T i))) ≤
      LinearMap.ker (PiTensorProduct.map L) := by
  exact iSup_le (fun i => partialNorm_range_le_ker L i (T i) (h i))

end AsymptoticSierksma
end
end PortPartialNorm

/-! ### ProductRoot -/
section PortProductRoot
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable (F H I : Type*) [Field F] [AddCommGroup H] [Fintype H]
  [Fintype I] [DecidableEq I] (n : I → ℕ)

/-- Rooting an arbitrary product-cell cochain is the explicit sum over
all rooted factor words in the genuine tensor product of factor spaces. -/
def productRoot : ProductJoinCochain F H I n n →ₗ[F]
    (⨂[F] i, ColorTensor F (Fin (n i)) H) where
  toFun u := ∑ w : ∀ i, Fin (n i) → H,
    u (fun i => OrderedJoinFace.top (Fin.cons (0:H) (w i))) •
      PiTensorProduct.tprod F (fun i => wordTensor F (Fin (n i)) H (w i))
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

@[simp]
theorem productRoot_apply (u : ProductJoinCochain F H I n n) :
    productRoot F H I n u = ∑ w : ∀ i, Fin (n i) → H,
      u (fun i => OrderedJoinFace.top (Fin.cons (0:H) (w i))) •
        PiTensorProduct.tprod F (fun i => wordTensor F (Fin (n i)) H (w i)) := rfl

/-- The explicit rooting agrees with the tensor product of the certified
factor root maps on every cochain, by the full finite-cell comparison. -/
theorem productRoot_comp_equiv :
    (productRoot F H I n).comp (productCochainEquiv F H I n n).toLinearMap =
      PiTensorProduct.map (fun i => rootedTensor F H (n i)) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro u
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, productRoot_apply, productCochainEquiv_tprod,
    PiTensorProduct.map_tprod, rootedTensor_apply]
  rw [(PiTensorProduct.tprod F).map_sum]
  simp only [MultilinearMap.map_smul_univ, RingHom.id_apply]

section Range
variable {F I} {A M : I → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, Module F (A i)]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module F (M i)]

omit [Fintype I] in
/-- A pointwise image condition in one factor puts the full tensor map
inside the corresponding single-factor image, for arbitrary tensors. -/
theorem tensorMap_range_le_partial (L : ∀ i, A i →ₗ[F] M i) (i : I) (T : M i →ₗ[F] M i)
    (h : ∀a,L i a ∈ LinearMap.range T) :
    LinearMap.range (PiTensorProduct.map L) ≤ LinearMap.range (tensorPartialMap i T) := by
  rintro z ⟨x,rfl⟩
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c a =>
    obtain ⟨y,hy⟩ := h (a i)
    rw [map_smul]
    apply Submodule.smul_mem
    refine ⟨PiTensorProduct.tprod F (Function.update (fun j=>L j (a j)) i y), ?_⟩
    simp only [tensorPartialMap, PiTensorProduct.map_tprod]
    congr 1
    funext j
    by_cases hj : j=i
    · subst j; simpa using hy
    · simp [Function.update_of_ne hj]
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

end Range

/-- A codimension-one product cell is deficient in exactly one factor. -/
def productDeficientDegree (i : I) : I → ℕ := Function.update n i (n i-1)

/-- The actual factor differential, with identity maps in every other
factor. Degree equalities perform only transparent index transports. -/
def productFactorCoboundary (hn : ∀i,0< n i) (i j : I) :
    OrderedJoinCochain F H (n j) (productDeficientDegree I n i j) →ₗ[F]
      OrderedJoinCochain F H (n j) (n j) :=
  if h : j=i then
    (topCoboundary F H (n j) (hn j)).comp
      (cochainDegreeEquiv F H (n j) (by simp [productDeficientDegree,h])).toLinearMap
  else
    (cochainDegreeEquiv F H (n j) (by simp [productDeficientDegree,Function.update_of_ne h])).toLinearMap

/-- One unsigned component of the product-cell differential, on ALL
invariant tuple-function cochains via the certified finite-cell equivalence. -/
def productCoboundaryAt (hn : ∀i,0< n i) (i : I) :
    ProductJoinCochain F H I n (productDeficientDegree I n i) →ₗ[F]
      ProductJoinCochain F H I n n :=
  (productCochainEquiv F H I n n).toLinearMap.comp
    ((PiTensorProduct.map (productFactorCoboundary F H I n hn i)).comp
      (productCochainEquiv F H I n (productDeficientDegree I n i)).symm.toLinearMap)

/-- The precise sum of single-factor norm images, with no invariance requirement
on any other factor of an error tensor. -/
def productRootErrors : Submodule F (⨂[F] i,ColorTensor F (Fin (n i)) H) :=
  ⨆ i, LinearMap.range (tensorPartialMap i (∑ t:H,colorTensorTranslation F H (Fin (n i)) t))

/-- Rooting the differential in one actual product factor lands in that
factor's genuine single-factor-norm image, even for arbitrary product cochains. -/
theorem productRoot_coboundaryAt_mem (hn : ∀i,0< n i) (i : I)
    (v : ProductJoinCochain F H I n (productDeficientDegree I n i)) :
    productRoot F H I n (productCoboundaryAt F H I n hn i v) ∈
      LinearMap.range (tensorPartialMap i (∑ t:H,colorTensorTranslation F H (Fin (n i)) t)) := by
  let L := fun j => (rootedTensor F H (n j)).comp (productFactorCoboundary F H I n hn i j)
  have hi : ∀ a,L i a ∈ LinearMap.range (∑ t:H,colorTensorTranslation F H (Fin (n i)) t) := by
    intro a
    obtain ⟨z,hz⟩ := rooted_topCoboundary_is_norm F H (n i) (hn i)
      (cochainDegreeEquiv F H (n i) (by simp [productDeficientDegree]) a)
    exact ⟨z,by simpa [L,productFactorCoboundary,LinearMap.comp_apply,LinearMap.sum_apply] using hz.symm⟩
  have hm := tensorMap_range_le_partial L i _ hi
  let x := (productCochainEquiv F H I n (productDeficientDegree I n i)).symm v
  have he : productRoot F H I n (productCoboundaryAt F H I n hn i v) =
      (PiTensorProduct.map L) x := by
    change (productRoot F H I n)
      ((productCochainEquiv F H I n n) ((PiTensorProduct.map (productFactorCoboundary F H I n hn i)) x)) = _
    have hc := LinearMap.congr_fun (productRoot_comp_equiv F H I n)
      ((PiTensorProduct.map (productFactorCoboundary F H I n hn i)) x)
    refine hc.trans ?_
    exact LinearMap.congr_fun (PiTensorProduct.map_comp (fun j=>rootedTensor F H (n j))
      (productFactorCoboundary F H I n hn i)).symm x
  rw [he]
  exact hm ⟨x,rfl⟩

/-- A single actual factor coboundary gives an allowed product-root error. -/
theorem productRoot_coboundaryAt_mem_errors (hn : ∀i,0< n i) (i : I)
    (v : ProductJoinCochain F H I n (productDeficientDegree I n i)) :
    productRoot F H I n (productCoboundaryAt F H I n hn i v) ∈ productRootErrors F H I n :=
  (le_iSup (fun j => LinearMap.range (tensorPartialMap j
    (∑ t:H,colorTensorTranslation F H (Fin (n j)) t))) i)
    (productRoot_coboundaryAt_mem F H I n hn i v)

/-- The usual product orientation sign preceding the deficient factor. -/
def productKoszulSign (F : Type*) [Field F] (k : ℕ) (n : Fin k → ℕ) (i : Fin k) : F :=
  (-1 : F)^(∑ j : Fin k, if j < i then n j else 0)

/-- The genuine signed codimension-one differential for product cells.
Its domain includes arbitrary invariant cochains in every deficient position. -/
def productTopCoboundary (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (k : ℕ) (n : Fin k → ℕ) (hn : ∀i,0< n i) :
    (∀i,ProductJoinCochain F H (Fin k) n (productDeficientDegree (Fin k) n i)) →ₗ[F]
      ProductJoinCochain F H (Fin k) n n where
  toFun v := ∑ i, productKoszulSign F k n i • productCoboundaryAt F H (Fin k) n hn i (v i)
  map_add' _ _ := by simp [smul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i hi
    exact smul_comm _ _ _

/-- Rooting any genuine signed product coboundary lands in the precise
sum of single-factor norm images, without additional invariance assumptions. -/
theorem productRoot_coboundary_mem_errors (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (k : ℕ) (n : Fin k → ℕ) (hn : ∀i,0< n i)
    (v : ∀i,ProductJoinCochain F H (Fin k) n (productDeficientDegree (Fin k) n i)) :
    productRoot F H (Fin k) n (productTopCoboundary F H k n hn v) ∈
      productRootErrors F H (Fin k) n := by
  change productRoot F H (Fin k) n
    (∑ i, productKoszulSign F k n i • productCoboundaryAt F H (Fin k) n hn i (v i)) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul]
  exact Submodule.smul_mem _ _ (productRoot_coboundaryAt_mem_errors F H (Fin k) n hn i (v i))

/-- Product reference cochains root to the tensor product of their actual roots. -/
theorem productRoot_reference (u : ∀i,OrderedJoinCochain F H (n i) (n i)) :
    productRoot F H I n (productCochainEquiv F H I n n (PiTensorProduct.tprod F u)) =
      PiTensorProduct.tprod F (fun i=>rootedTensor F H (n i) (u i)) := by
  have h := LinearMap.congr_fun (productRoot_comp_equiv F H I n) (PiTensorProduct.tprod F u)
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,PiTensorProduct.map_tprod] using h

end AsymptoticSierksma
end
end PortProductRoot

/-! ### ProductEvaluation -/
section PortProductEvaluation
/-! Products of the same certified factor evaluators, including word ranks and single-factor norms. -/


noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
  {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- Matrix of a tensor product in the actual dependent product basis. -/
def dependentTensorMatrix (A : ∀ i, Matrix (α i) (α i) F) : Matrix (∀ i, α i) (∀ i, α i) F :=
  fun x y => ∏ i, A i (x i) (y i)

/-- Entry evaluation is a linear map. -/
def matrixEntry {J : Type*} (x y : J) : Matrix J J F →ₗ[F] F where
  toFun A := A x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The tensor matrix is multilinear in its matrix factors. -/
def dependentTensorMatrixMultilinear :
    MultilinearMap (RingHom.id F) (fun i => Matrix (α i) (α i) F) (Matrix (∀ i, α i) (∀ i, α i) F) :=
  MultilinearMap.pi fun x => MultilinearMap.pi fun y =>
    (MultilinearMap.mkPiAlgebra F I F).compLinearMap (fun i => matrixEntry (x i) (y i))

@[simp] theorem dependentTensorMatrixMultilinear_apply (A : ∀ i, Matrix (α i) (α i) F) :
    dependentTensorMatrixMultilinear A = dependentTensorMatrix A := rfl

/-- The tensor product of identities is the identity, including an empty factor set. -/
@[simp] theorem dependentTensorMatrix_one :
    dependentTensorMatrix (fun i => (1 : Matrix (α i) (α i) F)) = 1 := by
  classical
  ext x y
  simp only [dependentTensorMatrix, Matrix.one_apply]
  by_cases h : x=y
  · subst y
    simp
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- A rank-at-most-one matrix is an actual outer product. Zero matrices and
zero-dimensional index sets are included. -/
theorem matrix_eq_vecMulVec_of_rank_le_one {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J F) (hA : A.rank ≤ 1) :
    ∃ u v : J → F, A = Matrix.vecMulVec u v := by
  have hr : Module.finrank F (LinearMap.range A.mulVecLin) ≤ 1 := hA
  obtain ⟨u,hu⟩ := (finrank_le_one_iff (K:=F) (V:=LinearMap.range A.mulVecLin)).mp hr
  have hcol (j : J) : (fun i => A i j) ∈ LinearMap.range A.mulVecLin := by
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  choose v hv using fun j => hu ⟨fun i => A i j, hcol j⟩
  refine ⟨u.val,v,?_⟩
  ext i j
  have h := congrArg (fun z : LinearMap.range A.mulVecLin => z.val i) (hv j)
  simpa only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    mul_comm] using h.symm

/-- Tensoring any finite family of rank-at-most-one matrices still has rank
at most one; the proof uses actual outer-product factorizations. -/
theorem dependentTensorMatrix_rank_le_one (A : ∀ i, Matrix (α i) (α i) F)
    (hA : ∀ i, (A i).rank ≤ 1) : (dependentTensorMatrix A).rank ≤ 1 := by
  choose u v huv using fun i => matrix_eq_vecMulVec_of_rank_le_one (A i) (hA i)
  have he : dependentTensorMatrix A =
      Matrix.vecMulVec (fun x => ∏ i, u i (x i)) (fun y => ∏ i, v i (y i)) := by
    ext x y
    simp only [dependentTensorMatrix, huv, Matrix.vecMulVec_apply, Finset.prod_mul_distrib]
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

variable {M : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module F (M i)]

/-- A single product evaluator built from the same fixed factor maps. -/
def productMatrixEvaluation (E : ∀ i, M i →ₗ[F] Matrix (α i) (α i) F) :
    (⨂[F] i, M i) →ₗ[F] Matrix (∀ i, α i) (∀ i, α i) F :=
  (PiTensorProduct.lift dependentTensorMatrixMultilinear).comp (PiTensorProduct.map E)

@[simp] theorem productMatrixEvaluation_tprod
    (E : ∀ i, M i →ₗ[F] Matrix (α i) (α i) F) (x : ∀ i, M i) :
    productMatrixEvaluation E (PiTensorProduct.tprod F x) =
      dependentTensorMatrix (fun i => E i (x i)) := by
  simp [productMatrixEvaluation]

/-- The product reference is sent to the identity. -/
theorem productMatrixEvaluation_reference
    (E : ∀ i, M i →ₗ[F] Matrix (α i) (α i) F) (reference : ∀ i, M i)
    (href : ∀ i, E i (reference i) = 1) :
    productMatrixEvaluation E (PiTensorProduct.tprod F reference) = 1 := by
  simp only [productMatrixEvaluation_tprod, href, dependentTensorMatrix_one]

/-- Every word in the product expansion contributes rank at most one. -/
theorem productMatrixEvaluation_word_rank
    (E : ∀ i, M i →ₗ[F] Matrix (α i) (α i) F) (x : ∀ i, M i)
    (hx : ∀ i, (E i (x i)).rank ≤ 1) :
    (productMatrixEvaluation E (PiTensorProduct.tprod F x)).rank ≤ 1 := by
  rw [productMatrixEvaluation_tprod]
  exact dependentTensorMatrix_rank_le_one _ hx

/-- All sums of single-factor-norm errors vanish under this same matrix evaluator. -/
theorem productMatrixEvaluation_partialNorm_kernel
    (E : ∀ i, M i →ₗ[F] Matrix (α i) (α i) F)
    (T : ∀ i, M i →ₗ[F] M i) (h : ∀ i, (E i).comp (T i) = 0) :
    (⨆ i, LinearMap.range (tensorPartialMap i (T i))) ≤
      LinearMap.ker (productMatrixEvaluation E) := by
  intro z hz
  have he := partialNorm_iSup_le_ker E T h hz
  change (PiTensorProduct.map E) z = 0 at he
  change (PiTensorProduct.lift dependentTensorMatrixMultilinear) ((PiTensorProduct.map E) z) = 0
  rw [he, map_zero]

end AsymptoticSierksma
end
end PortProductEvaluation

/-! ### BinaryProduct -/
section PortBinaryProduct
noncomputable section
open scoped BigOperators TensorProduct

namespace AsymptoticSierksma

/-- The actual binary sign cup on every ordered top face. -/
def signCupCochain (b : ℕ) : OrderedJoinCochain (ZMod 2) (ZMod 2) b b :=
  ⟨fun σ => signCupCoefficient b σ.colors, by
    intro σ t
    simp only [signCupCoefficient, OrderedJoinFace.translate, signEdge_translate]⟩

/-- The binary total detects the actual rooted sign cup with value one. -/
theorem binaryTensorTotal_signCup (b : ℕ) :
    binaryTensorTotal (Fin b) (rootedTensor (ZMod 2) (ZMod 2) b (signCupCochain b)) = 1 := by
  letI : AddCommGroup (ColorTensor (ZMod 2) (Fin b) (ZMod 2)) :=
    Module.addCommMonoidToAddCommGroup (ZMod 2)
  change binaryTensorTotal (Fin b) (∑ w : Fin b → ZMod 2,
    signCupCoefficient b (Fin.cons 0 w) • wordTensor (ZMod 2) (Fin b) (ZMod 2) w) = 1
  simp_rw [signCupCoefficient_eq_rooted, Fin.cons_zero, Fin.cons_succ]
  rw [rootedSignProduct_sum, binaryTensorTotal_wordTensor]

/-- The same binary functional kills the whole cyclic norm operator. -/
theorem binaryTensorTotal_comp_norm (J : Type*) [Fintype J] [DecidableEq J] :
    (binaryTensorTotal J).comp
      (∑ t : ZMod 2, colorTensorTranslation (ZMod 2) (ZMod 2) J t) = 0 := by
  apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _
    (wordTensor_span_eq_top (ZMod 2) J (ZMod 2))).mpr
  rintro ⟨_,⟨w,rfl⟩⟩
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
    colorTensorTranslation_wordTensor, binaryTensorTotal_wordTensor, LinearMap.zero_apply]
  norm_num
  decide

variable {I : Type*} [Fintype I] [DecidableEq I] (n : I → ℕ)

/-- Binary product word spaces allow arbitrary factor degrees. -/
abbrev BinaryProductSpace := ⨂[ZMod 2] i, ColorTensor (ZMod 2) (Fin (n i)) (ZMod 2)

def binaryProductWord (w : ∀ i, Fin (n i) → ZMod 2) : BinaryProductSpace n :=
  PiTensorProduct.tprod (ZMod 2) (fun i => wordTensor (ZMod 2) (Fin (n i)) (ZMod 2) (w i))

def binaryProductReference : BinaryProductSpace n :=
  PiTensorProduct.tprod (ZMod 2) (fun i =>
    rootedTensor (ZMod 2) (ZMod 2) (n i) (signCupCochain (n i)))

/-- The product of the actual binary total functionals. -/
def binaryProductTotal : BinaryProductSpace n →ₗ[ZMod 2] ZMod 2 :=
  (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra (ZMod 2) I (ZMod 2))).comp
    (PiTensorProduct.map (fun i => binaryTensorTotal (Fin (n i))))

@[simp] theorem binaryProductTotal_word (w : ∀ i, Fin (n i) → ZMod 2) :
    binaryProductTotal n (binaryProductWord n w) = 1 := by
  simp [binaryProductTotal, binaryProductWord, MultilinearMap.mkPiAlgebra_apply]

@[simp] theorem binaryProductTotal_reference :
    binaryProductTotal n (binaryProductReference n) = 1 := by
  simp only [binaryProductTotal, binaryProductReference, LinearMap.comp_apply,
    PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod,
    MultilinearMap.mkPiAlgebra_apply, binaryTensorTotal_signCup, Finset.prod_const_one]

/-- Arbitrary sums of single-factor norm images vanish under the same product map. -/
theorem binaryProductTotal_errors :
    productRootErrors (ZMod 2) (ZMod 2) I n ≤ LinearMap.ker (binaryProductTotal n) := by
  intro z hz
  have he := partialNorm_iSup_le_ker (fun i => binaryTensorTotal (Fin (n i)))
    (fun i => ∑ t : ZMod 2, colorTensorTranslation (ZMod 2) (ZMod 2) (Fin (n i)) t)
    (fun i => binaryTensorTotal_comp_norm (Fin (n i))) hz
  change (PiTensorProduct.map (fun i => binaryTensorTotal (Fin (n i)))) z = 0 at he
  change (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra (ZMod 2) I (ZMod 2)))
    ((PiTensorProduct.map (fun i => binaryTensorTotal (Fin (n i)))) z) = 0
  rw [he,map_zero]

/-- Matrix version of the binary evaluator, with actual target dimension one. -/
def binaryProductEvaluation : BinaryProductSpace n →ₗ[ZMod 2]
    Matrix (Fin 1) (Fin 1) (ZMod 2) where
  toFun x := binaryProductTotal n x • 1
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [mul_smul]

theorem binaryProductEvaluation_reference :
    binaryProductEvaluation n (binaryProductReference n) = 1 := by
  change binaryProductTotal n (binaryProductReference n) • (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = 1
  rw [binaryProductTotal_reference,one_smul]

theorem binaryProductEvaluation_word_rank (w : ∀ i, Fin (n i) → ZMod 2) :
    (binaryProductEvaluation n (binaryProductWord n w)).rank ≤ 1 := by
  exact (Matrix.rank_le_card_width _).trans (by simp)

theorem binaryProductEvaluation_errors :
    productRootErrors (ZMod 2) (ZMod 2) I n ≤ LinearMap.ker (binaryProductEvaluation n) := by
  intro z hz
  have he := binaryProductTotal_errors n hz
  change binaryProductTotal n z = 0 at he
  change binaryProductTotal n z • (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = 0
  rw [he,zero_smul]

/-- Every nonzero reference multiple modulo the true single-factor norms has at
least one supporting term, uniformly in all binary factor dimensions. -/
theorem binary_product_support_lower_bound {Q : Type*} [Fintype Q]
    (word : Q → (∀ i, Fin (n i) → ZMod 2)) (c : Q → ZMod 2)
    (η : ZMod 2) (hη : η ≠ 0)
    (herror : ∃ z ∈ productRootErrors (ZMod 2) (ZMod 2) I n,
      (∑ q, c q • binaryProductWord n (word q)) = η • binaryProductReference n + z) :
    1 ≤ (coefficientSupport c).card := by
  letI : AddCommGroup (BinaryProductSpace n) := Module.addCommMonoidToAddCommGroup (ZMod 2)
  apply support_card_ge_of_scalar_identity 1 (binaryProductEvaluation n)
    (fun q => binaryProductWord n (word q)) c (fun q => binaryProductEvaluation_word_rank n (word q)) η hη
  obtain ⟨z,hz,he⟩ := herror
  have hz' : binaryProductEvaluation n z = 0 := binaryProductEvaluation_errors n hz
  rw [he,map_add,map_smul,binaryProductEvaluation_reference,hz',add_zero]

end AsymptoticSierksma
end
end PortBinaryProduct

/-! ### ProductSupport -/
section PortProductSupport
/-! A common quantitative evaluator on products of rooted cyclic factors. -/


noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I] (k : I → ℕ)

/-- The actual product of rooted cyclic tensor spaces. -/
abbrev RootedProductSpace := ⨂[ZMod p] i, ColorTensor (ZMod p) (Fin (2*k i)) (ZMod p)

/-- The reference is the tensor product of the roots of the explicit winding cups. -/
def rootedProductReference : RootedProductSpace p k :=
  PiTensorProduct.tprod (ZMod p) (fun i =>
    rootedTensor (ZMod p) (ZMod p) (2*k i) (carryCupCochain p (k i)))

/-- A product word uses the original color vector in each factor position. -/
def rootedProductWord (w : ∀ i, Fin (2*k i) → ZMod p) : RootedProductSpace p k :=
  PiTensorProduct.tprod (ZMod p) (fun i => wordTensor (ZMod p) (Fin (2*k i)) (ZMod p) (w i))

/-- The exact single-factor-norm error submodule in the manuscript. -/
def rootedProductErrors : Submodule (ZMod p) (RootedProductSpace p k) :=
  ⨆ i, LinearMap.range (tensorPartialMap i
    (∑ t : ZMod p, colorTensorTranslation (ZMod p) (ZMod p) (Fin (2*k i)) t))

/-- All factor evaluators combine into one matrix evaluation with the product
rank scale. Every arbitrary single-factor-norm error vanishes under this same map. -/
theorem exists_rooted_product_evaluator (hp : 2 < p) :
    ∃ (n : ℕ) (E : RootedProductSpace p k →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p)),
      p^(∑ i, 2*k i) ≤ 4^(∑ i, 2*k i)*n ∧
      E (rootedProductReference p k) = 1 ∧
      rootedProductErrors p k ≤ LinearMap.ker E ∧
      (∀ w, (E (rootedProductWord p k w)).rank ≤ 1) := by
  classical
  choose d E hd href hnorm hrank using fun i => exists_rooted_carry_evaluator p (k i) hp
  let J := ∀ i, Fin (d i)
  let e := Fintype.equivFin J
  let reindex := (Matrix.reindexLinearEquiv (ZMod p) (ZMod p) e e).toLinearMap
  let L := reindex.comp (productMatrixEvaluation E)
  refine ⟨Fintype.card J,L,?_,?_,?_,?_⟩
  · have h := Finset.prod_le_prod (s:=Finset.univ) (fun i _ => hd i)
    simpa only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      J, Fintype.card_pi, Fintype.card_fin] using h
  · change reindex (productMatrixEvaluation E (rootedProductReference p k)) = 1
    rw [rootedProductReference, productMatrixEvaluation_reference E _ href]
    exact Matrix.reindexLinearEquiv_one (ZMod p) (ZMod p) e
  · have hn (i : I) : (E i).comp
        (∑ t : ZMod p, colorTensorTranslation (ZMod p) (ZMod p) (Fin (2*k i)) t) = 0 := by
      apply LinearMap.ext
      intro z
      simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.zero_apply] using hnorm i z
    have hker := productMatrixEvaluation_partialNorm_kernel E _ hn
    intro z hz
    have he := hker hz
    change productMatrixEvaluation E z = 0 at he
    change reindex (productMatrixEvaluation E z) = 0
    rw [he, map_zero]
  · intro w
    change (Matrix.reindex e e (productMatrixEvaluation E (rootedProductWord p k w))).rank ≤ 1
    rw [Matrix.rank_reindex]
    exact productMatrixEvaluation_word_rank E _ (fun i => hrank i (w i))

/-- The product support bound holds for any finite expansion whose difference
from the reference lies in the true sum of single-factor-norm images. -/
theorem rooted_product_support_lower_bound {Q : Type*} [Fintype Q] (hp : 2 < p)
    (word : Q → (∀ i, Fin (2*k i) → ZMod p)) (c : Q → ZMod p)
    (η : ZMod p) (hη : η ≠ 0)
    (herror : ∃ z ∈ rootedProductErrors p k,
      (∑ q, c q • rootedProductWord p k (word q)) = η • rootedProductReference p k + z) :
    p^(∑ i, 2*k i) ≤ 4^(∑ i, 2*k i) * (coefficientSupport c).card := by
  letI : AddCommGroup (RootedProductSpace p k) := Module.addCommMonoidToAddCommGroup (ZMod p)
  obtain ⟨n,E,hdim,href,hkill,hrank⟩ := exists_rooted_product_evaluator p k hp
  have hcard : n ≤ (coefficientSupport c).card := by
    apply support_card_ge_of_scalar_identity n E (fun q => rootedProductWord p k (word q)) c
      (fun q => hrank (word q)) η hη
    obtain ⟨z,hz,he⟩ := herror
    have hz' : E z = 0 := hkill hz
    rw [he, map_add, map_smul, href, hz', add_zero]
  exact hdim.trans (Nat.mul_le_mul_left _ hcard)

end AsymptoticSierksma
end
end PortProductSupport

/-! ### Staircase -/
section PortStaircase
/-! Monotone vertex paths in a product of ordered simplices. A path is an
actual step word, with exactly the prescribed number of steps in each factor. -/


open scoped BigOperators

namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A full staircase path is a word in the factor labels with multiplicity `n i`. -/
abbrev StaircaseWord (n : I → ℕ) :=
  {w : Fin (∑ i, n i) → I // ∀ i, (Finset.univ.filter (fun t => w t = i)).card = n i}

/-- The position in factor `i` after `t` steps. -/
def staircasePosition {n : I → ℕ} (w : StaircaseWord n) (t : ℕ) (i : I) : ℕ :=
  (Finset.univ.filter (fun s => s.val < t ∧ w.val s = i)).card

theorem staircasePosition_le {n : I → ℕ} (w : StaircaseWord n) (t : ℕ) (i : I) :
    staircasePosition w t i ≤ n i := by
  rw [← w.property i]
  exact Finset.card_le_card (by intro s hs; simpa using (Finset.mem_filter.mp hs).2.2)

@[simp]
theorem staircasePosition_zero {n : I → ℕ} (w : StaircaseWord n) (i : I) :
    staircasePosition w 0 i = 0 := by
  simp [staircasePosition]

@[simp]
theorem staircasePosition_last {n : I → ℕ} (w : StaircaseWord n) (i : I) :
    staircasePosition w (∑ j, n j) i = n i := by
  simpa [staircasePosition] using w.property i

theorem staircasePosition_mono {n : I → ℕ} (w : StaircaseWord n) (i : I) :
    Monotone (fun t => staircasePosition w t i) := by
  intro s t hst
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨lt_of_lt_of_le hj.1 hst, hj.2⟩

/-- Precisely one coordinate is incremented at each step. -/
theorem staircasePosition_succ {n : I → ℕ} (w : StaircaseWord n)
    (t : Fin (∑ i, n i)) (i : I) :
    staircasePosition w (t.val+1) i =
      staircasePosition w t.val i + if w.val t = i then 1 else 0 := by
  unfold staircasePosition
  by_cases h : w.val t = i
  · have hs : Finset.univ.filter (fun s : Fin (∑ j, n j) => s.val < t.val+1 ∧ w.val s = i) =
        insert t (Finset.univ.filter (fun s => s.val < t.val ∧ w.val s = i)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hs
        by_cases he : s = t
        · exact Or.inl he
        · exact Or.inr ⟨by have hn : s.val ≠ t.val := fun hn => he (Fin.ext hn); omega, hs.2⟩
      · rintro (rfl | hs)
        · exact ⟨by omega, h⟩
        · exact ⟨by omega, hs.2⟩
    rw [hs, Finset.card_insert_of_notMem (by simp), ite_eq_left h]
  · have hs : Finset.univ.filter (fun s : Fin (∑ j, n j) => s.val < t.val+1 ∧ w.val s = i) =
        Finset.univ.filter (fun s => s.val < t.val ∧ w.val s = i) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hs
        have he : s.val ≠ t.val := by
          intro he
          exact h (by simpa only [Fin.ext he] using hs.2)
        exact ⟨by omega, hs.2⟩
      · intro hs
        exact ⟨by omega, hs.2⟩
    rw [hs, ite_eq_right h, add_zero]

/-- The coordinate sum of the vertex is its step index. -/
theorem sum_staircasePosition {n : I → ℕ} (w : StaircaseWord n)
    (t : ℕ) (ht : t ≤ ∑ i, n i) :
    ∑ i, staircasePosition w t i = t := by
  have hf := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun s : Fin (∑ i, n i) => s.val < t))
    (t := Finset.univ) (f := w.val) (by simp)
  simp only [Finset.filter_filter] at hf
  unfold staircasePosition
  rw [← hf]
  exact (Fin.card_filter_val_lt).trans (Nat.min_eq_right ht)

/-- The actual product vertex at a step of a staircase path. -/
def staircaseVertex {n : I → ℕ} (w : StaircaseWord n)
    (t : Fin ((∑ i, n i)+1)) : (i : I) → Fin (n i+1) :=
  fun i => ⟨staircasePosition w t.val i, Nat.lt_succ_of_le (staircasePosition_le w t.val i)⟩

@[simp]
theorem staircaseVertex_zero {n : I → ℕ} (w : StaircaseWord n) (i : I) :
    staircaseVertex w 0 i = 0 := by
  apply Fin.ext
  simp [staircaseVertex]

@[simp]
theorem staircaseVertex_last {n : I → ℕ} (w : StaircaseWord n) (i : I) :
    staircaseVertex w (Fin.last (∑ j, n j)) i = Fin.last (n i) := by
  apply Fin.ext
  simp [staircaseVertex]

/-- The position component of the manuscript's staircase map. -/
def staircaseImagePosition {n : I → ℕ} (w : StaircaseWord n)
    (t : Fin ((∑ i, n i)+1)) : Fin ((∑ i, n i)+1) :=
  ⟨∑ i, (staircaseVertex w t i).val, by
    simpa only [staircaseVertex, sum_staircasePosition w t.val (Nat.le_of_lt_succ t.isLt)]
      using t.isLt⟩

/-- A full staircase simplex uses every original target position exactly once. -/
@[simp]
theorem staircaseImagePosition_eq {n : I → ℕ} (w : StaircaseWord n)
    (t : Fin ((∑ i, n i)+1)) : staircaseImagePosition w t = t := by
  apply Fin.ext
  exact sum_staircasePosition w t.val (Nat.le_of_lt_succ t.isLt)

theorem staircaseImagePosition_bijective {n : I → ℕ} (w : StaircaseWord n) :
    Function.Bijective (staircaseImagePosition w) := by
  have h : staircaseImagePosition w = id := by
    funext t
    exact staircaseImagePosition_eq w t
  rw [h]
  exact Function.bijective_id

/-- The full vertex map: summed position and the tuple of current factor colors. -/
def staircaseImageVertex {n : I → ℕ} {C : I → Type*} (w : StaircaseWord n)
    (c : (i : I) → Fin (n i+1) → C i) (t : Fin ((∑ i, n i)+1)) :
    Fin ((∑ i, n i)+1) × ((i : I) → C i) :=
  (staircaseImagePosition w t, fun i => c i (staircaseVertex w t i))

/-- The minimal vertex maps to the global root, with the tuple of factor roots. -/
@[simp]
theorem staircaseImageVertex_zero {n : I → ℕ} {C : I → Type*} (w : StaircaseWord n)
    (c : (i : I) → Fin (n i+1) → C i) :
    staircaseImageVertex w c 0 = (0, fun i => c i 0) := by
  simp [staircaseImageVertex]

end AsymptoticSierksma
end PortStaircase

/-! ### StaircaseCount -/
section PortStaircaseCount
/-! The exact multinomial count of the actual staircase step words. -/


noncomputable section
open scoped BigOperators

namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The exponent vector recording the multiplicity of each label in a word. -/
def wordMultiplicity {N : ℕ} (w : Fin N → I) : I →₀ ℕ :=
  ∑ t, Finsupp.single (w t) 1

omit [Fintype I] in
@[simp]
theorem wordMultiplicity_apply {N : ℕ} (w : Fin N → I) (i : I) :
    wordMultiplicity w i = (Finset.univ.filter (fun t => w t = i)).card := by
  simp [wordMultiplicity, Finsupp.single_apply, eq_comm]

omit [Fintype I] [DecidableEq I] in
theorem prod_X_word {N : ℕ} (w : Fin N → I) :
    (∏ t, MvPolynomial.X (w t) : MvPolynomial I ℕ) =
      MvPolynomial.monomial (wordMultiplicity w) 1 := by
  symm
  exact MvPolynomial.monomial_sum_one _ _

/-- The count is obtained by coefficient extraction, not assumed in the path definition. -/
theorem card_staircaseWord (n : I → ℕ) :
    Fintype.card (StaircaseWord n) = Nat.multinomial Finset.univ n := by
  let d : I →₀ ℕ := Finsupp.equivFunOnFinite.symm n
  have hd (i : I) : d i = n i := rfl
  have hsum : d.sum (fun _ m => m) = ∑ i, n i := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    rfl
  have hmulti : d.multinomial = Nat.multinomial Finset.univ n := by
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    rfl
  have hc := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) d (∑ i, n i)
  rw [hsum, ite_eq_left rfl, hmulti, Fintype.sum_pow] at hc
  simp_rw [MvPolynomial.coeff_sum, prod_X_word, MvPolynomial.coeff_monomial] at hc
  have he (w : Fin (∑ i, n i) → I) :
      wordMultiplicity w = d ↔
        ∀ i, (Finset.univ.filter (fun t => w t = i)).card = n i := by
    constructor
    · intro h i
      simpa only [wordMultiplicity_apply, hd] using DFunLike.congr_fun h i
    · intro h
      ext i
      simpa only [wordMultiplicity_apply, hd] using h i
  simp_rw [he] at hc
  simpa only [Fintype.card_subtype, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one, mul_zero, Nat.cast_id] using hc

/-- The manuscript's factorial expression for the number of top simplices. -/
theorem card_staircaseWord_factorial (n : I → ℕ) :
    Fintype.card (StaircaseWord n) =
      (∑ i, n i).factorial / ∏ i, (n i).factorial := by
  rw [card_staircaseWord]
  rfl

/-- The integral form is useful without introducing division. -/
theorem card_staircaseWord_spec (n : I → ℕ) :
    (∏ i, (n i).factorial) * Fintype.card (StaircaseWord n) =
      (∑ i, n i).factorial := by
  rw [card_staircaseWord]
  exact Nat.multinomial_spec _ _

end AsymptoticSierksma
end
end PortStaircaseCount
