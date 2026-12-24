import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineAllR
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskAction
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskGridCellSlant
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantStarApproximation
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.PrecedingPrimeLogGap
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.SmallTargetCochains
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.StaircaseCount
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.UniformTupleCupProduct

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

/-! ### BinaryGeometricPrimitive -/
section PortBinaryGeometricPrimitive
/-!
# The actual geometric binary primitive

For every continuous map from the original labeled simplex, the sign cup
cochain restricts to an invariant coboundary on its actual zero-free complex.
The proof constructs the finite equivariant approximation, signed subdivision,
sign-label correction and cone homotopy; no supported-cochain or geometric
obstruction theorem is assumed.
-/


noncomputable section
namespace AsymptoticSierksma

variable (I D : Type*) [Fintype I] [Fintype D] [Nonempty I]

/-- A continuous simplex map supplies a genuine invariant primitive of the
sign cup class on all original zero-free cells. The degree is the exact
join-of-boundaries target dimension plus one. -/
theorem exists_zeroFree_binary_primitive (k : ℕ)
    (hdim : k+1=Fintype.card (Option D))
    (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ Φ : OrderedListChain (I × ZMod 2) →ₗ[ℤ] ZMod 2,
      (∀ (g : Multiplicative (ZMod 2)) z,
        z∈orderedComplexChains (zeroFreeComplex I (ZMod 2) f) (k+1) →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      ∀ z, z∈orderedComplexChains (zeroFreeComplex I (ZMod 2) f) (k+2) →
        evalListCochain (listSignCochain (k+1) Prod.snd) z =
          Φ (orderedListBoundary (I × ZMod 2) z) := by
  classical
  letI : Inhabited I := Classical.inhabited_of_nonempty inferInstance
  obtain ⟨r,a,hstar,haeq,ha⟩ :=
    exists_zeroFree_equivariant_simplicial_approximation I (ZMod 2) D f hf
  let K := zeroFreeEquivariantComplex I (ZMod 2) D f
  let fallback : BarycentricVertex K.geometry.complex :=
    ⟨{(default,0)},singleton_mem_zeroFreeComplex I (ZMod 2) D f (default,0)⟩
  let T : ℕ → OrderedListChain (I × ZMod 2) →ₗ[ℤ]
      OrderedListChain (K.iterate (r+1)).geometry.Vertex :=
    fun n => iteratedCellBarycentricChainMap K fallback n (r+1)
  have ha' : ∀ s ∈ (K.iterate r).geometry.complex,
      s.image a ∈ boundaryJoinComplex (Option D) (ZMod 2) := by
    intro s hs
    convert ha s hs using 1
    congr 1
    ext v
    exact Subsingleton.elim _ _
  obtain ⟨label,hlabel⟩ := exists_prime_target_face_label 2 (Option D)
  let targetLabel : (K.iterate (r+1)).geometry.Vertex → ZMod 2 :=
    fun s => label (selectorFaceImage (K.iterate r).geometry.complex a ha' s)
  have htarget : ∀ (g : Multiplicative (ZMod 2)) s,
      targetLabel (g • s)=targetLabel s+g.toAdd := by
    exact selectorFaceLabel_equivariant 2 (K.iterate r).geometry.complex
      (K.iterate r).face_stable a ha' haeq label hlabel
  obtain ⟨L,hLmem,hL⟩ := exists_equivariant_choice
    (zeroFreeEquivariant_vertex_free I (ZMod 2) D f (r+1))
    (fun _ : (K.iterate (r+1)).geometry.Vertex => (Set.univ : Set (I × ZMod 2)))
    (fun _ => Set.univ_nonempty) (fun _ _ _ _ => Set.mem_univ _)
  have hT : ∀ n z, orderedListBoundary (K.iterate (r+1)).geometry.Vertex (T (n+1) z)=
      T n (orderedListBoundary (I × ZMod 2) z) := by
    intro n z
    exact iteratedCellBarycentricChainMap_boundary K fallback n (r+1) z
  have hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1 :=
    iteratedCellBarycentricChainMap_empty K fallback (r+1) 1
  have hTeq : ∀ (g : Multiplicative (ZMod 2)) n z,
      z∈orderedComplexChains K.geometry.complex n →
      orderedListChainMap (g • ·) (T n z)=T n (orderedListChainMap (g • ·) z) := by
    intro g n z hz
    exact iteratedCellBarycentricChainMap_equivariant K fallback n (r+1) z hz g
  have hzero : ∀ z, z∈orderedComplexChains K.geometry.complex (k+2) →
      evalListCochain (listSignCochain (k+1) targetLabel) (T (k+2) z)=0 := by
    intro z hz
    exact targetSign_cellBarycentricChainMap_zero (k+1) hdim
      (K.iterate r).geometry.complex (iteratedCellFallback K fallback r) a ha' label
      (iteratedCellBarycentricChainMap K fallback (k+2) r z)
      (iteratedCellBarycentricChainMap_supported K fallback (k+2) r z hz)
  have hsource : ∀ (g : Multiplicative (ZMod 2)) (v : I × ZMod 2),
      (g • v).2=v.2+g.toAdd := by
    intro g v
    exact add_comm _ _
  exact equivariant_sign_primitive_of_subdivision (V:=I × ZMod 2) k
    K.geometry.complex T hT hTaug hTeq L hL Prod.snd targetLabel hsource htarget hzero

/-- Turn the actual chain-linear primitive into an independently usable list
cochain without changing any of its boundary evaluations. -/
theorem exists_zeroFree_binary_list_primitive (k : ℕ)
    (hdim : k+1=Fintype.card (Option D))
    (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ φ : List (I × ZMod 2) → ZMod 2,
      (∀ (g : Multiplicative (ZMod 2)) l,
        l.length=k+1 → IsOrderedComplexWord (zeroFreeComplex I (ZMod 2) f) l →
        φ (l.map (g • ·))=φ l) ∧
      ∀ l, l.length=k+2 → IsOrderedComplexWord (zeroFreeComplex I (ZMod 2) f) l →
        listSignCochain (k+1) Prod.snd l =
          evalListCochain φ (orderedListBoundaryWord l) := by
  obtain ⟨Φ,hinv,hprimitive⟩ := exists_zeroFree_binary_primitive I D k hdim f hf
  let φ := fun l => Φ (Finsupp.single l 1)
  have heval : evalListCochain φ=Φ := by
    ext l
    simp [φ,Finsupp.lsingle_apply]
  refine ⟨φ,?_,?_⟩
  · intro g l hl hcell
    simpa only [orderedListChainMap_single] using hinv g (Finsupp.single l 1)
      (Finsupp.single_mem_supported ℤ 1 ⟨hl,hcell⟩)
  · intro l hl hcell
    have h := hprimitive (Finsupp.single l 1) (Finsupp.single_mem_supported ℤ 1 ⟨hl,hcell⟩)
    simpa only [evalListCochain_single,one_smul,orderedListBoundary_single,heval] using h

end AsymptoticSierksma
end
end PortBinaryGeometricPrimitive

/-! ### SingleSupportedBinary -/
section PortSingleSupportedBinary
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The binary functional kills the rooted genuine top coboundary in every
positive degree, without an even-degree restriction. -/
theorem binaryTensorTotal_topCoboundary (b : ℕ) (hb : 0< b)
    (v : OrderedJoinCochain (ZMod 2) (ZMod 2) b (b-1)) :
    binaryTensorTotal (Fin b)
      (rootedTensor (ZMod 2) (ZMod 2) b (topCoboundary (ZMod 2) (ZMod 2) b hb v))=0 := by
  obtain ⟨z,hz⟩ := rooted_topCoboundary_is_norm (ZMod 2) (ZMod 2) b hb v
  rw [hz]
  have he := LinearMap.congr_fun (binaryTensorTotal_comp_norm (Fin b)) z
  simpa only [LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.zero_apply] using he

/-- Every cochain cohomologous to a nonzero sign-cup multiple has an actual
nonzero rooted coefficient. This uses the same norm-killing functional as
the binary tensor evaluator. -/
theorem rooted_sign_support_nonempty (b : ℕ) (hb : 0< b)
    (u : OrderedJoinCochain (ZMod 2) (ZMod 2) b b)
    (η : ZMod 2) (hη : η≠0)
    (hcohomology : ∃v : OrderedJoinCochain (ZMod 2) (ZMod 2) b (b-1),
      u=η • signCupCochain b+topCoboundary (ZMod 2) (ZMod 2) b hb v) :
    ∃w : Fin b→ ZMod 2,u (OrderedJoinFace.top (Fin.cons 0 w))≠0 := by
  let : AddCommGroup (ColorTensor (ZMod 2) (Fin b) (ZMod 2)) :=
    Module.addCommMonoidToAddCommGroup (ZMod 2)
  obtain ⟨v,hv⟩ := hcohomology
  have he : binaryTensorTotal (Fin b) (rootedTensor (ZMod 2) (ZMod 2) b u)=η := by
    rw [hv,map_add,map_smul,map_add,map_smul,binaryTensorTotal_signCup,
      binaryTensorTotal_topCoboundary,smul_eq_mul,mul_one,add_zero]
  by_contra hw
  push Not at hw
  have hz : rootedTensor (ZMod 2) (ZMod 2) b u=0 := by
    rw [rootedTensor_apply]
    apply Finset.sum_eq_zero
    intro w hw'
    rw [hw w,zero_smul]
  rw [hz,map_zero] at he
  exact hη he.symm

/-- A supported sign-cup representative forces an actual unordered two-block
partition of the original vertex labels. No independent-shift family is needed. -/
theorem binary_partition_count_of_supported_cochain (b : ℕ) (hb : 0< b) {D : Type*}
    (f : RealSimplex (Fin (b+1))→ D)
    (u : OrderedJoinCochain (ZMod 2) (ZMod 2) b b)
    (η : ZMod 2) (hη : η≠0)
    (hcohomology : ∃v : OrderedJoinCochain (ZMod 2) (ZMod 2) b (b-1),
      u=η • signCupCochain b+topCoboundary (ZMod 2) (ZMod 2) b hb v)
    (hsupport : ∀w : Fin b→ ZMod 2,u (OrderedJoinFace.top (Fin.cons 0 w))≠0 →
      SuccessfulColoring (Fin (b+1)) (ZMod 2) f (Fin.cons 0 w)) :
    1≤ tverbergPartitionCount b 2 f := by
  classical
  obtain ⟨w,hw⟩ := rooted_sign_support_nonempty b hb u η hη hcohomology
  rw [← zmod_partition_count_eq 2 b f]
  apply Finset.one_le_card.mpr
  refine ⟨coloringPartition (Fin.cons (0:ZMod 2) w),?_⟩
  apply Finset.mem_image.mpr
  refine ⟨Fin.cons (0:ZMod 2) w,?_,rfl⟩
  simp only [rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and,Fin.cons_zero]
  exact hsupport w hw

/-- Exact binary primitive-to-count interface in every positive dimension.
The primitive is an actual invariant list cochain on the zero-free subcomplex. -/
theorem binary_count_of_zeroFree_list_primitive (b : ℕ) (hb : 0< b) {D : Type*}
    (f : RealSimplex (Fin (b+1))→ D→ℝ)
    (φ : List (Fin (b+1)×ZMod 2)→ ZMod 2)
    (hinv : ∀σ : OrderedJoinFace b (b-1) (ZMod 2),
      zeroFreeOrderedFace b f (b-1) σ → ∀t : ZMod 2,
        φ (σ.translate t).vertexWord=φ σ.vertexWord)
    (hprimitive : ∀σ : OrderedJoinFace b b (ZMod 2),zeroFreeOrderedFace b f b σ →
      signCupCoefficient b σ.colors=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    1≤ tverbergPartitionCount b 2 f := by
  obtain ⟨u,v,hu,hs⟩ := supported_top_cochain_of_zeroFree_list_primitive
    (ZMod 2) (ZMod 2) b hb f (signCupCochain b) φ hinv hprimitive
  apply binary_partition_count_of_supported_cochain b hb f u 1 one_ne_zero
  · refine ⟨-v,?_⟩
    rw [map_neg,one_smul]
    simpa only [sub_eq_add_neg] using hu
  · intro w hw
    exact hs (Fin.cons 0 w) hw

end AsymptoticSierksma
end
end PortSingleSupportedBinary

/-! ### BinarySierksma -/
section PortBinarySierksma
noncomputable section
namespace AsymptoticSierksma

/-- The homogeneous list sign cup restricts to exactly the previously
certified sign cup coefficient on genuine ordered faces. -/
theorem listSignCochain_vertexWord {N b : ℕ} (σ : OrderedJoinFace N b (ZMod 2)) :
    listSignCochain b (Prod.snd : Fin (N+1)×ZMod 2→ ZMod 2) σ.vertexWord=
      signCupCoefficient b σ.colors := by
  simp only [listSignCochain,OrderedJoinFace.vertexWord,tupleListCochain_ofFn]

/-- The full continuous binary endpoint: an actual unordered two-block
partition exists on the unchanged original simplex labels in every dimension.
Continuity is the only hypothesis on the map. -/
theorem continuous_binary_sierksma (d : ℕ)
    (f : RealSimplex (Fin ((d+1)+1))→ Fin d→ℝ) (hf : Continuous f) :
    1≤ tverbergPartitionCount (d+1) 2 f := by
  classical
  have hcell {q : ℕ} (σ : OrderedJoinFace (d+1) q (ZMod 2))
      (hσ : zeroFreeOrderedFace (d+1) f q σ) :
      IsOrderedComplexWord (zeroFreeComplex (Fin ((d+1)+1)) (ZMod 2) f) σ.vertexWord := by
    refine ⟨σ.vertexWord_nodup,Or.inr ?_⟩
    change σ.vertexSet∈zeroFreeComplex (Fin ((d+1)+1)) (ZMod 2) f at hσ
    convert hσ using 1
    ext v
    simp [OrderedJoinFace.vertexSet]
  obtain ⟨φ,hinv,hprimitive⟩ := exists_zeroFree_binary_list_primitive
    (Fin ((d+1)+1)) (Fin d) d (by simp) f hf
  apply binary_count_of_zeroFree_list_primitive (d+1) (Nat.succ_pos d) f φ
  · intro σ hσ t
    rw [OrderedJoinFace.vertexWord_translate]
    have hi := hinv (Multiplicative.ofAdd t) σ.vertexWord (by simp) (hcell σ hσ)
    simpa [colorVertex_smul,add_comm] using hi
  · intro σ hσ
    rw [← listSignCochain_vertexWord]
    exact hprimitive σ.vertexWord σ.vertexWord_length (hcell σ hσ)

/-- The same endpoint in the common denominator-cleared prime scale. -/
theorem continuous_binary_sierksma_uniform (d : ℕ)
    (f : RealSimplex (Fin ((d+1)+1))→ Fin d→ℝ) (hf : Continuous f) :
    2^(d+1)≤4^(d+1)*Nat.factorial (2-1)*tverbergPartitionCount (d+1) 2 f := by
  have h := continuous_binary_sierksma d f hf
  have hp : 2^(d+1)≤4^(d+1) := Nat.pow_le_pow_left (by decide) _
  simpa using hp.trans (Nat.le_mul_of_pos_right _ h)

end AsymptoticSierksma
end
end PortBinarySierksma

/-! ### AffineSmallParts -/
section PortAffineSmallParts
noncomputable section
namespace AsymptoticSierksma

/-- With one part there is exactly one original-label partition, and it is
successful for every map. No geometric hypothesis is needed. -/
theorem tverbergPartitionCount_one (n : ℕ) {D : Type*}
    (f : RealSimplex (Fin (n+1))→ D) : tverbergPartitionCount n 1 f=1 := by
  classical
  have hs : ∀w : Fin (n+1)→ Fin 1,SuccessfulColoring _ (Fin 1) f w := by
    intro w
    refine ⟨fun _=>Classical.arbitrary (RealSimplex (Fin (n+1))),?_,?_⟩
    · intro c i h
      exact (h (Subsingleton.elim _ _)).elim
    · intro c d
      rfl
  have hr : ∀w : Fin (n+1)→ Fin 1,w 0=0 := fun _=>Subsingleton.elim _ _
  simp [tverbergPartitionCount,successfulColoringPartitions,rootedSuccessfulColorings,hs,hr]

/-- The binary affine endpoint on the critical original simplex follows
from the certified continuous binary theorem. -/
theorem affine_two_parts_exists (d : ℕ) (x : Fin ((2-1)*(d+1)+1)→ Fin d→ℝ) :
    1≤ tverbergPartitionCount ((2-1)*(d+1)) 2 (affineSimplexMap x) := by
  generalize hn : (2-1)*(d+1)=N at x ⊢
  have he : N=d+1 := by omega
  clear hn
  subst N
  exact continuous_binary_sierksma d (affineSimplexMap x) (continuous_affineSimplexMap x)

/-- The two small values excluded by the odd-prime disk argument have a
positive actual unordered partition count without any conditional premise. -/
theorem affine_small_parts_exists (r d : ℕ) [NeZero r] (hr : r≤2)
    (x : Fin ((r-1)*(d+1)+1)→ Fin d→ℝ) :
    1≤ tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  have hpos := NeZero.pos r
  interval_cases r
  · simp [tverbergPartitionCount_one]
  · exact affine_two_parts_exists d x

end AsymptoticSierksma
end
end PortAffineSmallParts

/-! ### AffineNearbyPrime -/
section PortAffineNearbyPrime
namespace AsymptoticSierksma
/-- Replacing p by r costs at most one factor r for each omitted integer. -/
theorem factorial_preceding_prime_cost {p r : ℕ} (hp : 0 < p) (hpr : p ≤ r) :
    (r-1).factorial ≤ (p-1).factorial*r^(r-p) := by
  have he := Nat.factorial_mul_descFactorial (n:=r-1) (k:=r-p) (by omega)
  rw [show r-1-(r-p)=p-1 from by omega] at he
  rw [← he]
  exact Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_left (Nat.sub_le ..) _))

/-- Finite arithmetic consequence of the displayed affine disk inequality.
Any estimate locating a prime enters only through the explicit gap r-p. -/
theorem affine_factorial_of_disk_inequality {p r d T : ℕ} (hp : 0 < p) (hpr : p ≤ r)
    (hgeom : p^((p-1)*(d+1)) ≤ 4^((p-1)*(d+1)) * (p-1).factorial *
      r.choose p * ((r-1)*(d+1)).choose ((p-1)*(d+1)) * T) :
    (r-1).factorial^d ≤ 4^((p-1)*(d+1)) * 2^(r+(r-1)*(d+1)) * r^((r-p)*d) * T := by
  let F := (p-1).factorial
  let m := (p-1)*(d+1)
  let n := (r-1)*(d+1)
  have hF : F ≤ p^(p-1) := (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  have h : F^(d+1) ≤ 4^m * F * r.choose p * n.choose m * T :=
    (show F^(d+1) ≤ p^m by dsimp [m]; rw [pow_mul]; exact Nat.pow_le_pow_left hF _).trans hgeom
  have hc : F^d ≤ 4^m * r.choose p * n.choose m * T := by
    apply Nat.le_of_mul_le_mul_left (c:=F) _ (Nat.factorial_pos _)
    simpa only [pow_succ,mul_comm,mul_left_comm,mul_assoc] using h
  have H := Nat.pow_le_pow_left (factorial_preceding_prime_cost hp hpr) d
  rw [mul_pow,←pow_mul] at H
  rw [pow_add]
  calc
    _ ≤ F^d * r^((r-p)*d) := H
    _ ≤ (4^m * 2^r * 2^n * T) * r^((r-p)*d) := by
      apply Nat.mul_le_mul_right
      exact hc.trans (by gcongr <;> apply Nat.choose_le_two_pow)
    _ = _ := by dsimp [m,n]; ring
end AsymptoticSierksma
end PortAffineNearbyPrime

/-! ### AffineNearbyPrimeExponential -/
section PortAffineNearbyPrimeExponential
/-! Conditional exponential loss from a quantitative nearby-prime estimate.
The prime-distribution input is the displayed numerical inequality; this
module neither asserts nor axiomatizes any theorem locating primes. -/


namespace AsymptoticSierksma

/-- The explicit loss constant supplied by the finite disk estimate. -/
noncomputable def affineNearbyPrimeLoss (d : ℕ) (C : ℝ) : ℝ :=
  (3*(d:ℝ)+4)*Real.log 2+(d:ℝ)*C

/-- The finite arithmetic factor is exponentially bounded whenever the
omitted number of colors times log r is at most C r. -/
theorem affine_nearbyPrime_factor_le_exp {p r d : ℕ} (hp : 0< p) (hpr : p≤ r)
    (C : ℝ) (hgap : ((r-p:ℕ):ℝ)*Real.log (r:ℝ)≤ C*(r:ℝ)) :
    (4:ℝ)^((p-1)*(d+1)) * 2^(r+(r-1)*(d+1)) * (r:ℝ)^((r-p)*d) ≤
      Real.exp (affineNearbyPrimeLoss d C*(r:ℝ)) := by
  have hr : (0:ℝ)< r := by exact_mod_cast hp.trans_le hpr
  have hlog2 : 0≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hlog4 : Real.log (4:ℝ)=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  have hm : (p-1)*(d+1)≤ r*(d+1) := Nat.mul_le_mul_right _ ((Nat.sub_le p 1).trans hpr)
  have hn : r+(r-1)*(d+1)≤ r*(d+2) := by
    have h := Nat.mul_le_mul_right (d+1) (Nat.sub_le r 1)
    nlinarith
  have hm' : (((p-1)*(d+1):ℕ):ℝ)≤(r:ℝ)*((d:ℝ)+1) := by exact_mod_cast hm
  have hn' : ((r+(r-1)*(d+1):ℕ):ℝ)≤(r:ℝ)*((d:ℝ)+2) := by exact_mod_cast hn
  have hg := mul_le_mul_of_nonneg_left hgap (show (0:ℝ)≤ d by positivity)
  have he : (((p-1)*(d+1):ℕ):ℝ)*Real.log 4+
      ((r+(r-1)*(d+1):ℕ):ℝ)*Real.log 2+
      (((r-p)*d:ℕ):ℝ)*Real.log (r:ℝ)≤ affineNearbyPrimeLoss d C*(r:ℝ) := by
    rw [hlog4,Nat.cast_mul]
    have hm2 := mul_le_mul_of_nonneg_right hm' hlog2
    have hn2 := mul_le_mul_of_nonneg_right hn' hlog2
    dsimp [affineNearbyPrimeLoss]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hm2 hn2 hg ⊢
    nlinarith
  calc
    _ = Real.exp (((((p-1)*(d+1):ℕ):ℝ)*Real.log 4+
        ((r+(r-1)*(d+1):ℕ):ℝ)*Real.log 2)+
        (((r-p)*d:ℕ):ℝ)*Real.log (r:ℝ)) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_nat_mul]
      rw [Real.exp_log (by norm_num : (0:ℝ)<4),Real.exp_log (by norm_num : (0:ℝ)<2),Real.exp_log hr]
    _ ≤ _ := Real.exp_le_exp.mpr he

/-- Conditional asymptotic consequence, with an explicit dimension-dependent
constant and no hidden nearby-prime hypothesis. T may be any natural count. -/
theorem affine_exponential_of_finite_bound {p r d T : ℕ} (hp : 0< p) (hpr : p≤ r)
    (C : ℝ) (hgap : ((r-p:ℕ):ℝ)*Real.log (r:ℝ)≤ C*(r:ℝ))
    (hfinite : (r-1).factorial^d ≤ 4^((p-1)*(d+1)) *
      2^(r+(r-1)*(d+1)) * r^((r-p)*d) * T) :
    ((r-1).factorial:ℝ)^d≤ Real.exp (affineNearbyPrimeLoss d C*(r:ℝ))*(T:ℝ) := by
  have hcast : ((r-1).factorial:ℝ)^d≤(4:ℝ)^((p-1)*(d+1)) *
      2^(r+(r-1)*(d+1)) * (r:ℝ)^((r-p)*d) * (T:ℝ) := by exact_mod_cast hfinite
  exact hcast.trans (mul_le_mul_of_nonneg_right
    (affine_nearbyPrime_factor_le_exp hp hpr C hgap) (by positivity))

/-- The displayed finite affine disk inequality implies the factorial lower
bound with exp(C_d r) loss under the explicit gap estimate. The primality of
p, when needed, belongs to the separate theorem producing hgeom. -/
theorem affine_exponential_of_disk_inequality {p r d T : ℕ} (hp : 0< p) (hpr : p≤ r)
    (C : ℝ) (hgap : ((r-p:ℕ):ℝ)*Real.log (r:ℝ)≤ C*(r:ℝ))
    (hgeom : p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*T) :
    ((r-1).factorial:ℝ)^d≤ Real.exp (affineNearbyPrimeLoss d C*(r:ℝ))*(T:ℝ) :=
  affine_exponential_of_finite_bound hp hpr C hgap
    (affine_factorial_of_disk_inequality hp hpr hgeom)

/-- Equivalent lower-bound form, with the factorial and exponential loss on
the same side. -/
theorem affine_lower_bound_of_disk_inequality {p r d T : ℕ} (hp : 0< p) (hpr : p≤ r)
    (C : ℝ) (hgap : ((r-p:ℕ):ℝ)*Real.log (r:ℝ)≤ C*(r:ℝ))
    (hgeom : p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*T) :
    Real.exp (-(affineNearbyPrimeLoss d C*(r:ℝ)))*((r-1).factorial:ℝ)^d≤(T:ℝ) := by
  have h := affine_exponential_of_disk_inequality hp hpr C hgap hgeom
  rw [Real.exp_neg,←div_eq_inv_mul]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  simpa only [mul_comm] using h

/-- Finitely many positive small counts can be absorbed into an explicit
larger loss constant. This is purely arithmetic: positivity at the exceptional
values is an explicit premise, not an unproved Tverberg existence assertion. -/
theorem affine_exponential_finite_cutoff {d R : ℕ} (T : ℕ→ℕ) (C : ℝ)
    (hlarge : ∀r:ℕ,R≤ r → 0< r →
      ((r-1).factorial:ℝ)^d≤ Real.exp (C*(r:ℝ))*(T r:ℝ))
    (hsmall : ∀r:ℕ,0< r → r< R → 0< T r) :
    let C' := max 0 C+Real.log (((R-1).factorial:ℝ)^d)
    0≤ C' ∧ ∀r:ℕ,0< r → ((r-1).factorial:ℝ)^d≤ Real.exp (C'*(r:ℝ))*(T r:ℝ) := by
  let B : ℝ := ((R-1).factorial:ℝ)^d
  have hB : 1≤ B := one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (R-1))
  have hBpos : 0< B := zero_lt_one.trans_le hB
  have hlog : 0≤ Real.log B := Real.log_nonneg hB
  let C' := max 0 C+Real.log B
  have hC' : 0≤ C' := add_nonneg (le_max_left _ _) hlog
  have hCC' : C≤ C' := (le_max_right 0 C).trans (le_add_of_nonneg_right hlog)
  refine ⟨hC',?_⟩
  intro r hr
  change ((r-1).factorial:ℝ)^d≤ Real.exp (C'*(r:ℝ))*(T r:ℝ)
  by_cases hR : R≤ r
  · exact (hlarge r hR hr).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCC' (by positivity))) (by positivity))
  · have hrR : r< R := Nat.lt_of_not_ge hR
    have hT : (1:ℝ)≤ T r := by exact_mod_cast hsmall r hr hrR
    have hfact : ((r-1).factorial:ℝ)^d≤ B := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.factorial_le (show r-1≤ R-1 by omega)
    have hr1 : (1:ℝ)≤ r := by exact_mod_cast hr
    have hlogC : Real.log B≤ C' := le_add_of_nonneg_left (le_max_left _ _)
    have hex : B≤ Real.exp (C'*(r:ℝ)) := by
      rw [←Real.exp_log hBpos]
      exact Real.exp_le_exp.mpr (hlogC.trans (by nlinarith))
    exact hfact.trans (hex.trans (le_mul_of_one_le_right (Real.exp_nonneg _) hT))

end AsymptoticSierksma
end PortAffineNearbyPrimeExponential

/-! ### AffineConditionalAsymptotic -/
section PortAffineConditionalAsymptotic
/-! Uniform affine factorial growth, conditional only on an explicitly
quantified numerical preceding-prime estimate. No prime-location theorem is
asserted or axiomatized here. The finite geometry and all small values of the
number of parts are discharged by the certified affine theorems. -/


noncomputable section
namespace AsymptoticSierksma

/-- The finite affine theorem itself supplies an actual unordered partition
for every positive number of parts, including all repeated vertex images. -/
theorem affine_partition_exists_all_r (r d : ℕ) [NeZero r]
    (x : Fin ((r-1)*(d+1)+1)→ Fin d→ℝ) :
    1≤ tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  by_cases hr : r≤2
  · exact affine_small_parts_exists r d hr x
  · have h := affine_all_r_sierksma r 3 d (by decide) (by omega) x
    by_contra hn
    have hz : tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x)=0 := by omega
    rw [hz,mul_zero] at h
    have hp : 0<3^((3-1)*(d+1)) := pow_pos (by omega) _
    omega

end AsymptoticSierksma
end
end PortAffineConditionalAsymptotic

/-! ### UniformGap -/
section PortUniformGap
/-! A dimension-independent base for the loss in the finite affine estimate,
under the explicit logarithmic preceding-prime bound. -/


namespace AsymptoticSierksma

theorem affine_uniform_of_gap {p r d T A : ℕ}
    (hd : 1≤ d) (hr : 2≤ r) (hp : 0< p) (hpr : p≤ r)
    (hgap : ((r-p:ℕ):ℝ)*Real.log (r:ℝ)≤(r:ℝ))
    (hA : 16*Real.exp 2≤(A:ℝ))
    (hgeom : p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*T) :
    (r-1).factorial^d≤ A^((r-1)*(d+1))*T := by
  let n := (r-1)*(d+1)
  let m := (p-1)*(d+1)
  let k := (r-p)*d
  have hm : m≤ n := Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hpr 1)
  have hrsub : r-1+1=r := Nat.sub_add_cancel (by omega)
  have hdim : 2*(r-1)≤ n := by
    dsimp [n]
    nlinarith [Nat.mul_le_mul_left (r-1) hd]
  have hrn : r≤ n := by omega
  have htwo : r+n≤2*n := by omega
  have hrd : r*d≤2*n := by
    dsimp [n]
    nlinarith [Nat.mul_le_mul_right d (show r≤2*(r-1) by omega)]
  have hrpos : (0:ℝ)< r := by exact_mod_cast (show 0< r by omega)
  have hgapd : (k:ℝ)*Real.log (r:ℝ)≤((r*d:ℕ):ℝ) := by
    have h := mul_le_mul_of_nonneg_right hgap (show (0:ℝ)≤ d by positivity)
    dsimp [k]
    push_cast
    nlinarith
  have hrpow : (r:ℝ)^k≤ Real.exp ((2:ℝ)*n) := by
    calc
      _ = Real.exp ((k:ℝ)*Real.log (r:ℝ)) := by
        rw [Real.exp_nat_mul,Real.exp_log hrpos]
      _ ≤ Real.exp (((r*d:ℕ):ℝ)) := Real.exp_le_exp.mpr hgapd
      _ ≤ _ := Real.exp_le_exp.mpr (by exact_mod_cast hrd)
  have hfour : (4:ℝ)^n*2^(2*n)=(16:ℝ)^n := by
    rw [pow_mul (2:ℝ) 2 n, ←mul_pow]
    norm_num
  have hexp : Real.exp ((2:ℝ)*n)=(Real.exp 2)^n := by
    rw [mul_comm,Real.exp_nat_mul]
  have hfactor : (4:ℝ)^m*2^(r+n)*(r:ℝ)^k≤(A:ℝ)^n := by
    calc
      _ ≤ (4:ℝ)^n*2^(2*n)*Real.exp ((2:ℝ)*n) := by
        gcongr <;> norm_num
      _ = (16*Real.exp 2)^n := by rw [hfour,hexp,←mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hA n
  have hfinite := affine_factorial_of_disk_inequality hp hpr hgeom
  have hcast : ((r-1).factorial:ℝ)^d≤(4:ℝ)^m*2^(r+n)*(r:ℝ)^k*(T:ℝ) := by
    exact_mod_cast hfinite
  have hfinal := hcast.trans (mul_le_mul_of_nonneg_right hfactor (show (0:ℝ)≤ T by positivity))
  exact_mod_cast hfinal

end AsymptoticSierksma
end PortUniformGap

/-! ### UniformAffine -/
section PortUniformAffine
/-! The preceding-prime threshold is absolute. Below it, one successful
partition suffices once the uniform base dominates the threshold. -/

namespace AsymptoticSierksma

/-- One integer base works in every positive dimension and for every
number of parts at least two, including configurations with repeated images. -/
theorem uniform_affine_sierksma :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ d r : ℕ, [NeZero r] → 1 ≤ d → 2 ≤ r →
      ∀ x : Fin ((r-1)*(d+1)+1) → Fin d → ℝ,
        (r-1).factorial^d ≤ A^((r-1)*(d+1)) *
          tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  obtain ⟨R, hR⟩ := exists_preceding_prime_log_gap
  obtain ⟨B, hB⟩ := exists_nat_gt (16 * Real.exp 2)
  let A := max (R + 1) B
  have hA : 1 ≤ A := le_trans (by omega) (le_max_left (R + 1) B)
  have hlarge : 16 * Real.exp 2 ≤ (A : ℝ) :=
    hB.le.trans (Nat.cast_le.mpr (le_max_right (R + 1) B))
  refine ⟨A, hA, ?_⟩
  intro d r _ hd hr x
  by_cases h : R ≤ r
  · obtain ⟨p, hp, hp2, hpr, hgap⟩ := hR r h
    let : Fact p.Prime := ⟨hp⟩
    exact affine_uniform_of_gap hd hr hp.pos hpr hgap hlarge
      (affine_all_r_sierksma r p d hp2 hpr x)
  · have hbase : r-1 ≤ A := le_trans (by omega) (le_max_left (R + 1) B)
    calc
      (r-1).factorial^d ≤ ((r-1)^(r-1))^d :=
        Nat.pow_le_pow_left (Nat.factorial_le_pow _) _
      _ ≤ (A^(r-1))^d := Nat.pow_le_pow_left (Nat.pow_le_pow_left hbase _) _
      _ = A^((r-1)*d) := (pow_mul ..).symm
      _ ≤ A^((r-1)*(d+1)) := pow_le_pow_right₀ hA (Nat.mul_le_mul_left _ (Nat.le_succ d))
      _ ≤ _ := by
        simpa only [mul_one] using Nat.mul_le_mul_left (A^((r-1)*(d+1)))
          (affine_partition_exists_all_r r d x)


end AsymptoticSierksma
end PortUniformAffine
