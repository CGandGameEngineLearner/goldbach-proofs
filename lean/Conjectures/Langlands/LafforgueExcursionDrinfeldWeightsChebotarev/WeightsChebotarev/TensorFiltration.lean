
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.MonodromyFiltration
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.ThreeStrings
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Finiteness


/-! Tensor convolution via filtered bilinear maps and contraction.
Only the calculation on three strings uses characteristic zero. -/
noncomputable section
namespace LanglandsGaloisGeo.WeightsChebotarev
open Module LinearMap
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {N : Module.End K V} {m : ℕ}

open scoped TensorProduct
variable {W E : Type*} [AddCommGroup W] [Module K W] [AddCommGroup E] [Module K E]
  {T : Module.End K W} {U : Module.End K E} {n : ℕ}

theorem pairing [CharZero K] (B : V →ₗ[K] W →ₗ[K] E)
    (h : ∀ x y, B (N x) y + B x (T y) = U (B x y))
    {x : V} {y : W} {r s : ℕ} (hx : (N ^ (r+1)) x = 0) (hy : (T ^ (s+1)) y = 0)
    (i j : ℕ) : B ((N ^ i) x) ((T ^ j) y) ∈ M U (r - 2*(i : ℤ) + (s - 2*(j : ℤ))) := by
  refine test.mpr fun a b hb => ?_
  cases b with
  | zero => exact ⟨_, by rw [pow_zero, one_apply_eq_self]⟩
  | succ b =>
    apply mem_range.mp
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := LinearMap.range (U ^ (b+1))), Submodule.mem_dualCoannihilator]
    intro φ hφ
    let f := fun i j k : ℕ => φ ((U ^ k) (B ((N ^ i) x) ((T ^ j) y)))
    have hf : Strings.Box r s b f := by
      intro u v w e
      unfold f
      rcases e with e|e|e
      · simp [kill hx e]
      · simp [kill hy e]
      exact (Submodule.mem_dualAnnihilator _).mp hφ _ (inRange U e _)
    have hd : ∀ i j k, Strings.D f i j k = 0 := by
      intro u v w
      unfold Strings.D f
      rw [← map_add, ← map_add, pow_succ' N, pow_succ' T, mul_apply_eq_comp,
        mul_apply_eq_comp, h, pow_succ U, mul_apply_eq_comp, sub_self]
    exact Strings.vanish r s b hf hd i j a (by omega)

theorem bilinear [CharZero K] (hn : N ^ (m+1) = 0) (ht : T ^ (n+1) = 0)
    (B : V →ₗ[K] W →ₗ[K] E) (h : ∀ x y, B (N x) y + B x (T y) = U (B x y))
    {k l : ℤ} {x : V} {y : W} (hx : x ∈ M N k) (hy : y ∈ M T l) :
    B x y ∈ M U (k+l) := by
  suffices M N k ≤ (M U (k+l)).comap (B.flip y) from this hx
  apply generate hn
  intro i r u hu h₁
  suffices M T l ≤ (M U (k+l)).comap (B ((N ^ i) u)) from this hy
  apply generate ht
  intro j s v hv h₂
  exact increasing U (add_le_add hu hv) (pairing B h h₁ h₂ i j)

theorem dualIter (N : Module.End K V) (a : ℕ) :
    N.dualMap ^ a = (N ^ a).dualMap := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ', ih, pow_succ]
    rfl

theorem dualNegative {f : Dual K V} {k : ℤ} (h : ∀ x ∈ M N (k-1), f x = 0) :
    f ∈ M (-N.dualMap) (-k) := by
  apply test.mpr
  intro a b hb
  have neg (d : ℕ) (g : Dual K V) :
      ((-N.dualMap) ^ d) g = (-1 : K)^d • (N ^ d).dualMap g := by
    rw [← dualIter]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', pow_succ' N.dualMap, mul_apply_eq_comp, mul_apply_eq_comp, ih,
        pow_succ' (-1 : K), LinearMap.neg_apply, map_smul, mul_smul, neg_one_smul]
  have hl : (N ^ a).dualMap f ∈ LinearMap.range ((N ^ b).dualMap) := by
    rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    apply h
    cases b with
    | zero =>
      have he : x = 0 := by simpa using mem_ker.mp hx
      rw [he, map_zero]; exact Submodule.zero_mem _
    | succ b =>
      exact increasing N (show (b : ℤ)-2*a ≤ k-1 by omega)
        (lower rfl (kernel (mem_ker.mp hx)))
  obtain ⟨g,hg⟩ := hl
  refine ⟨(-1 : K)^b • (-1 : K)^a • g, ?_⟩
  rw [neg, neg, map_smul, map_smul, hg, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_smul]

def tensorN (N : Module.End K V) (T : Module.End K W) : Module.End K (V ⊗[K] W) :=
  TensorProduct.map N LinearMap.id + TensorProduct.map LinearMap.id T

theorem tensor_apply (N : Module.End K V) (T : Module.End K W) (x : V) (y : W) :
    tensorN N T (x ⊗ₜ[K] y) = N x ⊗ₜ[K] y + x ⊗ₜ[K] T y := by
  simp [tensorN]

theorem tensor_nil (hn : N ^ (m+1) = 0) (ht : T ^ (n+1) = 0) :
    tensorN N T ^ (m+n+1) = 0 := by
  have aux (d i j : ℕ) (x : V) (y : W) (hd : m+n < d+i+j) :
      (tensorN N T ^ d) ((N ^ i) x ⊗ₜ[K] (T ^ j) y) = 0 := by
    induction d generalizing i j with
    | zero =>
      by_cases h : m < i
      · simp [pow_eq_zero_of_le h hn]
      simp [pow_eq_zero_of_le (by omega : n+1 ≤ j) ht]
    | succ d ih =>
      rw [pow_succ, mul_apply_eq_comp, tensor_apply, map_add,
        ← mul_apply_eq_comp N, ← mul_apply_eq_comp T, ← pow_succ', ← pow_succ',
        ih (i+1) j (by omega), ih i (j+1) (by omega), add_zero]
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | tmul x y => simpa using aux (m+n+1) 0 0 x y (by omega)

/-- Sum over i+j=k of the images of the tensor products of the steps. -/
def convolution (N : Module.End K V) (T : Module.End K W) (k : ℤ) :=
  ⨆ i : ℤ, LinearMap.range (TensorProduct.map (M N i).subtype (M T (k-i)).subtype)

theorem pureTensor {x : V} {y : W} {k i : ℤ} (hx : x ∈ M N i) (hy : y ∈ M T (k-i)) :
    x ⊗ₜ[K] y ∈ convolution N T k :=
  Submodule.mem_iSup_of_mem i ⟨(⟨x,hx⟩ : M N i) ⊗ₜ[K] (⟨y,hy⟩ : M T (k-i)),
    by rw [TensorProduct.map_tmul]; rfl⟩

theorem convolution_le [CharZero K] (hn : N ^ (m+1) = 0) (ht : T ^ (n+1) = 0)
    (k : ℤ) : convolution N T k ≤ M (tensorN N T) k := by
  apply iSup_le
  rintro i _ ⟨z,rfl⟩
  induction z using TensorProduct.inductionOn with
  | add x y h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | tmul x y =>
    rw [TensorProduct.map_tmul]
    have h := bilinear hn ht (TensorProduct.mk K V W) (U := tensorN N T)
      (fun u v => (tensor_apply N T u v).symm) x.property y.property
    rw [show i + (k-i) = k by omega] at h
    exact h

def contract : Dual K V →ₗ[K] V ⊗[K] W →ₗ[K] W where
  toFun f := (TensorProduct.lid K W).toLinearMap.comp (TensorProduct.map f LinearMap.id)
  map_add' := by
    intro f g
    ext x y
    simp [add_smul]
  map_smul' := by
    intro c f
    ext x y
    simp [mul_smul]

theorem contract_apply (f : Dual K V) (x : V) (y : W) :
    contract f (x ⊗ₜ[K] y) = f x • y := by simp [contract]

theorem contract_rule (N : Module.End K V) (T : Module.End K W)
    (f : Dual K V) (z : V ⊗[K] W) :
    contract ((-N.dualMap) f) z + contract f (tensorN N T z) = T (contract f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [tensor_apply,contract_apply]
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]

theorem contract_mem [CharZero K] (hn : N ^ (m+1) = 0) (ht : T ^ (n+1) = 0)
    {k i : ℤ} {z : V ⊗[K] W} (hz : z ∈ M (tensorN N T) k)
    (f : Dual K V) (hf : ∀ x ∈ M N (i-1), f x = 0) : contract f z ∈ M T (k-i) := by
  have hd : (-N.dualMap) ^ (m+1) = 0 := by
    have h : N.dualMap ^ (m+1) = 0 := by rw [dualIter, hn]; ext; simp
    have e (d : ℕ) : (-N.dualMap)^d = (-1 : Module.End K (Dual K V))^d * N.dualMap^d := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ, ih, pow_succ (-1 : Module.End K (Dual K V)), pow_succ N.dualMap]
        apply LinearMap.ext
        intro g
        simp only [mul_apply_eq_comp, LinearMap.neg_apply, map_neg, one_apply_eq_self]
    rw [e, h, mul_zero]
  rw [show k-i = -i+k by omega]
  exact bilinear hd (tensor_nil hn ht) contract (contract_rule N T) (dualNegative hf) hz

theorem rankSum {ι : Type*} [Fintype ι] (S : Submodule K V) (P : V →ₗ[K] S)
    (b : Basis ι K S)
    (z : V ⊗[K] W) :
    TensorProduct.map (S.subtype.comp P) LinearMap.id z =
      ∑ a, (b a).val ⊗ₜ[K] contract ((b.coord a).comp P) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, id_apply, contract_apply, comp_apply, Basis.coord_apply,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← Submodule.coe_smul_of_tower,
      ← TensorProduct.sum_tmul]
    have e := congrArg S.subtype (b.sum_repr (P x))
    rw [map_sum] at e
    rw [← e]
    rfl

/-- Successive differences of arbitrary projections suffice. No Jordan basis
and no simultaneous choice of splittings is needed. -/
theorem tensorCompatibility [FiniteDimensional K V] [CharZero K]
    (hn : N ^ (m+1) = 0) (ht : T ^ (n+1) = 0) (k : ℤ) :
    M (tensorN N T) k = convolution N T k := by
  apply le_antisymm _ (convolution_le hn ht k)
  intro z hz
  have step (d : ℕ) (i : ℤ) (hi : i = d - (m : ℤ) - 1) (P : Module.End K V)
      (hr : ∀ x, P x ∈ M N i) (hp : ∀ x ∈ M N i, P x = x) :
      TensorProduct.map P LinearMap.id z ∈ convolution N T k := by
    induction d generalizing i P with
    | zero =>
      have he : P = 0 := by
        ext x
        have hx := hr x
        rw [show i = -(m : ℤ)-1 by omega, bottom hn] at hx
        exact hx
      simp [he]
    | succ d ih =>
      obtain ⟨L,hL⟩ := (M N (i-1)).exists_isCompl
      let Q := (M N (i-1)).projection L hL
      have hq (x : V) : Q x ∈ M N (i-1) := ((M N (i-1)).projectionOnto L hL x).property
      have hfix (x : V) (hx : x ∈ M N (i-1)) : Q x = x :=
        Submodule.projection_apply_of_mem_left hL hx
      have prev := ih (i-1) (by omega) Q hq hfix
      let R := (P-Q).codRestrict (M N i) (fun x =>
        (M N i).sub_mem (hr x) (increasing N (by omega : i-1 ≤ i) (hq x)))
      have e : P = (M N i).subtype.comp R + Q := (sub_add_cancel P Q).symm
      rw [e, TensorProduct.map_add_left, LinearMap.add_apply,
        rankSum _ _ (finBasis K (M N i))]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ => pureTensor
        ((finBasis K (M N i)) a).property (contract_mem hn ht hz _ ?_)) prev
      intro x hx
      have he : R x = 0 := by
        apply Subtype.ext
        change P x - Q x = 0
        rw [hp x (increasing N (by omega : i-1 ≤ i) hx), hfix x hx, sub_self]
      rw [comp_apply, he, map_zero]
  have h := step (2*m+1) m (by omega) LinearMap.id (by rw [top hn]; simp) (fun _ _ => rfl)
  simpa using h

end LanglandsGaloisGeo.WeightsChebotarev
