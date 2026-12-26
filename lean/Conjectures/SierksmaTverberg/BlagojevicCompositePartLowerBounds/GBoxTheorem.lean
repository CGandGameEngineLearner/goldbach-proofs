import Mathlib
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.Common
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.BarComplex
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.DifferenceComplex
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.DoubleCounting
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.SphereCocycle
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.AcyclicCarrier
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.SarkariaMap

/-!
# Equivariant G-box criterion and Theorem 1.7 (`diffComplex_has_tverberg_face`)

Assembles the four-step homological contradiction establishing `HasTverbergDiffFace` for every
`2 <= k + s` and every shift tuple `h`:
- Step A: equivariant acyclic-carrier map `Psi : E_*(G) tensor C_*(K_fix) -> C_*(L_h)` carried
  by the `G`-box subcomplexes `gboxCarrier F`.
- Step B: equivariant spherical-cap homotopy `H : sarkariaChainMap o Psi ~_G barAug tensor i_*`
  carried by `capCarrier F`, lifted via `liftHomotopy`.
- Step C: `(N - 1)`-acyclicity of `L_h` gives `K : Psi ~_G c o tensorRightAug`, whose diagonal
  lift kills `z_G tensor c_fix` since `fixedDim - 1 >= 1`.
- Step D: uniform barycentric subdivision `singSd p subd` plus Eilenberg-Zilber collapse
  `dEval_dCup_ezMap_collapse` pairs `Theta` with `z_G tensor c_fix` to yield `0 != 0` in `ZMod p`.
-/

noncomputable section
open scoped BigOperators Classical

namespace BlagojevicTverberg

/-! ### 1. Generic chain-level helpers for `dEval`, `singSd`, `tensorMapRight`, and `leftAugMap` -/

private lemma dEval_dAction {p : ℕ} {G X : Type*} [TopologicalSpace X] [AddMonoid G]
    [AddAction G X] [ContinuousConstVAdd G X] {k : ℕ} {φ : DCochain p G X k}
    (hφ : DCochainInv φ) (g : G) (c : DChain p G X k) :
    dEval φ (dAction p k g c) = dEval φ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 ih1 ih2 => simp [ih1, ih2]
  | single σ a =>
    simp only [dAction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, dEval,
      Finsupp.linearCombination_single, hφ g σ]

private lemma dEval_eq_zero_of_support {p : ℕ} {G X : Type*} [TopologicalSpace X] {k : ℕ}
    (φ : DCochain p G X k) (c : DChain p G X k) (h : ∀ σ ∈ c.support, φ σ = 0) :
    dEval φ c = 0 := by
  rw [dEval, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun σ hσ => by rw [h σ hσ, smul_zero]

private lemma dEval_congr_support {p : ℕ} {G X : Type*} [TopologicalSpace X] {k : ℕ}
    (φ ψ : DCochain p G X k) (c : DChain p G X k) (h : ∀ σ ∈ c.support, φ σ = ψ σ) :
    dEval φ c = dEval ψ c := by
  rw [dEval, dEval, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun σ hσ => by rw [h σ hσ]

private lemma singSd_add (p : ℕ) {X : Type*} [TopologicalSpace X] (m1 m2 k : ℕ) :
    singSd p (X := X) (m1 + m2) k = (singSd p (X := X) m2 k).comp (singSd p (X := X) m1 k) := by
  induction m2 with
  | zero => simp [singSd]
  | succ m2 ih => rw [Nat.add_succ, singSd, ih, ← LinearMap.comp_assoc]; rfl

private lemma support_single_add_subset {α M : Type*} [AddCommMonoid M]
    (a : α) (c : M) (f : α →₀ M) (ha : a ∉ f.support) :
    ∀ x ∈ f.support, x ∈ (Finsupp.single a c + f).support := by
  intro x hx
  have hne : x ≠ a := fun e => ha (e ▸ hx)
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
  exact Finsupp.mem_support_iff.mp hx

private lemma tensorProdAt_support_prop {p : ℕ} {G : Type*} {D : ℕ → Type*}
    (P : ∀ k, D k → Prop) {a b n : ℕ} (h : a + b = n)
    (xBar : BarChain p G a) (y : D b →₀ ZMod p)
    (hy : ∀ d ∈ y.support, P b d) :
    ∀ x ∈ (tensorProdAt p G h xBar y).support, P (n - x.1.val) x.2.2 := by
  induction xBar using Finsupp.induction_linear with
  | zero => intro x hx; simp at hx
  | add x1 x2 ih1 ih2 =>
    intro x hx
    rw [map_add, LinearMap.add_apply] at hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
    · exact ih1 x h1
    · exact ih2 x h2
  | single t c1 =>
    induction y using Finsupp.induction with
    | zero => intro x hx; simp at hx
    | single_add d c2 y' hd hc2 ih =>
      have hd_mem : d ∈ (Finsupp.single d c2 + y').support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.notMem_support_iff.mp hd, add_zero]
        exact hc2
      have hy' : ∀ d' ∈ y'.support, P b d' := fun d' hd' =>
        hy d' (support_single_add_subset d c2 y' hd d' hd')
      intro x hx
      rw [map_add] at hx
      rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
      · rw [← mul_one c1, ← smul_eq_mul, ← Finsupp.smul_single,
          ← mul_one c2, ← smul_eq_mul, ← Finsupp.smul_single,
          map_smul, map_smul, LinearMap.smul_apply, tensorProdAt_single] at h1
        have hx_eq := Finset.mem_singleton.mp
          (Finsupp.support_single_subset (Finsupp.support_smul (Finsupp.support_smul h1)))
        subst hx_eq
        dsimp only
        have hb : b = n - a := by omega
        subst hb
        exact hy d hd_mem
      · exact ih hy' x h2

private lemma tensorMapRight_support_prop {p : ℕ} {G : Type*} {C D : ℕ → Type*}
    (f : ∀ k, (C k →₀ ZMod p) →ₗ[ZMod p] (D k →₀ ZMod p))
    (P : ∀ k, D k → Prop) (n : ℕ) (U : TensorChain p G C n)
    (hU : ∀ b ∈ U.support, ∀ d ∈ (f (n - b.1.val) (Finsupp.single b.2.2 1)).support,
      P (n - b.1.val) d) :
    ∀ x ∈ (tensorMapRight p G f n U).support, P (n - x.1.val) x.2.2 := by
  induction U using Finsupp.induction with
  | zero => intro x hx; simp at hx
  | single_add b c U' hb hc ih =>
    have hb_mem : b ∈ (Finsupp.single b c + U').support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp hb, add_zero]
      exact hc
    have hU' : ∀ b' ∈ U'.support, ∀ d ∈ (f (n - b'.1.val) (Finsupp.single b'.2.2 1)).support,
        P (n - b'.1.val) d := fun b' hb' =>
      hU b' (support_single_add_subset b c U' hb b' hb')
    intro x hx
    rw [map_add] at hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
    · rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul] at h1
      have h1' := Finsupp.support_smul h1
      have hb_eq : (Finsupp.single b (1 : ZMod p) : TensorChain p G C n) =
          tensorProdAt p G (by omega : b.1.val + (n - b.1.val) = n)
            (Finsupp.single b.2.1 1) (Finsupp.single b.2.2 1) := by
        simp [tensorProdAt_single, tensorSingleAt]
      rw [hb_eq, tensorMapRight_tensorProdAt] at h1'
      exact tensorProdAt_support_prop P (by omega : b.1.val + (n - b.1.val) = n)
        (Finsupp.single b.2.1 1) (f (n - b.1.val) (Finsupp.single b.2.2 1)) (hU b hb_mem) x h1'
    · exact ih hU' x h2

private lemma tensorHomotopyRight_support_prop {p : ℕ} {G : Type*} {C : ℕ → Type*}
    (T : ∀ k, (C k →₀ ZMod p) →ₗ[ZMod p] (C (k + 1) →₀ ZMod p))
    (P : ∀ k, C k → Prop) (n : ℕ) (U : TensorChain p G C n)
    (hU : ∀ b ∈ U.support, ∀ d ∈ (T (n - b.1.val) (Finsupp.single b.2.2 1)).support,
      P (n - b.1.val + 1) d) :
    ∀ x ∈ (tensorHomotopyRight p G T n U).support, P (n + 1 - x.1.val) x.2.2 := by
  induction U using Finsupp.induction with
  | zero => intro x hx; simp at hx
  | single_add b c U' hb hc ih =>
    have hb_mem : b ∈ (Finsupp.single b c + U').support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp hb, add_zero]
      exact hc
    have hU' : ∀ b' ∈ U'.support, ∀ d ∈ (T (n - b'.1.val) (Finsupp.single b'.2.2 1)).support,
        P (n - b'.1.val + 1) d := fun b' hb' =>
      hU b' (support_single_add_subset b c U' hb b' hb')
    intro x hx
    rw [map_add] at hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
    · rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul] at h1
      have h1' := Finsupp.support_smul h1
      have hb_eq : (Finsupp.single b (1 : ZMod p) : TensorChain p G C n) =
          tensorProdAt p G (by omega : b.1.val + (n - b.1.val) = n)
            (Finsupp.single b.2.1 1) (Finsupp.single b.2.2 1) := by
        simp [tensorProdAt_single, tensorSingleAt]
      rw [hb_eq, tensorHomotopyRight_tensorProdAt] at h1'
      have h1'' := Finsupp.support_smul h1'
      exact tensorProdAt_support_prop P (by omega : b.1.val + (n - b.1.val + 1) = n + 1)
        (Finsupp.single b.2.1 1) (T (n - b.1.val) (Finsupp.single b.2.2 1)) (hU b hb_mem) x h1''
    · exact ih hU' x h2

private lemma tensorMapRight_equiv {p : ℕ} {G : Type*} [Add G] {C D : ℕ → Type*}
    (cAct : ∀ k, G → C k → C k) (dAct : ∀ k, G → D k → D k)
    (f : ∀ k, (C k →₀ ZMod p) →ₗ[ZMod p] (D k →₀ ZMod p))
    (hf : ∀ k g, (f k).comp (Finsupp.lmapDomain (ZMod p) (ZMod p) (cAct k g)) =
      (Finsupp.lmapDomain (ZMod p) (ZMod p) (dAct k g)).comp (f k))
    (n : ℕ) (g : G) :
    (tensorMapRight p G f n).comp (tensorAction p G cAct n g) =
      (tensorAction p G dAct n g).comp (tensorMapRight p G f n) := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G C n) =
      tensorProdAt p G (by omega : a + (n - a) = n) (Finsupp.single t 1) (Finsupp.single s 1) := by
    simp [tensorProdAt_single, tensorSingleAt]
  rw [heq, tensorAction_tensorProdAt, tensorMapRight_tensorProdAt, tensorMapRight_tensorProdAt,
    tensorAction_tensorProdAt]
  congr 1
  exact congrFun (congrArg DFunLike.coe (hf (n - a) g)) (Finsupp.single s 1)

private lemma tensorMapRight_actionLeft_of_fixed {p : ℕ} {G : Type*} [Add G] {C D : ℕ → Type*}
    (dAct : ∀ k, G → D k → D k)
    (f : ∀ k, (C k →₀ ZMod p) →ₗ[ZMod p] (D k →₀ ZMod p))
    (hf : ∀ k g, (Finsupp.lmapDomain (ZMod p) (ZMod p) (dAct k g)).comp (f k) = f k)
    (n : ℕ) (g : G) :
    (tensorMapRight p G f n).comp (tensorActionLeft p G n g) =
      (tensorAction p G dAct n g).comp (tensorMapRight p G f n) := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G C n) =
      tensorProdAt p G (by omega : a + (n - a) = n) (Finsupp.single t 1) (Finsupp.single s 1) := by
    simp [tensorProdAt_single, tensorSingleAt]
  rw [heq, tensorActionLeft_tensorProdAt, barAction, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, tensorMapRight_tensorProdAt, tensorMapRight_tensorProdAt,
    tensorAction_tensorProdAt]
  congr 1
  exact (congrFun (congrArg DFunLike.coe (hf (n - a) g)) (Finsupp.single s 1)).symm

private lemma tensorMapRight_comp {p : ℕ} {G : Type*} {C D E : ℕ → Type*}
    (f : ∀ k, (C k →₀ ZMod p) →ₗ[ZMod p] (D k →₀ ZMod p))
    (g : ∀ k, (D k →₀ ZMod p) →ₗ[ZMod p] (E k →₀ ZMod p)) (n : ℕ) :
    (tensorMapRight p G g n).comp (tensorMapRight p G f n) =
      tensorMapRight p G (fun k => (g k).comp (f k)) n := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G C n) =
      tensorProdAt p G (by omega : a + (n - a) = n) (Finsupp.single t 1) (Finsupp.single s 1) := by
    simp [tensorProdAt_single, tensorSingleAt]
  rw [heq, tensorMapRight_tensorProdAt, tensorMapRight_tensorProdAt, tensorMapRight_tensorProdAt]
  rfl

private lemma tensorMapRight_id {p : ℕ} {G : Type*} {C : ℕ → Type*} (n : ℕ) :
    tensorMapRight p G (fun k => (LinearMap.id : (C k →₀ ZMod p) →ₗ[ZMod p] (C k →₀ ZMod p))) n =
      LinearMap.id := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G C n) =
      tensorProdAt p G (by omega : a + (n - a) = n) (Finsupp.single t 1) (Finsupp.single s 1) := by
    simp [tensorProdAt_single, tensorSingleAt]
  rw [heq, tensorMapRight_tensorProdAt, LinearMap.id_apply]

/-- Uniform subdivision degree making all singular simplices in a single `TensorChain` `eta`-small. -/
private lemma exists_uniform_subd_tensor {p : ℕ} {G X : Type*} [PseudoMetricSpace X] (n : ℕ)
    (U : TensorChain p G (fun k => SingSimplex k X) n) {η : ℝ} (hη : 0 < η) :
    ∃ subd : ℕ, ∀ x ∈ (tensorMapRight p G (singSd p subd) n U).support,
      SingSimplexSmall η x.2.2 := by
  have hex : ∀ b : TensorBasis G (fun k => SingSimplex k X) n,
      ∃ m : ℕ, SingChainSmall η (singSd p m (n - b.1.val) (Finsupp.single b.2.2 1)) := by
    intro b
    obtain ⟨m, hm⟩ := exists_uniform_singSd_small p (n - b.1.val) {b.2.2} hη
    exact ⟨m, hm b.2.2 (Finset.mem_singleton_self _)⟩
  let subd : ℕ := U.support.sup fun b => Classical.choose (hex b)
  refine ⟨subd, tensorMapRight_support_prop (singSd p subd) (fun _ s => SingSimplexSmall η s) n U ?_⟩
  intro b hb
  let mb := Classical.choose (hex b)
  have hle : mb ≤ subd := Finset.le_sup (f := fun b => Classical.choose (hex b)) hb
  have hsplit : subd = mb + (subd - mb) := (Nat.add_sub_of_le hle).symm
  rw [hsplit, singSd_add]
  exact singSd_small_preserve (subd - mb) (n - b.1.val) (Classical.choose_spec (hex b))

/-! ### 2. Fixed-sphere affine realization chain map `fixedAffChainMap` and `leftAugMap` -/

/-- Chain map `OrdChain p V k -> SingChain p TargetSphere k` via `sphereAffRealize emb`. -/
def fixedAffChainMap {p α k s d : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) (m : ℕ) :
    OrdChain p V m →ₗ[ZMod p] SingChain p (TargetSphere p α k s d) m :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (sphereAffRealize emb)

lemma sphereAffRealize_vadd_fixed {p α k s d m : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d)
    (hemb : ∀ v, (emb v).val ∈ FixedSubspace p α k s d)
    (g : ElemAb p α) (t : OrdTuple V m) :
    singSimplexShift g (sphereAffRealize emb t) = sphereAffRealize emb t := by
  apply ContinuousMap.ext; intro w
  change g +ᵥ sphereAffRealize emb t w = sphereAffRealize emb t w
  apply fixedSubspace_vadd_sphere
  by_cases hnd : ∀ w' : StdSimplex m,
      (∑ i : Fin (m + 1), w'.val i • (emb (t i)).val) ≠ (0 : TargetE p α k s d)
  · unfold sphereAffRealize
    split_ifs with h
    · exact (FixedSubspace p α k s d).smul_mem _
        ((FixedSubspace p α k s d).sum_mem fun i _ =>
          (FixedSubspace p α k s d).smul_mem _ (hemb (t i)))
    · exact absurd hnd h
  · unfold sphereAffRealize
    split_ifs with h
    · exact absurd h hnd
    · exact hemb (t 0)

lemma fixedAffChainMap_fixed {p α k s d : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d)
    (hemb : ∀ v, (emb v).val ∈ FixedSubspace p α k s d) (m : ℕ) (g : ElemAb p α) :
    (singAction p m g).comp (fixedAffChainMap emb m) = fixedAffChainMap emb m := by
  apply Finsupp.lhom_ext'; intro t; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, fixedAffChainMap, singAction,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, sphereAffRealize_vadd_fixed emb hemb g t]

lemma fixedAffChainMap_aug {p α k s d : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) :
    (singAug p (TargetSphere p α k s d)).comp (fixedAffChainMap emb 0) = ordAug p V := by
  apply Finsupp.lhom_ext'; intro t; apply LinearMap.ext_ring
  simp [fixedAffChainMap, singAug, ordAug, simpAug_single]

lemma fixedAffChainMap_diff {p α k s d : ℕ} [NeZero p] {V : Type*}
    (K : SimpComplex V) (emb : V → TargetSphere p α k s d)
    (hdist : ∀ F, K.IsFace F → ∀ u ∈ F, ∀ v ∈ F, dist (emb u) (emb v) < 1)
    (m : ℕ) (c : OrdChain p V (m + 1)) (hc : OrdChainIn K c) :
    singDiff p (TargetSphere p α k s d) m (fixedAffChainMap emb (m + 1) c) =
      fixedAffChainMap emb m (ordDiff p V m c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← mul_one (c t), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul]
  congr 1
  simp only [fixedAffChainMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    singDiff, ordDiff, simpDiff_single, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sphereAffRealize_face emb t (fun i1 i2 =>
    hdist _ (hc t ht) _ ((@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨i1, Finset.mem_univ i1, rfl⟩)
      _ ((@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨i2, Finset.mem_univ i2, rfl⟩)) j]

lemma sphereAffRealize_in_capCarrier {p α k s d m : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) (t : OrdTuple V m)
    (hdist : ∀ i j : Fin (m + 1), dist (emb (t i)) (emb (t j)) < (1 : ℝ) / 4) :
    SingSimplexIn (capCarrier emb (tupleVerts t)) (sphereAffRealize emb t) := by
  have hdist1 : ∀ i j, dist (emb (t i)) (emb (t j)) < 1 :=
    fun i j => (hdist i j).trans (by norm_num)
  have hnd := sphereAff_sum_ne_zero emb t hdist1
  rintro _ ⟨w, rfl⟩
  refine ⟨negSpherePt (emb (t 0)), ⟨t 0,
    (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨0, Finset.mem_univ 0, rfl⟩, rfl⟩, ?_⟩
  let v : TargetE p α k s d := ∑ i : Fin (m + 1), w.val i • (emb (t i)).val
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (hnd w)
  change @inner ℝ (TargetE p α k s d) _ (negSpherePt (emb (t 0))).val
    (sphereAffRealize emb t w).val ≤ 1 / 2
  have hval : (sphereAffRealize emb t w).val = ‖v‖⁻¹ • v := by
    unfold sphereAffRealize
    split_ifs with h
    · rfl
    · exact absurd hnd h
  rw [hval]
  change @inner ℝ (TargetE p α k s d) _ (-(emb (t 0)).val) (‖v‖⁻¹ • v) ≤ 1 / 2
  rw [inner_neg_left, targetE_inner_smul_right]
  have hinner_ge : (1 : ℝ) / 2 ≤ @inner ℝ (TargetE p α k s d) _ (emb (t 0)).val v := by
    simp only [v, targetE_inner_sum, targetE_inner_smul_right]
    have hpt : ∀ i : Fin (m + 1),
        (1 : ℝ) / 2 ≤ @inner ℝ (TargetE p α k s d) _ (emb (t 0)).val (emb (t i)).val := by
      intro i
      have hsq : ‖(emb (t 0)).val - (emb (t i)).val‖ ^ 2 =
          2 - 2 * @inner ℝ (TargetE p α k s d) _ (emb (t 0)).val (emb (t i)).val := by
        rw [norm_sub_sq_real]
        have h0 : ‖(emb (t 0)).val‖ = 1 := (emb (t 0)).property
        have hi : ‖(emb (t i)).val‖ = 1 := (emb (t i)).property
        rw [h0, hi]; ring
      have hd : ‖(emb (t 0)).val - (emb (t i)).val‖ < 1 / 4 := by
        simpa [Subtype.dist_eq, dist_eq_norm] using hdist 0 i
      nlinarith [norm_nonneg ((emb (t 0)).val - (emb (t i)).val)]
    calc (1 : ℝ) / 2 = ∑ i : Fin (m + 1), w.val i * ((1 : ℝ) / 2) := by
          rw [← Finset.sum_mul, w.property.2, one_mul]
      _ ≤ ∑ i : Fin (m + 1), w.val i *
            @inner ℝ (TargetE p α k s d) _ (emb (t 0)).val (emb (t i)).val :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (w.property.1 i)
  have hpos_prod : 0 < ‖v‖⁻¹ * @inner ℝ (TargetE p α k s d) _ (emb (t 0)).val v :=
    mul_pos (inv_pos.mpr hv_pos) (by linarith)
  linarith

/-- Left-augmented tensor map `(barAug tensor f) : TensorChain p G (OrdTuple V) n -> SingChain p X n`. -/
def leftAugMap {p : ℕ} {G V X : Type*} [TopologicalSpace X]
    (f : ∀ k, OrdChain p V k →ₗ[ZMod p] SingChain p X k) (n : ℕ) :
    TensorChain p G (OrdTuple V) n →ₗ[ZMod p] SingChain p X n :=
  Finsupp.linearCombination (ZMod p) fun ⟨a, (_, s)⟩ =>
    if ha : a.val = 0 then f n (Finsupp.single ((by omega : n - a.val = n) ▸ s) 1) else 0

lemma leftAugMap_tensorSingleAt_zero {p : ℕ} {G V X : Type*} [TopologicalSpace X]
    (f : ∀ k, OrdChain p V k →ₗ[ZMod p] SingChain p X k) (n : ℕ)
    (t : BarTuple G 0) (s : OrdTuple V n) :
    leftAugMap f n (tensorSingleAt p G (zero_add n) t s) = f n (Finsupp.single s 1) := by
  unfold leftAugMap tensorSingleAt
  rw [Finsupp.linearCombination_single, one_smul]
  simp

lemma leftAugMap_tensorSingleAt_succ {p : ℕ} {G V X : Type*} [TopologicalSpace X]
    (f : ∀ k, OrdChain p V k →ₗ[ZMod p] SingChain p X k) {a b n : ℕ}
    (h : (a + 1) + b = n) (t : BarTuple G (a + 1)) (s : OrdTuple V b) :
    leftAugMap f n (tensorSingleAt p G h t s) = 0 := by
  unfold leftAugMap tensorSingleAt
  rw [Finsupp.linearCombination_single, one_smul]
  simp

lemma leftAugMap_equiv {p : ℕ} {G V X : Type*} [TopologicalSpace X]
    [AddMonoid G] [AddAction G X] [ContinuousConstVAdd G X]
    (f : ∀ k, OrdChain p V k →ₗ[ZMod p] SingChain p X k)
    (hf : ∀ k g, (singAction (G := G) p k g).comp (f k) = f k) (n : ℕ) (g : G) :
    (leftAugMap (G := G) f n).comp (tensorActionLeft p G n g) =
      (singAction (G := G) p n g).comp (leftAugMap (G := G) f n) := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, tensorActionLeft_single, leftAugMap,
    Finsupp.linearCombination_single, one_smul]
  split_ifs with h0
  · exact (congrFun (congrArg DFunLike.coe (hf n g)) _).symm
  · simp

lemma leftAugMap_aug {p : ℕ} {G V X : Type*} [TopologicalSpace X]
    (f : ∀ k, OrdChain p V k →ₗ[ZMod p] SingChain p X k)
    (haug : (singAug p X).comp (f 0) = ordAug p V) (z : TensorChain p G (OrdTuple V) 0) :
    singAug p X (leftAugMap (G := G) f 0 z) = tensorOrdAug p G V z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z1 z2 ih1 ih2 => simp [ih1, ih2]
  | single b c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul]
    congr 1
    rcases b with ⟨⟨a, ha⟩, ⟨t, s⟩⟩
    have ha0 : a = 0 := by omega
    subst ha0
    have hs : (Finsupp.single ⟨⟨0, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G (OrdTuple V) 0) =
        tensorSingleAt p G (zero_add 0) t s := by simp [tensorSingleAt]
    rw [hs, leftAugMap_tensorSingleAt_zero]
    have h1 := congrFun (congrArg DFunLike.coe haug) (Finsupp.single s 1)
    simp only [LinearMap.comp_apply] at h1
    rw [h1, ordAug, simpAug_single, ← hs, tensorOrdAug_single]

lemma leftAugMap_diff {p : ℕ} {G V X : Type*} [TopologicalSpace X]
    (K : SimpComplex V) (f : ∀ k, OrdChain p V k →ₗ[ZMod p] SingChain p X k)
    (hdiff : ∀ k c, OrdChainIn K c → singDiff p X k (f (k + 1) c) = f k (ordDiff p V k c))
    (n : ℕ) (z : TensorChain p G (OrdTuple V) (n + 1)) (hz : TensorOrdIn K z) :
    singDiff p X n (leftAugMap (G := G) f (n + 1) z) =
      leftAugMap (G := G) f n (tensorDiff p G (ordDiff p V) n z) := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← mul_one (z b), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rcases b with ⟨⟨a, ha⟩, ⟨t, s⟩⟩
  have hsK : OrdTupleIn K s := hz ⟨⟨a, ha⟩, (t, s)⟩ hb
  have hsingle : ∀ (b' : ℕ) (hab : a + b' = n + 1) (s' : OrdTuple V b'), OrdTupleIn K s' →
      singDiff p X n (leftAugMap (G := G) f (n + 1) (tensorSingleAt p G hab t s')) =
        leftAugMap (G := G) f n (tensorDiff p G (ordDiff p V) n (tensorSingleAt p G hab t s')) := by
    intro b' hab s' hs'
    cases a with
    | zero =>
      cases b' with
      | zero => omega
      | succ b1 =>
        have hb1 : b1 = n := by omega
        subst b1
        rw [leftAugMap_tensorSingleAt_zero, ← tensorProdAt_single, tensorDiff_tensorProdAt_zero_succ,
          hdiff n (Finsupp.single s' 1) (ordChainIn_single hs' 1)]
        induction ordDiff p V n (Finsupp.single s' 1) using Finsupp.induction_linear with
        | zero => simp
        | add u1 u2 ih1 ih2 => simp [map_add, ih1, ih2]
        | single s0 c0 =>
          rw [← mul_one c0, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul,
            tensorProdAt_single, leftAugMap_tensorSingleAt_zero]
    | succ a1 =>
      rw [leftAugMap_tensorSingleAt_succ, map_zero]
      cases a1 with
      | zero =>
        cases b' with
        | zero =>
          have hn0 : n = 0 := by omega
          subst hn0
          rw [← tensorProdAt_single, tensorDiff_tensorProdAt_succ_zero, barDiff, simpDiff_single,
            Fin.sum_univ_two, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
            map_smul, LinearMap.smul_apply, map_add, map_smul, map_smul,
            tensorProdAt_single, tensorProdAt_single,
            leftAugMap_tensorSingleAt_zero, leftAugMap_tensorSingleAt_zero]
          simp
        | succ b1 =>
          have hb1 : b1 + 1 = n := by omega
          rw [← tensorProdAt_single, tensorDiff_tensorProdAt_succ_succ, map_add, map_smul]
          have h2 : leftAugMap f n (tensorProdAt p G (by omega : 1 + b1 = n)
              (Finsupp.single t 1) (ordDiff p V b1 (Finsupp.single s' 1))) = 0 := by
            induction ordDiff p V b1 (Finsupp.single s' 1) using Finsupp.induction_linear with
            | zero => simp
            | add u1 u2 ih1 ih2 => simp [map_add, ih1, ih2]
            | single s0 c0 =>
              rw [← mul_one c0, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul,
                tensorProdAt_single, leftAugMap_tensorSingleAt_succ, smul_zero]
          rw [h2, smul_zero, add_zero, barDiff, simpDiff_single, Fin.sum_univ_two, map_add,
            LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
            map_add, map_smul, map_smul, tensorProdAt_single, tensorProdAt_single]
          subst hb1
          rw [leftAugMap_tensorSingleAt_zero, leftAugMap_tensorSingleAt_zero]
          simp
      | succ a2 =>
        cases b' with
        | zero =>
          rw [← tensorProdAt_single, tensorDiff_tensorProdAt_succ_zero]
          induction barDiff p G (a2 + 1) (Finsupp.single t 1) using Finsupp.induction_linear with
          | zero => simp
          | add u1 u2 ih1 ih2 => simp [map_add, LinearMap.add_apply, ← ih1, ← ih2]
          | single t0 c0 =>
            rw [← mul_one c0, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, LinearMap.smul_apply,
              map_smul, tensorProdAt_single, leftAugMap_tensorSingleAt_succ, smul_zero]
        | succ b1 =>
          rw [← tensorProdAt_single, tensorDiff_tensorProdAt_succ_succ, map_add, map_smul]
          have h1 : leftAugMap f n (tensorProdAt p G (by omega : (a2 + 1) + (b1 + 1) = n)
              (barDiff p G (a2 + 1) (Finsupp.single t 1)) (Finsupp.single s' 1)) = 0 := by
            induction barDiff p G (a2 + 1) (Finsupp.single t 1) using Finsupp.induction_linear with
            | zero => simp
            | add u1 u2 ih1 ih2 => simp [map_add, LinearMap.add_apply, ih1, ih2]
            | single t0 c0 =>
              rw [← mul_one c0, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, LinearMap.smul_apply,
                map_smul, tensorProdAt_single, leftAugMap_tensorSingleAt_succ, smul_zero]
          have h2 : leftAugMap f n (tensorProdAt p G (by omega : (a2 + 2) + b1 = n)
              (Finsupp.single t 1) (ordDiff p V b1 (Finsupp.single s' 1))) = 0 := by
            induction ordDiff p V b1 (Finsupp.single s' 1) using Finsupp.induction_linear with
            | zero => simp
            | add u1 u2 ih1 ih2 => simp [map_add, ih1, ih2]
            | single s0 c0 =>
              rw [← mul_one c0, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul,
                tensorProdAt_single, leftAugMap_tensorSingleAt_succ, smul_zero]
          rw [h1, h2, smul_zero, add_zero]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G (OrdTuple V) (n + 1)) =
      tensorSingleAt p G (by omega : a + (n + 1 - a) = n + 1) t s := by simp [tensorSingleAt]
  rw [heq]
  exact hsingle (n + 1 - a) (by omega) s hsK

/-! ### 3. Core homological contradiction (Steps A-D, cast-free on degrees `m' + 1`, `q' + 1`) -/

private lemma tensorDiff_tensorProd_coinv {p : ℕ} {G V : Type*} [AddCommGroup G]
    (m' q' : ℕ)
    (zG : BarChain p G (m' + 1))
    (S : Finset (G × BarChain p G m'))
    (hzG_diff : barDiff p G m' zG = ∑ x ∈ S, (barAction p m' x.1 x.2 - x.2))
    (cFix : OrdChain p V (q' + 1))
    (hcFix_diff : ordDiff p V q' cFix = 0) :
    tensorDiff p G (ordDiff p V) ((m' + 1) + q') (tensorProd p G (m' + 1) (q' + 1) zG cFix) =
      ∑ x ∈ S, (tensorActionLeft p G ((m' + 1) + q') x.1
          (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix) -
        tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix) := by
  unfold tensorProd
  rw [tensorDiff_tensorProdAt_succ_succ, hcFix_diff, map_zero, smul_zero, add_zero, hzG_diff,
    map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sub, LinearMap.sub_apply, tensorActionLeft_tensorProdAt]

private lemma homological_contradiction_comb {p : ℕ} [Fact p.Prime]
    {G V X : Type*} [AddCommGroup G] [PseudoMetricSpace X] [AddAction G X] [ContinuousConstVAdd G X]
    (m' q' : ℕ)
    (K : SimpComplex V)
    (zG : BarChain p G (m' + 1))
    (S : Finset (G × BarChain p G m'))
    (hzG_diff : barDiff p G m' zG = ∑ x ∈ S, (barAction p m' x.1 x.2 - x.2))
    (cFix : OrdChain p V (q' + 1))
    (hcFix_in : OrdChainIn K cFix)
    (hcFix_diff : ordDiff p V q' cFix = 0)
    (f : ∀ k, OrdChain p V k →ₗ[ZMod p] SingChain p X k)
    (F1 : ∀ k, TensorChain p G (OrdTuple V) k →ₗ[ZMod p] SingChain p X k)
    (H : ∀ k, TensorChain p G (OrdTuple V) k →ₗ[ZMod p] SingChain p X (k + 1))
    (hH_eq : ∀ k g, (H k).comp (tensorActionLeft p G k g) = (singAction (G := G) p (k + 1) g).comp (H k))
    (hH0 : ∀ z, TensorOrdIn K z → singDiff p X 0 (H 0 z) = F1 0 z - leftAugMap (G := G) f 0 z)
    (hHs : ∀ k, k + 1 ≤ (m' + 1) + (q' + 1) → ∀ z, TensorOrdIn K z →
      singDiff p X (k + 1) (H (k + 1) z) + H k (tensorDiff p G (ordDiff p V) k z) =
        F1 (k + 1) z - leftAugMap (G := G) f (k + 1) z)
    (cMap : ∀ k, BarChain p G k →ₗ[ZMod p] SingChain p X k)
    (Khom : ∀ k, TensorChain p G (OrdTuple V) k →ₗ[ZMod p] SingChain p X (k + 1))
    (hK_eq : ∀ k g, (Khom k).comp (tensorActionLeft p G k g) = (singAction (G := G) p (k + 1) g).comp (Khom k))
    (hK0 : ∀ z, TensorOrdIn K z →
      singDiff p X 0 (Khom 0 z) = F1 0 z - (cMap 0) (tensorRightAug p G V 0 z))
    (hKs : ∀ k, k + 1 ≤ (m' + 1) + (q' + 1) → ∀ z, TensorOrdIn K z →
      singDiff p X (k + 1) (Khom (k + 1) z) + Khom k (tensorDiff p G (ordDiff p V) k z) =
        F1 (k + 1) z - (cMap (k + 1)) (tensorRightAug p G V (k + 1) z)) :
    ∃ (U : TensorChain p G (fun k => SingSimplex k X) (((m' + 1) + q') + 1 + 1))
      (Vx : G × BarChain p G m' → TensorChain p G (fun k => SingSimplex k X) (((m' + 1) + q') + 1)),
      tensorMapRight p G f (((m' + 1) + q') + 1) (tensorProd p G (m' + 1) (q' + 1) zG cFix) =
        tensorDiff p G (singDiff p X) (((m' + 1) + q') + 1) U +
          ∑ x ∈ S, (tensorAction p G (fun _ => singSimplexShift) (((m' + 1) + q') + 1) x.1 (Vx x) - Vx x) := by
  have hZ0_in : TensorOrdIn K (tensorProd p G (m' + 1) (q' + 1) zG cFix) := fun b hb =>
    tensorProdAt_support_prop (D := OrdTuple V) (fun _ s => OrdTupleIn K s)
      rfl zG cFix hcFix_in b hb
  have hZ0_diff := tensorDiff_tensorProd_coinv m' q' zG S hzG_diff cFix hcFix_diff
  have hStepB := liftHomotopy_eq K (((m' + 1) + q') + 1) (singDiff p X) F1 (leftAugMap (G := G) f) H
    hH0 hHs ((m' + 1) + q') le_rfl (tensorProd p G (m' + 1) (q' + 1) zG cFix) hZ0_in
  have hLiftF2 : liftMap p G (leftAugMap (G := G) f) (((m' + 1) + q') + 1)
      (tensorProd p G (m' + 1) (q' + 1) zG cFix) =
      tensorMapRight p G f (((m' + 1) + q') + 1) (tensorProd p G (m' + 1) (q' + 1) zG cFix) := by
    rw [liftMap_trivial_right p G f (leftAugMap (G := G) f)
      (fun k t s => leftAugMap_tensorSingleAt_zero f k t s)
      (fun k a b hab t s => leftAugMap_tensorSingleAt_succ f hab t s) (((m' + 1) + q') + 1)]
  rw [hLiftF2] at hStepB
  have hStepC := liftHomotopy_eq K (((m' + 1) + q') + 1) (singDiff p X) F1
    (fun k => (cMap k).comp (tensorRightAug p G V k)) Khom hK0 hKs ((m' + 1) + q') le_rfl
    (tensorProd p G (m' + 1) (q' + 1) zG cFix) hZ0_in
  have hKill : liftMap p G (fun k => (cMap k).comp (tensorRightAug p G V k)) (((m' + 1) + q') + 1)
      (tensorProd p G (m' + 1) (q' + 1) zG cFix) = 0 :=
    liftMap_factor_aug p G V cMap
      (rfl : (m' + 1) + (q' + 1) = ((m' + 1) + q') + 1) zG cFix
  rw [hKill, sub_zero] at hStepC
  have hK_eq' : ∀ (k : ℕ) (g : G), (Khom k).comp (tensorActionLeft p G k g) =
      (Finsupp.lmapDomain (ZMod p) (ZMod p) (singSimplexShift g)).comp (Khom k) := hK_eq
  have hH_eq' : ∀ (k : ℕ) (g : G), (H k).comp (tensorActionLeft p G k g) =
      (Finsupp.lmapDomain (ZMod p) (ZMod p) (singSimplexShift g)).comp (H k) := hH_eq
  refine ⟨liftHomotopy p G Khom (((m' + 1) + q') + 1) (tensorProd p G (m' + 1) (q' + 1) zG cFix) -
      liftHomotopy p G H (((m' + 1) + q') + 1) (tensorProd p G (m' + 1) (q' + 1) zG cFix),
    fun x => liftHomotopy p G Khom ((m' + 1) + q')
        (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix) -
      liftHomotopy p G H ((m' + 1) + q')
        (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix), ?_⟩
  have hsub : tensorMapRight p G f (((m' + 1) + q') + 1) (tensorProd p G (m' + 1) (q' + 1) zG cFix) =
      (tensorDiff p G (singDiff p X) (((m' + 1) + q') + 1)
          (liftHomotopy p G Khom (((m' + 1) + q') + 1) (tensorProd p G (m' + 1) (q' + 1) zG cFix)) +
        liftHomotopy p G Khom ((m' + 1) + q')
          (tensorDiff p G (ordDiff p V) ((m' + 1) + q') (tensorProd p G (m' + 1) (q' + 1) zG cFix))) -
      (tensorDiff p G (singDiff p X) (((m' + 1) + q') + 1)
          (liftHomotopy p G H (((m' + 1) + q') + 1) (tensorProd p G (m' + 1) (q' + 1) zG cFix)) +
        liftHomotopy p G H ((m' + 1) + q')
          (tensorDiff p G (ordDiff p V) ((m' + 1) + q') (tensorProd p G (m' + 1) (q' + 1) zG cFix))) := by
    rw [hStepB, hStepC, sub_sub_cancel]
  rw [hsub, hZ0_diff, map_sum, map_sum, add_sub_add_comm, ← map_sub, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ x ∈ S,
        ((liftHomotopy p G Khom ((m' + 1) + q'))
            ((tensorActionLeft p G ((m' + 1) + q') x.1)
                (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix) -
              tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix) -
          (liftHomotopy p G H ((m' + 1) + q'))
            ((tensorActionLeft p G ((m' + 1) + q') x.1)
                (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix) -
              tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix))) =
      ∑ x ∈ S,
        ((tensorAction p G (C := fun k => SingSimplex k X) (fun _ => singSimplexShift) (((m' + 1) + q') + 1) x.1)
            ((liftHomotopy p G (D := fun k => SingSimplex k X) Khom ((m' + 1) + q'))
                (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix) -
              (liftHomotopy p G (D := fun k => SingSimplex k X) H ((m' + 1) + q'))
                (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix)) -
          ((liftHomotopy p G (D := fun k => SingSimplex k X) Khom ((m' + 1) + q'))
              (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix) -
            (liftHomotopy p G (D := fun k => SingSimplex k X) H ((m' + 1) + q'))
              (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have eK := congrFun (congrArg DFunLike.coe
      (liftHomotopy_equiv p G (C := OrdTuple V) (D := fun k => SingSimplex k X)
        (fun k => singSimplexShift (k := k)) Khom hK_eq' ((m' + 1) + q') x.1))
      (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix)
    have eH := congrFun (congrArg DFunLike.coe
      (liftHomotopy_equiv p G (C := OrdTuple V) (D := fun k => SingSimplex k X)
        (fun k => singSimplexShift (k := k)) H hH_eq' ((m' + 1) + q') x.1))
      (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix)
    simp only [LinearMap.comp_apply] at eK eH
    rw [map_sub, map_sub, eK, eH, sub_sub_sub_comm, ← map_sub]
  rw [hsum]

private lemma dEval_ezMap_sd_eq_zero {p : ℕ} [Fact p.Prime]
    {G X ι : Type*} [AddCommGroup G] [PseudoMetricSpace X] [AddAction G X] [ContinuousConstVAdd G X]
    (M' subd : ℕ) (η : ℝ)
    (Θ : DCochain p G X (M' + 1))
    (hΘ_inv : DCochainInv Θ)
    (hΘ_closed : ∀ σ : DSimplex G X (M' + 1 + 1), SingSimplexSmall η σ.2 → dCobdry Θ σ = 0)
    (Y : TensorChain p G (fun k => SingSimplex k X) (M' + 1))
    (U : TensorChain p G (fun k => SingSimplex k X) (M' + 1 + 1))
    (S : Finset ι) (gOf : ι → G)
    (Vx : ι → TensorChain p G (fun k => SingSimplex k X) (M' + 1))
    (hComb : Y = tensorDiff p G (singDiff p X) (M' + 1) U +
      ∑ x ∈ S, (tensorAction p G (fun _ => singSimplexShift) (M' + 1) (gOf x) (Vx x) - Vx x))
    (hU_small : ∀ x ∈ (tensorMapRight p G (singSd p subd) (M' + 1 + 1) U).support,
      SingSimplexSmall η x.2.2) :
    dEval Θ (ezMap p G X (M' + 1) (tensorMapRight p G (singSd p subd) (M' + 1) Y)) = 0 := by
  have hΘ_act : ∀ (g : G) (c : DChain p G X (M' + 1)),
      dEval Θ (dAction p (M' + 1) g c) = dEval Θ c := dEval_dAction hΘ_inv
  have hsd_eq' : ∀ (k : ℕ) (g : G),
      (singSd p (X := X) subd k).comp (Finsupp.lmapDomain (ZMod p) (ZMod p) (singSimplexShift g)) =
        (Finsupp.lmapDomain (ZMod p) (ZMod p) (singSimplexShift g)).comp (singSd p (X := X) subd k) :=
    fun k g => singSd_equiv p subd k g
  rw [hComb, map_add, map_sum, map_add, map_sum, map_add, map_sum]
  have hT1 : dEval Θ (ezMap p G X (M' + 1)
      (tensorMapRight p G (singSd p subd) (M' + 1) (tensorDiff p G (singDiff p X) (M' + 1) U))) = 0 := by
    have hcomm := congrFun (congrArg DFunLike.coe
      (tensorMapRight_comp_tensorDiff p G (singDiff p X) (singDiff p X) (singSd p subd)
        (fun k => (singSd_comp_singDiff p subd k).symm) (M' + 1))) U
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm]
    have hez := congrFun (congrArg DFunLike.coe (ezMap_comp_tensorDiff p G X (M' + 1)))
      (tensorMapRight p G (singSd p subd) (M' + 1 + 1) U)
    simp only [LinearMap.comp_apply] at hez
    rw [← hez, ← dEval_dCobdry]
    exact dEval_eq_zero_of_support _ _ fun σ hσ =>
      hΘ_closed σ (ezMap_small hU_small σ hσ)
  have hT2 : ∑ x ∈ S, dEval Θ (ezMap p G X (M' + 1)
      (tensorMapRight p G (singSd p subd) (M' + 1)
        (tensorAction p G (fun _ => singSimplexShift) (M' + 1) (gOf x) (Vx x) - Vx x))) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hsd_eq := congrFun (congrArg DFunLike.coe
      (tensorMapRight_equiv (fun _ => singSimplexShift) (fun _ => singSimplexShift)
        (singSd p subd) hsd_eq' (M' + 1) (gOf x))) (Vx x)
    have hez_eq := congrFun (congrArg DFunLike.coe (ezMap_equiv p (M' + 1) (gOf x)))
      (tensorMapRight p G (singSd p subd) (M' + 1) (Vx x))
    simp only [LinearMap.comp_apply] at hsd_eq hez_eq
    rw [map_sub, hsd_eq, map_sub, hez_eq, map_sub, hΘ_act, sub_self]
  rw [hT1, hT2, add_zero]

private lemma dEval_ezMap_eq_of_sd {p : ℕ} [Fact p.Prime]
    {G X ι : Type*} [AddCommGroup G] [PseudoMetricSpace X] [AddAction G X] [ContinuousConstVAdd G X]
    (M' subd : ℕ) (η : ℝ)
    (Θ : DCochain p G X (M' + 1))
    (hΘ_inv : DCochainInv Θ)
    (hΘ_closed : ∀ σ : DSimplex G X (M' + 1 + 1), SingSimplexSmall η σ.2 → dCobdry Θ σ = 0)
    (Y : TensorChain p G (fun k => SingSimplex k X) (M' + 1))
    (S : Finset ι) (gOf : ι → G)
    (Wx : ι → TensorChain p G (fun k => SingSimplex k X) M')
    (hY_small : ∀ b ∈ Y.support, SingSimplexSmall η b.2.2)
    (hY_diff : tensorDiff p G (singDiff p X) M' Y =
      ∑ x ∈ S, (tensorAction p G (fun _ => singSimplexShift) M' (gOf x) (Wx x) - Wx x)) :
    dEval Θ (ezMap p G X (M' + 1) (tensorMapRight p G (singSd p subd) (M' + 1) Y)) -
      dEval Θ (ezMap p G X (M' + 1) Y) = 0 := by
  have hΘ_act : ∀ (g : G) (c : DChain p G X (M' + 1)),
      dEval Θ (dAction p (M' + 1) g c) = dEval Θ c := dEval_dAction hΘ_inv
  have hsdh_eq' : ∀ (k : ℕ) (g : G),
      (singSdHomotopy p (X := X) subd k).comp
          (Finsupp.lmapDomain (ZMod p) (ZMod p) (singSimplexShift g)) =
        (Finsupp.lmapDomain (ZMod p) (ZMod p) (singSimplexShift g)).comp
          (singSdHomotopy p (X := X) subd k) :=
    fun k g => singSdHomotopy_equiv p subd k g
  have hY_hom : tensorMapRight p G (singSd p subd) (M' + 1) Y - Y =
      tensorDiff p G (singDiff p X) (M' + 1)
        (tensorHomotopyRight p G (singSdHomotopy p subd) (M' + 1) Y) +
      tensorHomotopyRight p G (singSdHomotopy p subd) M'
        (tensorDiff p G (singDiff p X) M' Y) := by
    have h1 := congrFun (congrArg DFunLike.coe
      ((tensorHomotopyRight_eq p G (singDiff p X) (singSd p subd)
        (fun k => (LinearMap.id : SingChain p X k →ₗ[ZMod p] SingChain p X k))
        (singSdHomotopy p subd) (singSd_homotopic_id p subd).1
        (singSd_homotopic_id p subd).2).2 M')) Y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply] at h1
    rw [tensorMapRight_id, LinearMap.id_apply] at h1
    exact h1.symm
  rw [← map_sub, ← map_sub, hY_hom, map_add, map_add]
  have hA : dEval Θ (ezMap p G X (M' + 1)
      (tensorDiff p G (singDiff p X) (M' + 1)
        (tensorHomotopyRight p G (singSdHomotopy p subd) (M' + 1) Y))) = 0 := by
    have hez := congrFun (congrArg DFunLike.coe (ezMap_comp_tensorDiff p G X (M' + 1)))
      (tensorHomotopyRight p G (singSdHomotopy p subd) (M' + 1) Y)
    simp only [LinearMap.comp_apply] at hez
    rw [← hez, ← dEval_dCobdry]
    refine dEval_eq_zero_of_support _ _ fun σ hσ => hΘ_closed σ (ezMap_small ?_ σ hσ)
    refine tensorHomotopyRight_support_prop (singSdHomotopy p subd)
      (fun _ s => SingSimplexSmall η s) (M' + 1) Y fun b hb d hd => ?_
    exact singSdHomotopy_small_preserve subd (M' + 1 - b.1.val)
      (fun s hs => by
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)]
        exact hY_small b hb) d hd
  have hB : dEval Θ (ezMap p G X (M' + 1)
      (tensorHomotopyRight p G (singSdHomotopy p subd) M'
        (tensorDiff p G (singDiff p X) M' Y))) = 0 := by
    rw [hY_diff, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hTeq := congrFun (congrArg DFunLike.coe
      (tensorHomotopyRight_equiv p G (fun _ => singSimplexShift) (singSdHomotopy p subd)
        hsdh_eq' M' (gOf x))) (Wx x)
    have hez_eq := congrFun (congrArg DFunLike.coe (ezMap_equiv p (M' + 1) (gOf x)))
      (tensorHomotopyRight p G (singSdHomotopy p subd) M' (Wx x))
    simp only [LinearMap.comp_apply] at hTeq hez_eq
    rw [map_sub, hTeq, map_sub, hez_eq, map_sub, hΘ_act, sub_self]
  rw [hA, hB, add_zero]

private theorem homological_contradiction {p : ℕ} [Fact p.Prime]
    {G V X : Type*} [AddCommGroup G] [PseudoMetricSpace X] [AddAction G X] [ContinuousConstVAdd G X]
    (m' q' : ℕ)
    (K : SimpComplex V) (FixedSet : Set X) (η : ℝ) (hη : 0 < η)
    (Θ : DCochain p G X ((m' + 1) + (q' + 1)))
    (hΘ_inv : DCochainInv Θ)
    (hΘ_closed : ∀ σ : DSimplex G X ((m' + 1) + (q' + 1) + 1),
      SingSimplexSmall η σ.2 → dCobdry Θ σ = 0)
    (u : DCochain p G X (m' + 1)) (v : DCochain p G X (q' + 1))
    (uBar : BarTuple G (m' + 1) → ZMod p) (vSing : SingSimplex (q' + 1) X → ZMod p)
    (hu : ∀ t σ, u (t, σ) = uBar t) (hv : ∀ t σ, v (t, σ) = vSing σ)
    (hu_degen : ∀ t : BarTuple G (m' + 1), (∃ i : Fin (m' + 1), t i.castSucc = t i.succ) → uBar t = 0)
    (hΘ_fix : ∀ σ : DSimplex G X ((m' + 1) + (q' + 1)),
      SingSimplexIn FixedSet σ.2 → Θ σ = dCup rfl u v σ)
    (zG : BarChain p G (m' + 1))
    (S : Finset (G × BarChain p G m'))
    (hzG_diff : barDiff p G m' zG = ∑ x ∈ S, (barAction p m' x.1 x.2 - x.2))
    (hzG_ne : Finsupp.linearCombination (ZMod p) uBar zG ≠ 0)
    (cFix : OrdChain p V (q' + 1))
    (hcFix_in : OrdChainIn K cFix)
    (hcFix_diff : ordDiff p V q' cFix = 0)
    (f : ∀ k, OrdChain p V k →ₗ[ZMod p] SingChain p X k)
    (hf_fixed : ∀ k g, (singAction (G := G) p k g).comp (f k) = f k)
    (hf_diff : ∀ k c, OrdChainIn K c → singDiff p X k (f (k + 1) c) = f k (ordDiff p V k c))
    (hf_small : SingChainSmall η (f (q' + 1) cFix))
    (hf_in : SingChainIn FixedSet (f (q' + 1) cFix))
    (hf_ne : Finsupp.linearCombination (ZMod p) vSing (f (q' + 1) cFix) ≠ 0)
    (F1 : ∀ k, TensorChain p G (OrdTuple V) k →ₗ[ZMod p] SingChain p X k)
    (H : ∀ k, TensorChain p G (OrdTuple V) k →ₗ[ZMod p] SingChain p X (k + 1))
    (hH_eq : ∀ k g, (H k).comp (tensorActionLeft p G k g) = (singAction (G := G) p (k + 1) g).comp (H k))
    (hH0 : ∀ z, TensorOrdIn K z → singDiff p X 0 (H 0 z) = F1 0 z - leftAugMap (G := G) f 0 z)
    (hHs : ∀ k, k + 1 ≤ (m' + 1) + (q' + 1) → ∀ z, TensorOrdIn K z →
      singDiff p X (k + 1) (H (k + 1) z) + H k (tensorDiff p G (ordDiff p V) k z) =
        F1 (k + 1) z - leftAugMap (G := G) f (k + 1) z)
    (cMap : ∀ k, BarChain p G k →ₗ[ZMod p] SingChain p X k)
    (Khom : ∀ k, TensorChain p G (OrdTuple V) k →ₗ[ZMod p] SingChain p X (k + 1))
    (hK_eq : ∀ k g, (Khom k).comp (tensorActionLeft p G k g) = (singAction (G := G) p (k + 1) g).comp (Khom k))
    (hK0 : ∀ z, TensorOrdIn K z →
      singDiff p X 0 (Khom 0 z) = F1 0 z - (cMap 0) (tensorRightAug p G V 0 z))
    (hKs : ∀ k, k + 1 ≤ (m' + 1) + (q' + 1) → ∀ z, TensorOrdIn K z →
      singDiff p X (k + 1) (Khom (k + 1) z) + Khom k (tensorDiff p G (ordDiff p V) k z) =
        F1 (k + 1) z - (cMap (k + 1)) (tensorRightAug p G V (k + 1) z)) :
    False := by
  obtain ⟨U, Vx, hComb⟩ := homological_contradiction_comb m' q' K zG S hzG_diff cFix hcFix_in
    hcFix_diff f F1 H hH_eq hH0 hHs cMap Khom hK_eq hK0 hKs
  obtain ⟨subd, hU_small⟩ := exists_uniform_subd_tensor (((m' + 1) + q') + 1 + 1) U hη
  have hZeroSubd := dEval_ezMap_sd_eq_zero ((m' + 1) + q') subd η Θ hΘ_inv hΘ_closed
    (tensorMapRight p G f (((m' + 1) + q') + 1) (tensorProd p G (m' + 1) (q' + 1) zG cFix))
    U S Prod.fst Vx hComb hU_small
  have hY_eq : tensorMapRight p G f (((m' + 1) + q') + 1)
      (tensorProd p G (m' + 1) (q' + 1) zG cFix) =
      tensorProd p G (m' + 1) (q' + 1) zG (f (q' + 1) cFix) :=
    tensorMapRight_tensorProdAt p G f (rfl : (m' + 1) + (q' + 1) = ((m' + 1) + q') + 1) zG cFix
  rw [hY_eq] at hZeroSubd
  have hY_small : ∀ b ∈ (tensorProd p G (C := fun k => SingSimplex k X)
      (m' + 1) (q' + 1) zG (f (q' + 1) cFix)).support,
      SingSimplexSmall η b.2.2 :=
    tensorProdAt_support_prop (D := fun k => SingSimplex k X)
      (fun _ s => SingSimplexSmall η s) rfl zG (f (q' + 1) cFix) hf_small
  have hf_fixed' : ∀ (k : ℕ) (g : G),
      (Finsupp.lmapDomain (ZMod p) (ZMod p) (singSimplexShift g)).comp (f k) = f k := hf_fixed
  have hY_diff : tensorDiff p G (singDiff p X) ((m' + 1) + q')
      (tensorProd p G (m' + 1) (q' + 1) zG (f (q' + 1) cFix)) =
      ∑ x ∈ S, (tensorAction p G (fun _ => singSimplexShift) ((m' + 1) + q') x.1
        (tensorMapRight p G f ((m' + 1) + q')
          (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix)) -
        tensorMapRight p G f ((m' + 1) + q')
          (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix)) := by
    unfold tensorProd
    rw [tensorDiff_tensorProdAt_succ_succ, hf_diff q' cFix hcFix_in, hcFix_diff, map_zero,
      map_zero, smul_zero, add_zero, hzG_diff, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sub, LinearMap.sub_apply]
    have hw1 : tensorMapRight p G f ((m' + 1) + q')
        (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix) =
        tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 (f (q' + 1) cFix) :=
      tensorMapRight_tensorProdAt p G f _ x.2 cFix
    have hact := congrFun (congrArg DFunLike.coe
      (tensorMapRight_actionLeft_of_fixed (fun _ => singSimplexShift) f hf_fixed'
        ((m' + 1) + q') x.1))
      (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix)
    simp only [LinearMap.comp_apply] at hact
    rw [← hact, hw1, tensorActionLeft_tensorProdAt, tensorMapRight_tensorProdAt]
  have hSub := dEval_ezMap_eq_of_sd ((m' + 1) + q') subd η Θ hΘ_inv hΘ_closed
    (tensorProd p G (m' + 1) (q' + 1) zG (f (q' + 1) cFix)) S Prod.fst
    (fun x => tensorMapRight p G f ((m' + 1) + q')
      (tensorProdAt p G (by omega : m' + (q' + 1) = (m' + 1) + q') x.2 cFix))
    hY_small hY_diff
  have hZeroOrig : dEval Θ (ezMap p G X ((m' + 1) + (q' + 1))
      (tensorProd p G (m' + 1) (q' + 1) zG (f (q' + 1) cFix))) = 0 := by
    rw [hZeroSubd, zero_sub, neg_eq_zero] at hSub
    exact hSub
  have hIn : ∀ σ ∈ (ezMap p G X ((m' + 1) + (q' + 1))
      (tensorProd p G (m' + 1) (q' + 1) zG (f (q' + 1) cFix))).support,
      SingSimplexIn FixedSet σ.2 :=
    ezMap_in (tensorProdAt_support_prop (D := fun k => SingSimplex k X)
      (fun _ s => SingSimplexIn FixedSet s) rfl zG (f (q' + 1) cFix) hf_in)
  have hCupEq : dEval Θ (ezMap p G X ((m' + 1) + (q' + 1))
      (tensorProd p G (m' + 1) (q' + 1) zG (f (q' + 1) cFix))) =
      dEval (dCup (rfl : (m' + 1) + (q' + 1) = (m' + 1) + (q' + 1)) u v)
        (ezMap p G X ((m' + 1) + (q' + 1)) (tensorProd p G (m' + 1) (q' + 1) zG (f (q' + 1) cFix))) :=
    dEval_congr_support _ _ _ fun σ hσ => hΘ_fix σ (hIn σ hσ)
  rw [hCupEq, dEval_dCup_ezMap_collapse u v uBar vSing hu hv hu_degen zG (f (q' + 1) cFix)] at hZeroOrig
  exact mul_ne_zero hzG_ne hf_ne hZeroOrig

/-- Wrapper unfolding `0 < a` and `0 < b` without dependent casts. -/
private theorem homological_contradiction_pos {p : ℕ} [Fact p.Prime]
    {G V X : Type*} [AddCommGroup G] [PseudoMetricSpace X] [AddAction G X] [ContinuousConstVAdd G X]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (K : SimpComplex V) (FixedSet : Set X) (η : ℝ) (hη : 0 < η)
    (Θ : DCochain p G X (a + b))
    (hΘ_inv : DCochainInv Θ)
    (hΘ_closed : ∀ σ : DSimplex G X (a + b + 1), SingSimplexSmall η σ.2 → dCobdry Θ σ = 0)
    (u : DCochain p G X a) (v : DCochain p G X b)
    (uBar : BarTuple G a → ZMod p) (vSing : SingSimplex b X → ZMod p)
    (hu : ∀ t σ, u (t, σ) = uBar t) (hv : ∀ t σ, v (t, σ) = vSing σ)
    (hu_degen : ∀ t : BarTuple G a, (∃ i : Fin a, t i.castSucc = t i.succ) → uBar t = 0)
    (hΘ_fix : ∀ σ : DSimplex G X (a + b), SingSimplexIn FixedSet σ.2 → Θ σ = dCup rfl u v σ)
    (zG : BarChain p G a) (hzG_cyc : IsBarCoinvCycle zG)
    (hzG_ne : Finsupp.linearCombination (ZMod p) uBar zG ≠ 0)
    (cFix : OrdChain p V b) (hcFix_in : OrdChainIn K cFix)
    (hcFix_diff : 0 < b → ordDiff p V (b - 1) ((show b - 1 + 1 = b by omega) ▸ cFix) = 0)
    (f : ∀ k, OrdChain p V k →ₗ[ZMod p] SingChain p X k)
    (hf_fixed : ∀ k g, (singAction (G := G) p k g).comp (f k) = f k)
    (hf_diff : ∀ k c, OrdChainIn K c → singDiff p X k (f (k + 1) c) = f k (ordDiff p V k c))
    (hf_small : SingChainSmall η (f b cFix))
    (hf_in : SingChainIn FixedSet (f b cFix))
    (hf_ne : Finsupp.linearCombination (ZMod p) vSing (f b cFix) ≠ 0)
    (F1 : ∀ k, TensorChain p G (OrdTuple V) k →ₗ[ZMod p] SingChain p X k)
    (H : ∀ k, TensorChain p G (OrdTuple V) k →ₗ[ZMod p] SingChain p X (k + 1))
    (hH_eq : ∀ k g, (H k).comp (tensorActionLeft p G k g) = (singAction (G := G) p (k + 1) g).comp (H k))
    (hH0 : ∀ z, TensorOrdIn K z → singDiff p X 0 (H 0 z) = F1 0 z - leftAugMap (G := G) f 0 z)
    (hHs : ∀ k, k + 1 ≤ a + b → ∀ z, TensorOrdIn K z →
      singDiff p X (k + 1) (H (k + 1) z) + H k (tensorDiff p G (ordDiff p V) k z) =
        F1 (k + 1) z - leftAugMap (G := G) f (k + 1) z)
    (cMap : ∀ k, BarChain p G k →ₗ[ZMod p] SingChain p X k)
    (Khom : ∀ k, TensorChain p G (OrdTuple V) k →ₗ[ZMod p] SingChain p X (k + 1))
    (hK_eq : ∀ k g, (Khom k).comp (tensorActionLeft p G k g) = (singAction (G := G) p (k + 1) g).comp (Khom k))
    (hK0 : ∀ z, TensorOrdIn K z →
      singDiff p X 0 (Khom 0 z) = F1 0 z - (cMap 0) (tensorRightAug p G V 0 z))
    (hKs : ∀ k, k + 1 ≤ a + b → ∀ z, TensorOrdIn K z →
      singDiff p X (k + 1) (Khom (k + 1) z) + Khom k (tensorDiff p G (ordDiff p V) k z) =
        F1 (k + 1) z - (cMap (k + 1)) (tensorRightAug p G V (k + 1) z)) :
    False := by
  cases a with
  | zero => omega
  | succ m' =>
    cases b with
    | zero => omega
    | succ q' =>
      obtain ⟨S, hzG_diff⟩ := hzG_cyc
      exact homological_contradiction m' q' K FixedSet η hη Θ hΘ_inv hΘ_closed
        u v uBar vSing hu hv hu_degen hΘ_fix zG S hzG_diff hzG_ne cFix hcFix_in
        (hcFix_diff (Nat.succ_pos q')) f hf_fixed hf_diff hf_small hf_in hf_ne
        F1 H hH_eq hH0 hHs cMap Khom hK_eq hK0 hKs

/-! ### 4. Main Theorem 1.7: `diffComplex_has_tverberg_face` -/

/-- Theorem 1.7 (Blagojevic-Blagojevic): for `2 <= k + s` and every shift tuple `h`, the
    translated difference complex `L_h` contains a Tverberg face for `P`. -/
theorem diffComplex_has_tverberg_face
    (d r k p α s : ℕ) [Fact p.Prime]
    (hd : 1 ≤ d) (hr : 3 ≤ r) (hα : 1 ≤ α) (hk : 1 ≤ k)
    (hr_eq : r = k * p ^ α + s) (hks : 2 ≤ k + s)
    (P : Fin ((r - 1) * (d + 1) + 1) → Fin d → ℝ)
    (h : MatchIdx ((r - 1) * (d + 1) + 1) → ElemAb p α) :
    HasTverbergDiffFace (d := d) (r := r) (k := k) (p := p) (α := α) (s := s) P h := by
  by_contra hno
  let n : ℕ := (r - 1) * (d + 1) + 1
  let Lh := diffComplex (n := n) (p := p) (α := α) (k := k) (s := s) (stdGenSet p α) h
  have hn : 1 ≤ n := by omega
  -- Dimension arithmetic: `m + q + 1 = (r - 1) * (d + 1) < n`:
  have hpa_gt : 1 < p ^ α := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  have hm_pos : 0 < movingDim p α k d := by
    unfold movingDim
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.succ_pos d)
  have hq_pos : 0 < fixedDim k s d - 1 := by
    unfold fixedDim
    have h1 : 1 ≤ k + s - 1 := by omega
    have h2 : 2 ≤ d + 1 := by omega
    have h3 : 2 ≤ (k + s - 1) * (d + 1) := by nlinarith
    omega
  have hdim_sum : movingDim p α k d + (fixedDim k s d - 1) + 1 = (r - 1) * (d + 1) := by
    unfold movingDim fixedDim
    have hsub1 : k * (p ^ α - 1) + (k + s - 1) = r - 1 := by
      have hmul : k * (p ^ α - 1) + k = k * p ^ α := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have hmul2 : k * (p ^ α - 1) * (d + 1) + (k + s - 1) * (d + 1) = (r - 1) * (d + 1) := by
      rw [← Nat.add_mul, hsub1]
    have hfd_pos : 1 ≤ (k + s - 1) * (d + 1) := by
      have : 1 ≤ k + s - 1 := by omega
      nlinarith
    omega
  let M : ℕ := movingDim p α k d + (fixedDim k s d - 1)
  have hM_lt : M + 1 < n := by omega
  -- Positive norm lower bound `delta > 0` and uniform upper bound `MA > 0`:
  obtain ⟨δ, hδ, hnorm_ge⟩ := exists_sarkaria_pos_lower_bound hk P h hno
  let MA : ℝ := 1 + ∑ v : JoinVertex n p α k s, ‖sarkariaMap hk P v‖
  have hMA_pos : 0 < MA := by
    have hnn : 0 ≤ ∑ v : JoinVertex n p α k s, ‖sarkariaMap hk P v‖ :=
      Finset.sum_nonneg fun v _ => norm_nonneg _
    linarith
  have hMA_bd : ∀ v : JoinVertex n p α k s, ‖sarkariaMap hk P v‖ ≤ MA := fun v => by
    have hle : ‖sarkariaMap hk P v‖ ≤ ∑ u : JoinVertex n p α k s, ‖sarkariaMap hk P u‖ :=
      Finset.single_le_sum (fun u _ => norm_nonneg _) (Finset.mem_univ v)
    linarith
  have hndL : ∀ (m : ℕ) (t : OrdTuple (JoinVertex n p α k s) m), OrdTupleIn Lh t →
      ∀ w : StdSimplex m, (∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)) ≠ 0 :=
    fun m t ht w => norm_ne_zero_iff.mp (by linarith [hnorm_ge m t ht w])
  -- Fetch `Theta`, `zG`, and fine grid cycle `cFix`:
  obtain ⟨η, Θ, hη, hΘ_inv, hΘ_closed, hΘ_fix⟩ :=
    exists_theta_cocycle (p := p) (s := s) (d := d) hα hk hks
  obtain ⟨zG, hzG_cyc, hzG_ne⟩ := exists_euler_cycle (p := p) (α := α) (k := k) (d := d) hα hk
  let ε : ℝ := min (η / 8) (δ / (2 * MA))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨V_fix, _, _, K_fix, emb, cFix, hemb_fix, hK_dist, hcFix_in, hcFix_diff, hcFix_ne⟩ :=
    exists_fixed_sphere_cycle (p := p) (α := α) (k := k) (s := s) (d := d) hks ε hε
  have hK_dist_quarter : ∀ F, K_fix.IsFace F → ∀ u ∈ F, ∀ v ∈ F, dist (emb u) (emb v) < 1 / 4 :=
    fun F hF u hu v hv => (hK_dist F hF u hu v hv).trans_le (min_le_right _ _)
  have hK_dist_one : ∀ F, K_fix.IsFace F → ∀ u ∈ F, ∀ v ∈ F, dist (emb u) (emb v) < 1 :=
    fun F hF u hu v hv => (hK_dist_quarter F hF u hu v hv).trans (by norm_num)
  have hK_dist_cap : ∀ F, K_fix.IsFace F → ∀ u ∈ F, ∀ v ∈ F, dist (emb u) (emb v) ≤ δ / (2 * MA) :=
    fun F hF u hu v hv =>
      ((hK_dist F hF u hu v hv).trans_le (min_le_left _ _)).le.trans (min_le_right _ _)
  have hK_dist_eta : ∀ F, K_fix.IsFace F → ∀ u ∈ F, ∀ v ∈ F, dist (emb u) (emb v) < η / 8 :=
    fun F hF u hu v hv =>
      (hK_dist F hF u hu v hv).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  -- Step A: equivariant acyclic-carrier map `Psi : E_*(G) tensor C_*(K_fix) -> C_*(Lh)`:
  let C : Finset V_fix → SimpComplex (JoinVertex n p α k s) := gboxCarrier hk P h emb
  obtain ⟨Ψ, hΨ_eq, hΨ_in, hΨ_aug, hΨ_diff⟩ :=
    exists_equiv_acyclic_carrier_map (p := p) (G := ElemAb p α) K_fix C M
      (fun h12 => gboxCarrier_mono hk P h emb h12)
      (fun F hF => by
        dsimp only [C]
        rw [gboxCarrier_eq_gboxUnion hk P h emb hemb_fix F (K_fix.nonempty_of_isFace hF)]
        exact diffComplex_box_invariant (stdGenSet p α) h _)
      (fun F hF => by
        dsimp only [C]
        rw [gboxCarrier_eq_gboxUnion hk P h emb hemb_fix F (K_fix.nonempty_of_isFace hF)]
        exact diffComplex_box_hasVertex hn (stdGenSet p α) h _)
      (fun F hF i hi => by
        dsimp only [C]
        rw [gboxCarrier_eq_gboxUnion hk P h emb hemb_fix F (K_fix.nonempty_of_isFace hF)]
        exact diffComplex_box_acyclic hα hk hn h _ i (by omega))
  have hΨ_in_Lh : ∀ m ≤ M, ∀ b : TensorBasis (ElemAb p α) (OrdTuple V_fix) m,
      OrdTupleIn K_fix b.2.2 → OrdChainIn Lh (Ψ m (Finsupp.single b 1)) := by
    intro m hm b hb t ht
    exact (hΨ_in m hm b hb t ht).1
  -- Define `F1 = sarkariaChainMap o Psi` and `F2 = leftAugMap (fixedAffChainMap emb)`:
  let F1 : ∀ m, TensorChain p (ElemAb p α) (OrdTuple V_fix) m →ₗ[ZMod p]
      SingChain p (TargetSphere p α k s d) m :=
    fun m => (sarkariaChainMap hk hks P m).comp (Ψ m)
  let F2 : ∀ m, TensorChain p (ElemAb p α) (OrdTuple V_fix) m →ₗ[ZMod p]
      SingChain p (TargetSphere p α k s d) m :=
    leftAugMap (G := ElemAb p α) (fixedAffChainMap emb)
  let D : Finset V_fix → Set (TargetSphere p α k s d) := capCarrier emb
  have hF1_eq : ∀ m g, (F1 m).comp (tensorActionLeft p (ElemAb p α) m g) =
      (singAction p m g).comp (F1 m) := by
    intro m g
    dsimp only [F1]
    rw [LinearMap.comp_assoc, hΨ_eq m g, ← LinearMap.comp_assoc,
      sarkariaChainMap_equiv hk hks P m g, LinearMap.comp_assoc]
  have hF1_in : ∀ m ≤ M, ∀ b : TensorBasis (ElemAb p α) (OrdTuple V_fix) m,
      OrdTupleIn K_fix b.2.2 → SingChainIn (D (tupleVerts b.2.2)) (F1 m (Finsupp.single b 1)) := by
    intro m hm b hb s hs
    simp only [F1, LinearMap.comp_apply, sarkariaChainMap, Finsupp.lmapDomain_apply] at hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    have htC : OrdTupleIn (C (tupleVerts b.2.2)) t := hΨ_in m hm b hb t ht
    exact sarkariaRealize_in_capCarrier hk hks P h emb hδ hMA_pos hMA_bd (tupleVerts b.2.2)
      (K_fix.nonempty_of_isFace hb) (hK_dist_cap _ hb) t htC (hnorm_ge m t htC.1)
  have hF2_in : ∀ m ≤ M, ∀ b : TensorBasis (ElemAb p α) (OrdTuple V_fix) m,
      OrdTupleIn K_fix b.2.2 → SingChainIn (D (tupleVerts b.2.2)) (F2 m (Finsupp.single b 1)) := by
    intro m _ b hb
    rcases b with ⟨⟨a, ha⟩, ⟨t, s⟩⟩
    cases a with
    | zero =>
      have hsingle : (Finsupp.single ⟨⟨0, ha⟩, (t, s)⟩ (1 : ZMod p) :
          TensorChain p (ElemAb p α) (OrdTuple V_fix) m) =
          tensorSingleAt p (ElemAb p α) (zero_add m) t s := by simp [tensorSingleAt]
      rw [hsingle]
      simp only [F2, leftAugMap_tensorSingleAt_zero, fixedAffChainMap, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      exact singChainIn_single (sphereAffRealize_in_capCarrier emb s fun i j =>
        hK_dist_quarter _ hb _ ((@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨i, Finset.mem_univ i, rfl⟩)
          _ ((@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨j, Finset.mem_univ j, rfl⟩)) 1
    | succ a1 =>
      have hsingle : (Finsupp.single ⟨⟨a1 + 1, ha⟩, (t, s)⟩ (1 : ZMod p) :
          TensorChain p (ElemAb p α) (OrdTuple V_fix) m) =
          tensorSingleAt p (ElemAb p α) (by omega : (a1 + 1) + (m - (a1 + 1)) = m) t s := by
        simp [tensorSingleAt]
      rw [hsingle]
      simp [F2, leftAugMap_tensorSingleAt_succ, SingChainIn]
  have hF1_diff : ∀ m, m + 1 ≤ M → ∀ z : TensorChain p (ElemAb p α) (OrdTuple V_fix) (m + 1),
      TensorOrdIn K_fix z →
      singDiff p (TargetSphere p α k s d) m (F1 (m + 1) z) =
        F1 m (tensorDiff p (ElemAb p α) (ordDiff p V_fix) m z) := by
    intro m hm z hz
    have hPsi_in_z : OrdChainIn Lh (Ψ (m + 1) z) := by
      rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
      refine ordChainIn_sum z.support _ fun b hb => ?_
      rw [← mul_one (z b), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
      exact ordChainIn_smul _ (hΨ_in_Lh (m + 1) hm b (hz b hb))
    simp only [F1, LinearMap.comp_apply]
    rw [sarkariaChainMap_diff hk hks P Lh hndL m _ hPsi_in_z, hΨ_diff m hm z hz]
  -- Step B: spherical-cap homotopy `H : F1 ~_G F2`:
  obtain ⟨H, hH_eq, _, hH0, hHs⟩ :=
    exists_equiv_cap_homotopy_sing (p := p) (G := ElemAb p α) K_fix D M
      (fun h12 => capCarrier_mono emb h12)
      (fun F _ g x hx => capCarrier_inv emb hemb_fix F g x hx)
      (fun F hF => capCarrier_contractible emb F (K_fix.nonempty_of_isFace hF)
        fun u hu v hv => (hK_dist_quarter F hF u hu v hv).le)
      F1 F2 hF1_eq
      (fun m g => leftAugMap_equiv (fixedAffChainMap emb)
        (fixedAffChainMap_fixed emb hemb_fix) m g)
      hF1_in hF2_in
      (fun z hz => by
        simp only [F1, F2, LinearMap.comp_apply]
        have h1 := congrFun (congrArg DFunLike.coe (sarkariaChainMap_aug hk hks P)) (Ψ 0 z)
        simp only [LinearMap.comp_apply] at h1
        rw [h1, hΨ_aug z hz, leftAugMap_aug (fixedAffChainMap emb) (fixedAffChainMap_aug emb) z])
      hF1_diff
      (fun m _ z hz => leftAugMap_diff K_fix (fixedAffChainMap emb)
        (fixedAffChainMap_diff K_fix emb hK_dist_one) m z hz)
  -- Step C: global `(N - 1)`-acyclicity of `Lh` yields `c` and `K : Psi ~_G c o tensorRightAug`:
  have hLh_eq_full : Lh = Lh.induced (GBox.full n p α k s hk).toSet := by
    have hface : Lh.IsFace = (Lh.induced (GBox.full n p α k s hk).toSet).IsFace := by
      funext F
      exact propext ⟨fun h => ⟨h, fun _ _ => trivial⟩, fun h => h.1⟩
    cases hL : Lh
    rw [hL] at hface
    simp only [SimpComplex.induced] at hface ⊢
    congr
  obtain ⟨cOrd, Kord, _, _, _, _, hKord_eq, hKord_in, hKord0, hKords⟩ :=
    exists_equiv_null_homotopy_ord (p := p) (G := ElemAb p α) K_fix Lh M
      (diffComplex_invariant (stdGenSet p α) h)
      (by
        obtain ⟨v0, hv0⟩ := diffComplex_box_hasVertex hn (stdGenSet p α) h (GBox.full n p α k s hk)
        exact ⟨v0, hv0.1⟩)
      (fun i hi => by
        rw [hLh_eq_full]
        exact diffComplex_box_acyclic hα hk hn h (GBox.full n p α k s hk) i (by omega))
      Ψ hΨ_eq hΨ_in_Lh hΨ_aug hΨ_diff
  let cSing : ∀ m, BarChain p (ElemAb p α) m →ₗ[ZMod p] SingChain p (TargetSphere p α k s d) m :=
    fun m => (sarkariaChainMap hk hks P m).comp (cOrd m)
  let Ksing : ∀ m, TensorChain p (ElemAb p α) (OrdTuple V_fix) m →ₗ[ZMod p]
      SingChain p (TargetSphere p α k s d) (m + 1) :=
    fun m => (sarkariaChainMap hk hks P (m + 1)).comp (Kord m)
  have hKsing_eq : ∀ m g, (Ksing m).comp (tensorActionLeft p (ElemAb p α) m g) =
      (singAction p (m + 1) g).comp (Ksing m) := by
    intro m g
    dsimp only [Ksing]
    rw [LinearMap.comp_assoc, hKord_eq m g, ← LinearMap.comp_assoc,
      sarkariaChainMap_equiv hk hks P (m + 1) g, LinearMap.comp_assoc]
  have hKord_in_z : ∀ m ≤ M, ∀ z : TensorChain p (ElemAb p α) (OrdTuple V_fix) m,
      TensorOrdIn K_fix z → OrdChainIn Lh (Kord m z) := by
    intro m hm z hz
    rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
    refine ordChainIn_sum z.support _ fun b hb => ?_
    rw [← mul_one (z b), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
    exact ordChainIn_smul _ (hKord_in m hm b (hz b hb))
  -- Verify `fixedAffChainMap emb` properties on `cFix`:
  let FixedSet : Set (TargetSphere p α k s d) :=
    { y | y.val ∈ FixedSubspace p α k s d }
  have hf_small : SingChainSmall η (fixedAffChainMap emb (fixedDim k s d - 1) cFix) := by
    intro s hs
    simp only [fixedAffChainMap, Finsupp.lmapDomain_apply] at hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    have hsm := sphereAffRealize_small emb t (δ := min (η / 8) 1) (lt_min (by positivity) zero_lt_one)
      (min_le_right _ _) fun i j =>
        lt_min (hK_dist_eta _ (hcFix_in t ht) _ ((@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨i, Finset.mem_univ i, rfl⟩)
          _ ((@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨j, Finset.mem_univ j, rfl⟩))
          (hK_dist_one _ (hcFix_in t ht) _ ((@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨i, Finset.mem_univ i, rfl⟩)
            _ ((@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨j, Finset.mem_univ j, rfl⟩))
    intro w1 w2
    have h4 : 4 * min (η / 8) 1 ≤ η := by
      have := min_le_left (η / 8) 1
      linarith
    exact (hsm w1 w2).trans_le h4
  have hf_in : SingChainIn FixedSet (fixedAffChainMap emb (fixedDim k s d - 1) cFix) := by
    intro s hs
    simp only [fixedAffChainMap, Finsupp.lmapDomain_apply] at hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    exact sphereAffRealize_mem_fixed emb t (fun i j =>
      hK_dist_one _ (hcFix_in t ht) _ ((@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨i, Finset.mem_univ i, rfl⟩)
        _ ((@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨j, Finset.mem_univ j, rfl⟩)) (fun i => hemb_fix (t i))
  have hf_ne : Finsupp.linearCombination (ZMod p)
      (fun s' => fixedDCochain (p := p) (α := α) (k := k) (s := s) (d := d) hks (fun _ => 0, s'))
      (fixedAffChainMap emb (fixedDim k s d - 1) cFix) ≠ 0 := by
    have hpull : ∀ c : OrdChain p V_fix (fixedDim k s d - 1),
        Finsupp.linearCombination (ZMod p)
          (fun s' => fixedDCochain (p := p) (α := α) (k := k) (s := s) (d := d) hks (fun _ => 0, s'))
          (fixedAffChainMap emb (fixedDim k s d - 1) c) =
        Finsupp.linearCombination (ZMod p)
          (fun t => fixedDCochain (p := p) (α := α) (k := k) (s := s) (d := d) hks
            (fun _ => 0, sphereAffRealize emb t)) c := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add x y ihx ihy => simp [ihx, ihy]
      | single t a => simp [fixedAffChainMap]
    rw [hpull cFix]
    exact hcFix_ne
  -- Step D: invoke cast-free `homological_contradiction_pos`!
  exact homological_contradiction_pos hm_pos hq_pos K_fix FixedSet η hη Θ hΘ_inv hΘ_closed
    (eulerDCochain (p := p) (α := α) (k := k) (d := d))
    (fixedDCochain (p := p) (α := α) (k := k) (s := s) (d := d) hks)
    (eulerBarEval (p := p) (α := α) (k := k) (d := d))
    (fun s' => fixedDCochain (p := p) (α := α) (k := k) (s := s) (d := d) hks (fun _ => 0, s'))
    (fun t σ => eulerDCochain_eq_barEval t σ)
    (fun t σ => fixedDCochain_depends_only_on_sing hks t (fun _ => 0) σ)
    (fun t hdeg => eulerDCochain_degen
      (t, ContinuousMap.const _ (fixedFallbackSphere (p := p) (α := α) (k := k) (s := s) (d := d) hks))
      hdeg)
    (fun σ hσ => hΘ_fix σ fun w => hσ ⟨w, rfl⟩)
    zG hzG_cyc hzG_ne cFix hcFix_in hcFix_diff
    (fixedAffChainMap emb)
    (fixedAffChainMap_fixed emb hemb_fix)
    (fixedAffChainMap_diff K_fix emb hK_dist_one)
    hf_small hf_in hf_ne
    F1 H hH_eq hH0 hHs
    cSing Ksing hKsing_eq
    (fun z hz => by
      simp only [Ksing, F1, cSing, LinearMap.comp_apply]
      rw [sarkariaChainMap_diff hk hks P Lh hndL 0 _ (hKord_in_z 0 (Nat.zero_le M) z hz),
        hKord0 z hz, map_sub])
    (fun m hm z hz => by
      simp only [Ksing, F1, cSing, LinearMap.comp_apply]
      rw [sarkariaChainMap_diff hk hks P Lh hndL (m + 1) _ (hKord_in_z (m + 1) hm z hz),
        ← map_add, hKords m hm z hz, map_sub])

end BlagojevicTverberg
end
