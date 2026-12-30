import Conjectures.Liuxiv.LGroupHomomorphism
import Conjectures.Liuxiv.FrobeniusCosetSemisimplicity
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Regular matrix coefficients and Jordan transport

Liu 2612.0205v2, Set-up 2.1(5), pp. 8–9 and Proposition 2.5, Step 3, p. 16.
Restrict functions to the powers of a single group element. Regularity
preserves both finite sums of geometric sequences and sequences killed by
an iterated difference. A common annihilator for the target coefficients
can then be evaluated at the target operator itself.
-/

open Liuxiv.LGroupHomomorphism SemidirectProduct

namespace Liuxiv.RegularRepresentationJordan

variable {K G V U : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

/-- Include inverse coefficients to allow regular functions on GL. -/
def coefficientAlgebra (R : G →* Module.End K V) : Subalgebra K (G → K) :=
  Algebra.adjoin K {a | ∃ (v : V) (l : Module.Dual K V),
    a = (fun g => l (R g v)) ∨ a = (fun g => l (R (g⁻¹) v))}

def RegularOver (R : G →* Module.End K V) (S : G →* Module.End K U) : Prop :=
  ∀ (u : U) (l : Module.Dual K U), (fun g => l (S g u)) ∈ coefficientAlgebra R

noncomputable def matrixVariable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (R : G →* Module.End K V)
    (g : G) (x : Bool × ι × ι) : K :=
  LinearMap.toMatrix b b (R (if x.1 then g else g⁻¹)) x.2.1 x.2.2

omit [Group G] in
private theorem from_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (T : G → Module.End K V) (B : Subalgebra K (G → K))
    (h : ∀ i j, (fun g => LinearMap.toMatrix b b (T g) i j) ∈ B)
    (v : V) (l : Module.Dual K V) : (fun g => l (T g v)) ∈ B := by
  have he (j : ι) : (fun g => l (T g (b j))) ∈ B := by
    have hs := B.sum_mem (t := Finset.univ) (fun i _ => B.smul_mem (h i j) (l (b i)))
    convert hs using 1
    funext g
    simpa only [Finset.sum_apply, LinearMap.toMatrix_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul, mul_comm] using
      (congrArg l (b.sum_repr (T g (b j)))).symm
  have hs := B.sum_mem (t := Finset.univ) (fun j _ => B.smul_mem (he j) (b.repr v j))
  convert hs using 1
  funext g
  simpa only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul] using (congrArg (fun x => l (T g x)) (b.sum_repr v)).symm

omit [Group G] in
private theorem eval_point {ι : Type*} (x : G → ι → K) (Q : MvPolynomial ι K) (g : G) :
    MvPolynomial.aeval (fun i g => x g i) Q g = MvPolynomial.eval (x g) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem matrix_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (R : G →* Module.End K V) :
    coefficientAlgebra R =
      (MvPolynomial.aeval (R := K) (fun i g => matrixVariable b R g i)).range := by
  let A := MvPolynomial.aeval (R := K) (fun i g => matrixVariable b R g i)
  have hx (i) : (fun g => matrixVariable b R g i) ∈ A.range :=
    ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨v, l, rfl | rfl⟩
    · exact from_entries b R A.range (fun i j => hx (true, i, j)) v l
    · exact from_entries b (fun g => R g⁻¹) A.range (fun i j => hx (false, i, j)) v l
  · rintro _ ⟨Q, rfl⟩
    change A Q ∈ coefficientAlgebra R
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [show A (MvPolynomial.C c) = algebraMap K (G → K) c from A.commutes c]
      exact (coefficientAlgebra R).algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul]
      apply Subalgebra.mul_mem _ hp
      rw [show A (MvPolynomial.X i) = _ from MvPolynomial.aeval_X _ i]
      apply Algebra.subset_adjoin
      refine ⟨b i.2.2, b.coord i.2.1, ?_⟩
      rcases i with ⟨_ | _, i, j⟩ <;> simp [matrixVariable, LinearMap.toMatrix_apply]

theorem regularOver_iff_matrix
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Module.Basis ι K V) (e : Module.Basis κ K U)
    (R : G →* Module.End K V) (S : G →* Module.End K U) :
    RegularOver R S ↔
      ∀ i j : κ, ∃ Q : MvPolynomial (Bool × ι × ι) K,
        ∀ g : G, LinearMap.toMatrix e e (S g) i j =
          MvPolynomial.eval (matrixVariable b R g) Q := by
  constructor
  · intro h i j
    have hc := h (e j) (e.coord i)
    rw [matrix_range b] at hc
    obtain ⟨Q, he⟩ := hc
    refine ⟨Q, fun g => ?_⟩
    rw [← eval_point, LinearMap.toMatrix_apply]
    exact (congrFun he g).symm
  · intro h u l
    apply from_entries e S _ _ u l
    intro i j
    obtain ⟨Q, he⟩ := h i j
    rw [matrix_range b]
    exact ⟨Q, funext fun g => (eval_point (matrixVariable b R) Q g).trans (he g).symm⟩

open Polynomial

private def shift : Module.End K (ℕ → K) where
  toFun a n := a (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite sums of shift eigenvectors. -/
private inductive ExpSeq : (ℕ → K) → Prop
  | eigen (a : ℕ → K) (c : K) (h : ∀ n, a (n+1) = c * a n) : ExpSeq a
  | add {a b} (ha : ExpSeq a) (hb : ExpSeq b) : ExpSeq (a + b)

private theorem exp_mul {a b : ℕ → K} (ha : ExpSeq a) (hb : ExpSeq b) : ExpSeq (a * b) := by
  induction ha with
  | add _ _ ia ib => rw [add_mul]; exact ia.add ib
  | eigen a c h =>
    induction hb with
    | add _ _ ia ib => rw [mul_add]; exact ia.add ib
    | eigen b d h' =>
      apply ExpSeq.eigen _ (c * d)
      intro n
      simp only [Pi.mul_apply, h, h']
      exact mul_mul_mul_comm _ _ _ _

/-- Sequences whose repeated forward differences eventually vanish. -/
private inductive DiffSeq : (ℕ → K) → Prop
  | zero : DiffSeq 0
  | step (a : ℕ → K) (h : DiffSeq (shift a - a)) : DiffSeq a

private theorem diff_add {a b : ℕ → K} (ha : DiffSeq a) (hb : DiffSeq b) : DiffSeq (a+b) := by
  induction ha generalizing b with
  | zero => rwa [zero_add]
  | step a h ih =>
    cases hb with
    | zero => rw [add_zero]; exact .step a h
    | step b h' =>
      apply DiffSeq.step
      rw [map_add, add_sub_add_comm]
      exact ih h'

private theorem diff_mul {a b : ℕ → K} (ha : DiffSeq a) (hb : DiffSeq b) : DiffSeq (a*b) := by
  induction ha generalizing b with
  | zero => rw [zero_mul]; exact .zero
  | step a _ ih =>
    induction hb with
    | zero => rw [mul_zero]; exact .zero
    | step b h ih' =>
      have he : shift (a*b) - a*b =
          (shift a - a) * (shift b - b) + ((shift a - a) * b + a * (shift b - b)) := by
        rw [show shift (a*b) = shift a * shift b from rfl]
        ring
      exact .step _ (he.symm ▸ diff_add (ih h) (diff_add (ih (.step b h)) ih'))

private def seqMap (R : G →* Module.End K V) (g : G) (l : Module.Dual K V) :
    V →ₗ[K] (ℕ → K) where
  toFun v n := l (R (g ^ n) v)
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp

private theorem seq_step (R : G →* Module.End K V) (g : G) (l : Module.Dual K V) (v : V) :
    shift (seqMap R g l v) = seqMap R g l (R g v) := by
  funext n
  change l (R (g ^ (n+1)) v) = _
  rw [pow_succ, map_mul]
  rfl

private theorem exp_coeff [IsAlgClosed K] [FiniteDimensional K V]
    (R : G →* Module.End K V) (g : G) (h : (R g).IsSemisimple)
    (v : V) (l : Module.Dual K V) :
    ExpSeq (seqMap R g l v) ∧ ExpSeq (seqMap R g⁻¹ l v) := by
  have hv : v ∈ ⨆ c, (R g).eigenspace c := by rw [h.iSup_eigenspace_eq_top]; trivial
  refine Submodule.iSup_induction _ (motive := fun x =>
    ExpSeq (seqMap R g l x) ∧ ExpSeq (seqMap R g⁻¹ l x)) hv ?_ ?_ ?_
  case refine_2 =>
    rw [map_zero, map_zero]
    exact ⟨.eigen _ 0 (by simp), .eigen _ 0 (by simp)⟩
  case refine_3 =>
    intro _ _ ia ib
    rw [map_add, map_add]
    exact ⟨ia.1.add ib.1, ia.2.add ib.2⟩
  case refine_1 =>
    intro c v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    have he : v = c • (R g⁻¹ v) := by
      rw [← map_smul, ← hv, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
      rfl
    have hi : R g⁻¹ v = c⁻¹ • v := by
      by_cases hc : c = 0
      · simp [hc] at he
        simp [he]
      · exact (inv_smul_eq_iff₀ hc).mpr he |>.symm
    constructor
    · apply ExpSeq.eigen _ c
      intro n
      exact congrFun ((seq_step R g l v).trans (by rw [hv, map_smul])) n
    · apply ExpSeq.eigen _ c⁻¹
      intro n
      exact congrFun ((seq_step R g⁻¹ l v).trans (by rw [hi, map_smul])) n

private theorem diff_coeff (R : G →* Module.End K V) (g : G) (h : IsNilpotent (R g - 1))
    (v : V) (l : Module.Dual K V) : DiffSeq (seqMap R g l v) := by
  obtain ⟨n, hn⟩ := h
  have hv : ((R g - 1)^n) v = 0 := by rw [hn]; rfl
  clear hn
  induction n generalizing v with
  | zero =>
    rw [pow_zero] at hv
    change v = 0 at hv
    rw [hv, map_zero]
    exact .zero
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp] at hv
    apply DiffSeq.step
    rw [seq_step, ← map_sub]
    exact ih _ hv

private theorem inv_unipotent (R : G →* Module.End K V) (g : G)
    (h : IsNilpotent (R g - 1)) : IsNilpotent (R g⁻¹ - 1) := by
  have hc : Commute (R g⁻¹) (R g) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, inv_mul_cancel, mul_inv_cancel]
  simpa [mul_sub, ← map_mul] using
    ((hc.sub_right (Commute.one_right _)).isNilpotent_mul_left h).neg

private theorem pass_coeff (R : G →* Module.End K V) (S : G →* Module.End K U)
    (h : RegularOver R S) (g : G) (P : (ℕ → K) → Prop)
    (hc : ∀ c : K, P (fun _ => c))
    (ha : ∀ {a b}, P a → P b → P (a + b))
    (hm : ∀ {a b}, P a → P b → P (a * b))
    (hs : ∀ v l, P (seqMap R g l v) ∧ P (seqMap R g⁻¹ l v))
    (u : U) (l : Module.Dual K U) : P (seqMap S g l u) := by
  refine Algebra.adjoin_induction (p := fun a _ => P (fun n => a (g ^ n))) ?_
    hc (fun _ _ _ _ => ha) (fun _ _ _ _ => hm) (h u l)
  rintro _ ⟨v, L, rfl | rfl⟩
  · exact (hs v L).1
  · simp only [← inv_pow]
    exact (hs v L).2

/-- Translation by one intertwines the action of g with the shift. -/
private theorem seq_poly (R : G →* Module.End K V) (g : G)
    (l : Module.Dual K V) (p : K[X]) (v : V) :
    aeval shift p (seqMap R g l v) = seqMap R g l (aeval (R g) p v) := by
  induction p using Polynomial.induction_on generalizing v with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp, seq_step, ih,
      map_mul _ _ X, aeval_X, mul_apply_eq_comp]

private theorem ann_dvd {p q : K[X]} {a : ℕ → K}
    (hp : aeval shift p a = 0) (hd : p ∣ q) : aeval shift q a = 0 := by
  obtain ⟨r, rfl⟩ := hd
  rw [mul_comm, map_mul, mul_apply_eq_comp, hp, map_zero]

private noncomputable def specPoly (s : Finset K) : K[X] := ∏ c ∈ s, (X - C c)

private theorem specMono {s t : Finset K} (h : s ⊆ t) : specPoly s ∣ specPoly t :=
  Finset.prod_dvd_prod_of_subset _ _ _ h

private theorem exp_ann {a : ℕ → K} (ha : ExpSeq a) :
    ∃ s : Finset K, aeval shift (specPoly s) a = 0 := by
  classical
  induction ha with
  | eigen a c h =>
    refine ⟨{c}, ?_⟩
    simp only [specPoly, Finset.prod_singleton, map_sub, aeval_X, aeval_C,
      LinearMap.sub_apply, sub_eq_zero]
    exact funext h
  | add _ _ ih ik =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ik
    refine ⟨s ∪ t, ?_⟩
    rw [map_add, ann_dvd hs (specMono Finset.subset_union_left),
      ann_dvd ht (specMono Finset.subset_union_right), add_zero]

private theorem diff_ann {a : ℕ → K} (ha : DiffSeq a) :
    ∃ n : ℕ, aeval shift ((X - 1 : K[X]) ^ n) a = 0 := by
  induction ha with
  | zero => exact ⟨0, map_zero _⟩
  | step a _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n+1, ?_⟩
    rw [pow_succ, map_mul, mul_apply_eq_comp, map_sub, aeval_X, map_one]
    exact hn

/-- A common annihilator for finitely many coefficients, even for a zero
dimensional target. The indexing family is directed by divisibility. -/
private theorem uniform_poly [FiniteDimensional K U] {I : Type*} [SemilatticeSup I]
    [Nonempty I] (p : I → K[X]) (hp : ∀ {i j}, i ≤ j → p i ∣ p j)
    (S : G →* Module.End K U) (g : G)
    (h : ∀ u l, ∃ i, aeval shift (p i) (seqMap S g l u) = 0) :
    ∃ i, aeval (S g) (p i) = 0 := by
  classical
  let b := Module.finBasis K U
  let J := Fin (Module.finrank K U)
  let f := fun x : J × J => seqMap S g (b.coord x.1) (b x.2)
  have hfin (s : Finset (J × J)) : ∃ i, ∀ x ∈ s, aeval shift (p i) (f x) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary I, by simp⟩
    | @insert x s _ ih =>
      obtain ⟨i, hi⟩ := h (b x.2) (b.coord x.1)
      obtain ⟨j, hj⟩ := ih
      refine ⟨i ⊔ j, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ann_dvd hi (hp le_sup_left)
      · exact ann_dvd (hj y hy) (hp le_sup_right)
  obtain ⟨i, hi⟩ := hfin Finset.univ
  refine ⟨i, b.ext fun j => b.ext_elem fun k => ?_⟩
  have he := hi (k,j) (Finset.mem_univ _)
  unfold f at he
  rw [seq_poly] at he
  simpa [seqMap] using congrFun he 0

theorem jordan_transport [CharZero K] [IsAlgClosed K]
    [FiniteDimensional K V] [FiniteDimensional K U]
    (R : G →* Module.End K V) (S : G →* Module.End K U)
    (h : RegularOver R S) (g : G) :
    ((R g).IsSemisimple → (S g).IsSemisimple) ∧
    (IsNilpotent (R g - 1) → IsNilpotent (S g - 1)) := by
  classical
  constructor
  · intro hr
    have hm := pass_coeff R S h g ExpSeq (fun c => .eigen _ 1 (by simp))
      (fun a b => a.add b) exp_mul (exp_coeff R g hr)
    obtain ⟨s, hs⟩ := uniform_poly specPoly (fun hst => specMono hst) S g
      (fun u l => exp_ann (hm u l))
    have hsep : (specPoly s).Separable :=
      (separable_prod_X_sub_C_iff' (f := id)).mpr (fun _ _ _ _ hxy => hxy)
    exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree hs
  · intro hr
    have hc (c : K) : DiffSeq (fun _ => c) := by
      apply DiffSeq.step
      rw [show shift (fun _ => c) = fun _ => c from rfl, sub_self]
      exact .zero
    have hm := pass_coeff R S h g DiffSeq hc diff_add diff_mul
      (fun v l => ⟨diff_coeff R g hr v l, diff_coeff R g⁻¹ (inv_unipotent R g hr) v l⟩)
    obtain ⟨n, hn⟩ := uniform_poly (fun n : ℕ => (X - 1 : K[X]) ^ n)
      (fun hmn => pow_dvd_pow _ hmn) S g (fun u l => diff_ann (hm u l))
    exact ⟨n, by simpa only [map_pow, map_sub, aeval_X, map_one] using hn⟩

theorem frobenius_transport [CharZero K] [IsAlgClosed K]
    [FiniteDimensional K V] [FiniteDimensional K U]
    {W Δ H : Type*} [Group W] [Group Δ] [Finite Δ] [Group H]
    (p : W →* Δ) (σ : Δ →* MulAut G) (τ : Δ →* MulAut H)
    (d : WeilCocycleData (σ.comp p) (τ.comp p))
    (R : (G ⋊[σ] Δ) →* Module.End K V)
    (S : (H ⋊[τ] Δ) →* Module.End K U)
    (h : RegularOver (R.comp (inl : G →* (G ⋊[σ] Δ)))
      (S.comp ((inl : H →* (H ⋊[τ] Δ)).comp d.f)))
    (ha : ∀ w : W, (S ⟨d.a w, p w⟩).IsSemisimple) :
    (∀ (g : G) (w : W), (R ⟨g, p w⟩).IsSemisimple →
      (S ⟨cosetMap d w g, p w⟩).IsSemisimple) ∧
    (∀ g : G, IsNilpotent (R (inl g) - 1) →
      IsNilpotent (S (inl (d.f g)) - 1)) := by
  have ht := jordan_transport _ _ h
  exact ⟨fun g w => fun hg =>
    Liuxiv.FrobeniusCosetSemisimplicity.coset_semisimple p σ τ d R S g w
      (fun x => (ht x).1) hg (ha w), fun g => (ht g).2⟩

end Liuxiv.RegularRepresentationJordan
