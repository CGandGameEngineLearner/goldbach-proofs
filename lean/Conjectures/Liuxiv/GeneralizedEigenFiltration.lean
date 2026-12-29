import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith

/-!
# Difference filtrations of generalized eigenspaces

Liu, *Global Langlands functoriality over function fields*, liuxiv 2612.0205v1, p. 15, §3,
proof of Theorem 3.3, Step 1. For a finite family of operators `T i` and labels `μ i`, the
vectors killed by every product of `j` differences `T i - μ i` form an increasing filtration.
Each layer embeds, through all products of `j` differences, into finitely many copies of the
ordinary `μ`-space. In particular the whole filtration vanishes once the ordinary `μ`-space
does.

All statements are over an arbitrary commutative ring and for arbitrary modules, with finite
index type `[Fintype ι]` preserved explicitly in every frozen public signature. The pairwise
commutativity hypotheses of the paper are retained as named `hcomm` parameters.
-/

namespace Liuxiv.GeneralizedEigenFiltration

section Filtration

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
variable {ι : Type*} [Fintype ι]

/-- The difference operator `T i - μ i`. -/
def diffEnd (T : ι → Module.End k V) (μ : ι → k) (i : ι) : Module.End k V :=
  let _ := ‹Fintype ι›
  T i - μ i • 1

/-- The product of the difference operators along a list of indices. -/
def prodDiff (T : ι → Module.End k V) (μ : ι → k) (s : List ι) : Module.End k V :=
  (s.map (diffEnd T μ)).prod

/-- The vectors killed by every product of `j` differences. -/
def Filtration (T : ι → Module.End k V) (μ : ι → k) (j : ℕ) : Submodule k V :=
  ⨅ s : Fin j → ι, LinearMap.ker (prodDiff T μ (List.ofFn s))

/-- The ordinary `μ`-space, killed by every single difference. -/
def ordinarySpace (T : ι → Module.End k V) (μ : ι → k) : Submodule k V :=
  Filtration T μ 1

/-- The filtration traced on a submodule `W`. -/
def Wf (T : ι → Module.End k V) (μ : ι → k) (W : Submodule k V) (j : ℕ) : Submodule k V :=
  W ⊓ Filtration T μ j

private theorem prodDiff_nil (T : ι → Module.End k V) (μ : ι → k) : prodDiff T μ [] = 1 := by
  simp [prodDiff]

private theorem prodDiff_cons (T : ι → Module.End k V) (μ : ι → k) (i : ι) (s : List ι) :
    prodDiff T μ (i :: s) = diffEnd T μ i * prodDiff T μ s := by
  simp [prodDiff]

private theorem prodDiff_append (T : ι → Module.End k V) (μ : ι → k) (s t : List ι) :
    prodDiff T μ (s ++ t) = prodDiff T μ s * prodDiff T μ t := by
  simp [prodDiff]

private theorem ofFn_cons_eq {ι : Type*} {n : ℕ} (i : ι) (s : Fin n → ι) :
    List.ofFn (Fin.cons (α := fun _ => ι) i s) = i :: List.ofFn s := by
  rw [List.ofFn_succ]
  simp

private theorem ofFn_snoc_eq {ι : Type*} {n : ℕ} (s : Fin n → ι) (i : ι) :
    List.ofFn (Fin.snoc (α := fun _ => ι) s i) = List.ofFn s ++ [i] := by
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]

theorem mem_filtration_iff (T : ι → Module.End k V) (μ : ι → k) (j : ℕ) (v : V) :
    v ∈ Filtration T μ j ↔ ∀ s : Fin j → ι, prodDiff T μ (List.ofFn s) v = 0 := by
  simp [Filtration, Submodule.mem_iInf, LinearMap.mem_ker]

private theorem mem_ordinarySpace_iff (T : ι → Module.End k V) (μ : ι → k) (v : V) :
    v ∈ ordinarySpace T μ ↔ ∀ i, diffEnd T μ i v = 0 := by
  rw [ordinarySpace, mem_filtration_iff]
  constructor
  · intro h i
    simpa [prodDiff, List.ofFn_succ] using h fun _ => i
  · intro h s
    simpa [prodDiff, List.ofFn_succ] using h (s 0)

theorem filtration_zero (T : ι → Module.End k V) (μ : ι → k) : Filtration T μ 0 = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have h := (mem_filtration_iff T μ 0 v).mp hv fun i => i.elim0
  rw [List.ofFn_zero, prodDiff_nil, one_apply_eq_self] at h
  exact (Submodule.mem_bot k).mpr h

/-- The filtration is increasing. -/
theorem filtration_mono (T : ι → Module.End k V) (μ : ι → k)
    (hcomm : ∀ i j : ι, Commute (T i) (T j)) (j : ℕ) :
    Filtration T μ j ≤ Filtration T μ (j + 1) := by
  have _ := hcomm
  intro v hv
  rw [mem_filtration_iff] at hv ⊢
  intro s
  rw [List.ofFn_succ, prodDiff_cons, mul_apply_eq_comp, hv, map_zero]

theorem diffEnd_mem_filtration_prev (T : ι → Module.End k V) (μ : ι → k) (j : ℕ) (i : ι) {v : V}
    (hv : v ∈ Filtration T μ (j + 1)) : diffEnd T μ i v ∈ Filtration T μ j := by
  rw [mem_filtration_iff] at hv ⊢
  intro s
  have h := hv (Fin.snoc (α := fun _ => ι) s i)
  rwa [ofFn_snoc_eq, prodDiff_append, mul_apply_eq_comp, prodDiff_cons, prodDiff_nil,
    mul_one] at h

/-- A product of `j` differences sends the `(j + 1)`-st step into the ordinary `μ`-space. -/
private theorem prodDiff_mem_ordinarySpace (T : ι → Module.End k V) (μ : ι → k) (j : ℕ) {v : V}
    (hv : v ∈ Filtration T μ (j + 1)) (s : Fin j → ι) :
    prodDiff T μ (List.ofFn s) v ∈ ordinarySpace T μ := by
  rw [mem_ordinarySpace_iff]
  intro i
  have h := (mem_filtration_iff T μ (j + 1) v).mp hv (Fin.cons (α := fun _ => ι) i s)
  rwa [ofFn_cons_eq, prodDiff_cons, mul_apply_eq_comp] at h

/-- All products of `j` differences, as a map into copies of the ordinary `μ`-space. -/
noncomputable def layerMap (T : ι → Module.End k V) (μ : ι → k) (j : ℕ) :
    Filtration T μ (j + 1) →ₗ[k] ((Fin j → ι) → ordinarySpace T μ) :=
  LinearMap.pi fun s => LinearMap.codRestrict (ordinarySpace T μ)
    ((prodDiff T μ (List.ofFn s)).comp (Filtration T μ (j + 1)).subtype)
    fun v => prodDiff_mem_ordinarySpace T μ j v.2 s

theorem layerMap_apply (T : ι → Module.End k V) (μ : ι → k) (j : ℕ) (v : Filtration T μ (j + 1))
    (s : Fin j → ι) : ((layerMap T μ j v) s : V) = prodDiff T μ (List.ofFn s) v.1 :=
  rfl

theorem layerMap_eq_zero_iff (T : ι → Module.End k V) (μ : ι → k) (j : ℕ)
    (v : Filtration T μ (j + 1)) : layerMap T μ j v = 0 ↔ v.1 ∈ Filtration T μ j := by
  rw [mem_filtration_iff]
  constructor
  · intro h s
    have h' := congrArg (fun f => ((f s : ordinarySpace T μ) : V)) h
    simpa [layerMap_apply] using h'
  · intro h
    funext s
    apply Subtype.ext
    simpa [layerMap_apply] using h s

/-- The layer `Filtration (j + 1) / Filtration j` embeds into copies of the ordinary space. -/
noncomputable def layerEmbedding (T : ι → Module.End k V) (μ : ι → k) (j : ℕ) :
    (Filtration T μ (j + 1) ⧸ (Filtration T μ j).comap (Filtration T μ (j + 1)).subtype) →ₗ[k]
      ((Fin j → ι) → ordinarySpace T μ) :=
  ((Filtration T μ j).comap (Filtration T μ (j + 1)).subtype).liftQ (layerMap T μ j)
    fun v hv => LinearMap.mem_ker.mpr ((layerMap_eq_zero_iff T μ j v).mpr hv)

theorem layerEmbedding_injective (T : ι → Module.End k V) (μ : ι → k) (j : ℕ) :
    Function.Injective (layerEmbedding T μ j) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.mem_ker, layerEmbedding, Submodule.liftQ_apply, layerMap_eq_zero_iff] at hx
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact hx

private theorem wf_le_filtration (T : ι → Module.End k V) (μ : ι → k) (W : Submodule k V) (j : ℕ) :
    Wf T μ W j ≤ Filtration T μ j :=
  inf_le_right

/-- The layers of the filtration traced on `W` embed in the same way. -/
noncomputable def generalizedLayerEmbedding (T : ι → Module.End k V) (μ : ι → k)
    (W : Submodule k V) (j : ℕ) :
    (Wf T μ W (j + 1) ⧸ (Wf T μ W j).comap (Wf T μ W (j + 1)).subtype) →ₗ[k]
      ((Fin j → ι) → ordinarySpace T μ) :=
  ((Wf T μ W j).comap (Wf T μ W (j + 1)).subtype).liftQ
    ((layerMap T μ j).comp (Submodule.inclusion (wf_le_filtration T μ W (j + 1))))
    fun _ hv => LinearMap.mem_ker.mpr
      ((layerMap_eq_zero_iff T μ j _).mpr (wf_le_filtration T μ W j hv))

theorem generalizedLayerEmbedding_injective (T : ι → Module.End k V) (μ : ι → k)
    (W : Submodule k V) (j : ℕ) : Function.Injective (generalizedLayerEmbedding T μ W j) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.mem_ker, generalizedLayerEmbedding, Submodule.liftQ_apply,
    LinearMap.comp_apply, layerMap_eq_zero_iff] at hx
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp v.2).1, hx⟩

/-- If the ordinary `μ`-space vanishes, so does every step of the filtration. -/
theorem filtration_eq_bot_of_ordinary_eq_bot (T : ι → Module.End k V) (μ : ι → k)
    (hcomm : ∀ i j : ι, Commute (T i) (T j)) (n : ℕ) (hord : ordinarySpace T μ = ⊥) :
    Filtration T μ n = ⊥ := by
  have _ := hcomm
  have hz : ∀ x ∈ ordinarySpace T μ, x = 0 := fun x hx => by
    rw [hord] at hx
    exact (Submodule.mem_bot k).mp hx
  induction n with
  | zero => exact filtration_zero T μ
  | succ n ih =>
    rw [eq_bot_iff]
    intro v hv
    have h0 : layerMap T μ n ⟨v, hv⟩ = 0 := by
      funext s
      exact Subtype.ext (hz _ (layerMap T μ n ⟨v, hv⟩ s).2)
    have hv' := (layerMap_eq_zero_iff T μ n ⟨v, hv⟩).mp h0
    rw [ih] at hv'
    exact hv'

theorem eq_bot_of_le_filtration_of_ordinary_eq_bot (T : ι → Module.End k V) (μ : ι → k)
    (hcomm : ∀ i j : ι, Commute (T i) (T j)) {n : ℕ} {W : Submodule k V}
    (hW : W ≤ Filtration T μ n) (hord : ordinarySpace T μ = ⊥) : W = ⊥ :=
  eq_bot_iff.mpr (hW.trans (filtration_eq_bot_of_ordinary_eq_bot T μ hcomm n hord).le)

end Filtration

section Example

/-- The nilpotent Jordan block `(x, y) ↦ (y, 0)` on `ℚ²`. -/
def jordanBlock : Module.End ℚ (ℚ × ℚ) :=
  (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)

theorem jordanBlock_apply (x y : ℚ) : jordanBlock (x, y) = (y, 0) :=
  rfl

theorem jordan_filtration_zero :
    Filtration (fun _ : Unit => jordanBlock) (fun _ => (0 : ℚ)) 0 = ⊥ :=
  filtration_zero _ _

theorem jordan_filtration_one_ne_bot :
    Filtration (fun _ : Unit => jordanBlock) (fun _ => (0 : ℚ)) 1 ≠ ⊥ := by
  intro h
  have hmem : ((1, 0) : ℚ × ℚ) ∈ ordinarySpace (fun _ : Unit => jordanBlock) (fun _ => (0 : ℚ)) := by
    rw [mem_ordinarySpace_iff]
    intro i
    simp [diffEnd, jordanBlock_apply]
  rw [ordinarySpace, h, Submodule.mem_bot] at hmem
  simp at hmem

theorem jordan_filtration_two :
    Filtration (fun _ : Unit => jordanBlock) (fun _ => (0 : ℚ)) 2 = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, y⟩ -
  rw [mem_filtration_iff]
  intro s
  simp [prodDiff, List.ofFn_succ, diffEnd, jordanBlock_apply]

/-- The first layer of the Jordan block embeds nontrivially. -/
theorem jordan_layerEmbedding_ne_zero :
    layerEmbedding (fun _ : Unit => jordanBlock) (fun _ => (0 : ℚ)) 1 ≠ 0 := by
  intro h
  have hv : ((0, 1) : ℚ × ℚ) ∈ Filtration (fun _ : Unit => jordanBlock) (fun _ => (0 : ℚ)) 2 := by
    rw [jordan_filtration_two]
    exact Submodule.mem_top
  have h' := congrArg
    (fun f => ((f (Submodule.Quotient.mk ⟨(0, 1), hv⟩) (fun _ => ()) : _) : ℚ × ℚ)) h
  simp [layerEmbedding, layerMap_apply, prodDiff, List.ofFn_succ, diffEnd, jordanBlock_apply] at h'

/-- Boundary case: with label `1` the ordinary space of the Jordan block is zero. -/
theorem jordan_shift_ordinarySpace_eq_bot :
    ordinarySpace (fun _ : Unit => jordanBlock) (fun _ => (1 : ℚ)) = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨x, y⟩ hv
  rw [mem_ordinarySpace_iff] at hv
  have h1 := congrArg Prod.fst (hv ())
  have h2 := congrArg Prod.snd (hv ())
  simp [diffEnd, jordanBlock_apply] at h1 h2
  rw [Submodule.mem_bot, Prod.mk_eq_zero]
  constructor <;> linarith

theorem jordan_shift_filtration_two_eq_bot :
    Filtration (fun _ : Unit => jordanBlock) (fun _ => (1 : ℚ)) 2 = ⊥ :=
  filtration_eq_bot_of_ordinary_eq_bot _ _ (fun _ _ => Commute.refl _) 2
    jordan_shift_ordinarySpace_eq_bot

end Example

end Liuxiv.GeneralizedEigenFiltration
