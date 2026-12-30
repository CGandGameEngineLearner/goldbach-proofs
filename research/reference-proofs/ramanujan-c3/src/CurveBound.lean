import CurveSpan
namespace ResearchSupport.Defs.Ramanujan.C3.PureComparison
open Module Integration
noncomputable section


theorem curve_continuous (f : ℂ → ℕ → ℂ) (hf : f ∈ curves) (l : Dual ℂ (ℕ → ℂ)) :
    Continuous (fun z => l (f z)) := by
  have h := curve_span f hf
  clear hf
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a,ha,b,rfl⟩ := h
    simp only [map_smul]
    exact ha.smul (continuous_const (y := l b))
  | zero => exact continuous_const (y := l 0)
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply,map_add]
    exact hx.add hy
  | smul a x _ hx =>
    simp only [Pi.smul_apply,map_smul]
    exact (continuous_const (y := a)).smul hx

theorem curve_bounded (f : ℂ → ℕ → ℂ) (hf : f ∈ curves)
    (h : ∀ z : ℂ, z ≠ 0 → f z ∈ boundedSeq) : f 0 ∈ boundedSeq := by
  by_contra hn
  obtain ⟨l,hl,h0⟩ := Averaging.separate_one (U := boundedSeq.toSubmodule) hn
  have hc := curve_continuous f hf l
  have he : (fun z => l (f z)) = fun _ => (0 : ℂ) :=
    Continuous.ext_on (dense_compl_singleton 0) hc continuous_const (fun z hz => h0 _ (h z hz))
  exact one_ne_zero (hl.symm.trans (congrFun he 0))

variable {ι V : Type} [AddCommGroup V] [Module ℂ V] (S : Subalgebra ℂ (ι → ℂ))

def controlled (A : ι → End ℂ V) : Prop := ∀ v (l : Dual ℂ V), (fun i => l (A i v)) ∈ S

theorem controlled_mul [FiniteDimensional ℂ V] {A B : ι → End ℂ V}
    (hA : controlled S A) (hB : controlled S B) :
    controlled S (fun i => A i * B i) := by
  let b := Module.finBasis ℂ V
  intro v l
  have e : (fun i => l ((A i * B i) v)) =
      ∑ j, (fun i => b.coord j (B i v)) * (fun i => l (A i (b j))) := by
    funext i
    rw [Finset.sum_apply,mul_apply_eq_comp]
    conv => lhs;rw [← b.sum_repr (B i v)]
    simp only [map_sum,map_smul,Pi.mul_apply,smul_eq_mul,Module.Basis.coord_apply]
  rw [e]
  exact S.sum_mem fun j _ => S.mul_mem (hB _ _) (hA _ _)
