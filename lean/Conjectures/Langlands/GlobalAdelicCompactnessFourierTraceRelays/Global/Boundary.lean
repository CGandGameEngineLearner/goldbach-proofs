import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Trace

namespace LanglandsBCKit.GlobalInterfaces

/-! Cofinality of the truncation thresholds makes the active sets
eventually empty at each point. A single fixed cut bounds all later
errors by absolute values of compensated terms at that cut. -/

noncomputable section
namespace LanglandsBCGlobal.Arthur

open Filter Topology MeasureTheory
variable {P A X : Type*} [Fintype P] {Coset N : P → Type*} {D : Cuts A X Coset}
  {ray : ℕ → A}

def Escapes (D : Cuts A X Coset) (ray : ℕ → A) : Prop :=
  ∀ p i, Tendsto (fun n => D.threshold p (ray n) i) atTop atTop

namespace Escapes

theorem subset (h : Escapes D ray) (T : A) :
    ∀ᶠ n in atTop, ∀ p x, D.active p (ray n) x ⊆ D.active p T x := by
  apply eventually_all.mpr
  intro p
  have h₀ : ∀ᶠ n in atTop, ∀ i, D.threshold p T i ≤ D.threshold p (ray n) i :=
    eventually_all.mpr fun i => (h p i).eventually (eventually_ge_atTop _)
  filter_upwards [h₀] with n hn x d hd
  exact (D.memActive _ _ _ _).mpr fun i =>
    (hn i).trans_lt ((D.memActive _ _ _ _).mp hd i)

theorem empty (h : Escapes D ray) (x : X) :
    ∀ᶠ n in atTop, ∀ p, D.active p (ray n) x = ∅ := by
  apply eventually_all.mpr
  intro p
  let i : Fin (D.corank p) := ⟨0,D.proper p⟩
  have he : ∀ᶠ n in atTop, ∀ d ∈ D.active p (ray 0) x,
      D.height p d x i ≤ D.threshold p (ray n) i :=
    (eventually_all_finset _).mpr fun _ _ => (h p i).eventually (eventually_ge_atTop _)
  filter_upwards [h.subset (ray 0),he] with n hn hall
  exact Finset.eq_empty_iff_forall_notMem.mpr fun d hd =>
    (hall d (hn p x hd)).not_gt ((D.memActive _ _ _ _).mp hd i)

end Escapes

namespace Kernels

variable [∀ p, MeasurableSpace (N p)] {U : Averages X Coset N} (C : Kernels D U)

def envelope (T : A) (x : X) :=
  ∑ p, ∑ d ∈ D.active p T x, ‖C.modified p d x - U.term (C.kernel x) p d x‖

theorem dominated (h : Escapes D C.ray) (T : A) :
    ∀ᶠ n in atTop, ∀ x, ‖C.boundary n x‖ ≤ C.envelope T x := by
  filter_upwards [h.subset T] with n hn x
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro p _
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (hn p x)
    (fun _ _ _ => norm_nonneg _))

theorem vanishes (h : Escapes D C.ray) (x : X) :
    ∀ᶠ n in atTop, C.boundary n x = 0 := by
  filter_upwards [h.empty x] with n hn
  simp [boundary,hn]

variable {I J : Type*} [MeasurableSpace X] [MeasurableSpace I] [MeasurableSpace J]
  {μ : Measure X} {ν : Measure I} {ξ : Measure J} [SFinite μ] [SFinite ν] [SFinite ξ]
  (G : Expansion μ ν C.geometric) (S : Expansion μ ξ C.spectral)

theorem comparison (h : Escapes D C.ray) {T : A} (hb : Integrable (C.envelope T) μ) :
    Tendsto (fun n => G.side n - S.side n) atTop (𝓝 0) := by
  apply G.residual S
  apply G.dominated S hb
  · filter_upwards [C.dominated h T] with n hn
    exact Eventually.of_forall fun x => by rw [C.difference]; exact hn x
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [C.vanishes h x] with n hn
    rw [C.difference,hn]

end Kernels
end LanglandsBCGlobal.Arthur
end

end LanglandsBCKit.GlobalInterfaces
