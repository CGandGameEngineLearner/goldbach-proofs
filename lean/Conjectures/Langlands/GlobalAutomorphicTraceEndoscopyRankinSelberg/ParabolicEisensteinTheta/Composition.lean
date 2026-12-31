
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.Levi
import Mathlib.Order.Sigma
import Mathlib.Data.Finset.Sort



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open scoped Classical
variable {n k : ℕ}
/- The ordering is by block number first, then by row within the block. -/
variable (d : Fin k → ℕ) (s : ∑ a, d a = n)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev Rows := Σₗ a, Fin (d a)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def rows : Fin n ≃o Rows d :=
  Fintype.orderIsoFinOfCardEq _ (by
    change Fintype.card (Σ a, Fin (d a)) = n
    simpa [Fintype.card_sigma] using s)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def composition : Shape n k where
  toFun i := (rows d s i).1
  monotone' _ _ h := by
    rcases Sigma.Lex.le_def.mp ((rows d s).monotone h) with e|⟨e,_⟩
    · exact e.le
    exact e.le

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def asSigma : Fin n ≃ (Σ a, Fin (d a)) :=
  (rows d s).toEquiv.trans (Equiv.refl _)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def enumerate (a : Fin k) : Fin (d a) ≃ Fibre (composition d s) a :=
  let e : Fin (d a) ≃ {x : (Σ i, Fin (d i)) // x.fst = a} := {
    toFun j := ⟨⟨a,j⟩,rfl⟩
    invFun x := cast (congrArg (fun i => Fin (d i)) x.property) x.val.snd
    left_inv _ := rfl
    right_inv := by rintro ⟨⟨i,j⟩,rfl⟩; rfl }
  e.trans (Equiv.subtypeEquiv (asSigma d s)
    (p := fun j => composition d s j = a)
    (q := fun x => x.fst = a) (fun _ => Iff.rfl)).symm

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem sizes (a : Fin k) : size (composition d s) a = d a := by
  rw [size,← Fintype.card_congr (enumerate d s a),Fintype.card_fin]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem onto (h : ∀ a, 0 < d a) : Function.Surjective (composition d s) :=
  fun a => ⟨_,(enumerate d s a ⟨0,h a⟩).property⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem proper (h : ∀ a, 0 < d a) (hk : 2 ≤ k) :
    ∃ i j, composition d s j < composition d s i := by
  obtain ⟨i,u⟩ := onto d s h ⟨1,hk⟩
  obtain ⟨j,w⟩ := onto d s h ⟨0,by omega⟩
  exact ⟨i,j,by rw [u,w]; exact Nat.zero_lt_one⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem shared (b : Shape n k) (F : Type*) [CommRing F] :
    std b F = parabolic b F := rfl

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem shared_projection (b : Shape n k) {F : Type*} [CommRing F] (g : std b F) :
    cut b g = leviProjection b g := rfl


set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem proper_GL_SL (R : Type*) [CommRing R] [Nontrivial R] (h : ∀ a, 0 < d a)
    (hk : 2 ≤ k) : std (composition d s) R ≠ ⊤ ∧ special (composition d s) R ≠ ⊤ := by
  obtain ⟨i,j,l⟩ := proper d s h hk
  obtain ⟨x,hx,t⟩ := strict (F := R) _ l
  have e : x ∈ (Matrix.SpecialLinearGroup.toGL :
      Matrix.SpecialLinearGroup (Fin n) R →* _).range := by
    rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
    exact hx
  obtain ⟨y,rfl⟩ := e
  exact ⟨fun w => t (w.symm ▸ Subgroup.mem_top _),
    fun w => t (show y ∈ special (composition d s) R from w.symm ▸ Subgroup.mem_top _)⟩

end LFInfra.ParabolicEisensteinTheta
end
