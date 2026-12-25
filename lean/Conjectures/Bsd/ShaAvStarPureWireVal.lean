import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarPureVal
import Conjectures.Bsd.ShaAvStarSoftBounds

open Conjectures.Bsd Conjectures.Bsd.ShaAvInitialBaseV1
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.RankCircuits.Modular

private lemma trivialNorm {K : Type} [Field K] (x : K) : trivAV K x ≤ 1 := by
  classical
  by_cases h : x = 0
  · simp [h]
  · simp [trivAV, AbsoluteValue.trivial_apply h]

private lemma atZero {S X : Type} [Fintype X] {W : Finset S → ℝ}
    (p : Price W (trivAV ℚ)) (L : Layout S X) (T : X → ℚ)
    (pureT : L.Pure T) (ne : T ≠ 0) : p.val L T = 0 := by
  classical
  apply le_antisymm (ShaAvStarPureVal.2.1 p L T pureT)
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := by by_contra! h; exact ne (funext h)
  let M := Layout.subsingle S PUnit
  have e : L.Res T M (fun _ => (1:ℚ)) := by
    have r := Layout.res_pull_mul T (f := fun _ => x)
      (L := L) (M := M) (fun s _ _ _ => L.refl s x) (M.pure_const (T x)⁻¹)
    simpa [hx] using r
  simp only [Layout.Res, finsum_eq_sum_of_fintype] at e
  obtain ⟨f,hf,app⟩ := e
  rw [← ShaAvStarPureVal.1 p]
  refine p.mono_kernel hf ?_ app
  exact fun i => trivialNorm (f i)

private lemma addBlock {S X I : Type} [Fintype X] [Fintype I] [Nonempty I]
    {W : Finset S → ℝ} (p : Price W (trivAV ℚ)) {s : Finset S} {L : Layout S X}
    {T : I → X → ℚ} (hs : s.Nonempty) (sub : L.supp ⊆ s)
    (bl : IsBlock s L T) (ne : ∀ i, T i ≠ 0) (pu : ∀ i, L.Pure (T i)) :
    p.val L (∑ i, T i) = ((W s * Real.log (Fintype.card I : ℝ)) : WithBot ℝ) := by
  rw [p.direct hs sub bl]
  simp only [fun i => atZero p L (T i) (pu i) (ne i),ShaAvStarSoftBounds.2.2.2.1,zero_add]

private lemma priceWire {S X : Type} [Fintype X] [Nonempty X] (p : MPrice S) (a b : S) :
    p.price.val (Layout.wire a b X) (wire X ℚ) =
      ((p.d a b * Real.log (Fintype.card X : ℝ)) : WithBot ℝ) := by
  classical
  let L := Layout.wire a b X
  let T := fun i : X => fun z : X × X => if z = (i,i) then (1:ℚ) else 0
  have eq : wire X ℚ = ∑ i, T i := by
    funext ⟨x,y⟩
    simp [Finset.sum_apply, T, wire, Prod.mk.injEq, ite_and, eq_comm]
  have sub : L.supp ⊆ ({a,b} : Finset S) := by
    rintro k ⟨x,y,hn⟩
    by_contra h
    simp at h
    exact hn ⟨fun e => (h.1 e).elim,fun e => (h.2 e).elim⟩
  rw [eq]
  refine addBlock p.price (Finset.insert_nonempty a _) sub ?_ ?_ ?_
  · intro k hk i j x y rel hi hj
    simp [T] at hi hj
    subst x y
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact rel.1 rfl
    · exact rel.2 (Finset.mem_singleton.mp h)
  · intro i bad
    have h := congrFun bad (i,i)
    simp [T] at h
  · intro i
    exact Layout.pure_eq (f := id) (g := fun _ => (i,i)) L.local_id
      (fun s _ _ _ => L.refl s _)

theorem Conjectures.Bsd.ShaAvStarPureWireVal : (((∀ {S X : Type} [Fintype X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (T : X → ℚ), L.Pure T → T ≠ 0 → p.val L T = 0) ∧ (∀ {S X I : Type} [Fintype X] [Fintype I] [Nonempty I] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) {s : Finset S} {L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X} {T : I → X → ℚ}, s.Nonempty → L.supp ⊆ s → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L T → (∀ i, T i ≠ 0) → (∀ i, L.Pure (T i)) → p.val L (∑ i, T i) = ((W s * Real.log (Fintype.card I : ℝ)) : WithBot ℝ)) ∧ (∀ {S X : Type} [Fintype X] [Nonempty X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b : S), p.price.val (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire a b X) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire X ℚ) = ((p.d a b * Real.log (Fintype.card X : ℝ)) : WithBot ℝ)) ∧ (∀ {S X : Type} [Fintype X] [Nonempty X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b : S), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire a b X) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire X ℚ) = p.d a b * Real.log (Fintype.card X : ℝ)))) := by
  refine ⟨atZero,addBlock,priceWire,?_⟩
  intro S X _ _ p a b
  unfold FlexPrice.real
  rw [priceWire]
  rfl
