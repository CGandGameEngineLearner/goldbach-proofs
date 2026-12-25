import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarComparisonTmul
import Conjectures.Bsd.ShaAvStarSmallError

open Conjectures.Bsd
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Finset

namespace Reblock

variable {S X Y A B : Type}

/-- A kernel can be transported along a change of index on both sides.
All three cost parameters are preserved exactly. -/
lemma pull [Finite B] [Finite Y] {b k r : ℕ} {L : Layout S X} {t : X → ℚ}
    {N : Layout S Y} {u : Y → ℚ} (e : A ≃ X) (d : B ≃ Y) (h : Approx b k r L t N u) :
    Approx b k r (L.comap e) (t ∘ e) (N.comap d) (u ∘ d) := by
  obtain ⟨f,⟨I,ft,z,hI,hz,eq⟩,err⟩ := h
  let g (p : A × B) := (e p.1,d p.2)
  refine ⟨f ∘ g,⟨I,ft,fun i => z i ∘ g,hI,?_,fun p => eq (g p)⟩,?_⟩
  · intro i
    obtain ⟨v,hv,sv,ev⟩ := hz i
    exact ⟨fun s => v s ∘ g,fun s a a' ha => hv s (g a) (g a') ha,
      fun s a => sv s (g a),fun a => ev (g a)⟩
  · intro a
    let _ := Fintype.ofFinite B
    let _ := Fintype.ofFinite Y
    have eqK : applyK (f ∘ g) (u ∘ d) a = applyK f u (e a) := by
      simp only [applyK,finsum_eq_sum_of_fintype]
      exact Fintype.sum_equiv d _ _ (fun _ => rfl)
    rw [eqK]
    exact err (e a)

lemma flatten (L : Layout S X) (t : X → ℚ) (m n : ℕ) :
    ∃ e : (Fin n → Fin m → X) ≃ (Fin (n * m) → X),
      tpow (tpow t m) n = tpow t (n*m) ∘ e ∧
      (L.pow m).pow n = (L.pow (n*m)).comap e := by
  let π : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
  let e := (Equiv.curry (Fin n) (Fin m) X).symm.trans (π.arrowCongr (Equiv.refl X))
  have atPair (x : Fin n → Fin m → X) (i : Fin n × Fin m) : e x (π i) = x i.1 i.2 := by
    change x (π.symm (π i)).1 (π.symm (π i)).2 = _
    rw [π.symm_apply_apply]
  refine ⟨e,?_,?_⟩
  · funext x
    simp only [tpow_apply,Function.comp_apply]
    rw [← Fintype.prod_prod_type' (fun i j => t (x i j))]
    exact Fintype.prod_equiv π _ _ fun i => congrArg t (atPair x i).symm
  apply Layout.ext
  intro s x y
  change (∀ i j, L.rel s (x i j) (y i j)) ↔ ∀ a, L.rel s (e x a) (e y a)
  constructor
  · intro h a
    obtain ⟨⟨i,j⟩,rfl⟩ := π.surjective a
    rw [atPair,atPair]
    exact h i j
  · intro h i j
    specialize h (π (i,j))
    rw [atPair,atPair] at h
    exact h

lemma groupBlocks [Finite Y] (b k r : ℕ) (L : Layout S X) (t : X → ℚ)
    (N : Layout S Y) (u : Y → ℚ) (m n : ℕ)
    (h : Approx b k r (L.pow (n*m)) (tpow t (n*m)) (N.pow (n*m)) (tpow u (n*m))) :
    Approx b k r ((L.pow m).pow n) (tpow (tpow t m) n)
      ((N.pow m).pow n) (tpow (tpow u m) n) := by
  obtain ⟨e,hx,hl⟩ := flatten L t m n
  obtain ⟨d,hy,hn⟩ := flatten N u m n
  rw [hx,hl,hy,hn]
  exact pull e d h

end Reblock

theorem Conjectures.Bsd.ShaAvStarComparisonPow : (((∀ {S X : Type} (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (m n : ℕ), ∃ e : (Fin n → Fin m → X) ≃ (Fin (n * m) → X), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow t m) n = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow t (n * m) ∘ e ∧ (L.pow m).pow n = (L.pow (n * m)).comap e) ∧ (∀ {S X Y : Type} [Finite Y] (b k r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ) (m n : ℕ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r (L.pow (n * m)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow t (n * m)) (N.pow (n * m)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow u (n * m)) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r ((L.pow m).pow n) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow t m) n) ((N.pow m).pow n) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow u m) n)) ∧ (∀ {S X Y : Type} [Finite S] [Finite X] [Finite Y] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ) (m : ℕ), 0 < m → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison (L.pow m) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow t m) (N.pow m) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow u m)))) := by
  refine ⟨?_,?_,?_⟩
  · intro S X
    exact Reblock.flatten
  · intro S X Y _
    exact Reblock.groupBlocks
  intro S X Y _ _ _ L t N u m hm h c hc
  obtain ⟨k,hk⟩ := h (c*m) (Nat.mul_pos hc hm)
  obtain ⟨n₀,hn⟩ := Filter.eventually_atTop.mp hk
  refine ⟨k*m, Filter.eventually_atTop.mpr ⟨n₀,?_⟩⟩
  intro n hn'
  have large : n ≤ n*m := Nat.le_mul_of_pos_right n hm
  have a := hn (n*m) (hn'.trans large)
  rw [Nat.mul_div_mul_right _ _ hm, ← mul_assoc k n m, mul_right_comm k n m] at a
  obtain ⟨f,hf,err⟩ := Reblock.groupBlocks _ _ _ L t N u m n a
  have le : c*n ≤ c*m*(n*m) :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_right c hm) large
  exact ⟨f,hf,fun x => ShaAvStarSmallError.2.2.2.2.2.2.2.2.1 le _ (err x)⟩
