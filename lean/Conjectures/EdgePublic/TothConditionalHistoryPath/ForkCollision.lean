import Conjectures.EdgePublic.TothConditionalHistoryPath.Branch

/- The path-switching argument adapts Usha411 in
   Conjectures.EdgePublic.TothQuantitativePrefixLaw, by ushuaia05,
   commit 46f2727af48528cbd27dba887d5f64981926c550 (Apache-2.0),
   and the earlier TothEarlyWindowSharpCovariance argument by overmanou.
   Here the path functional is arbitrary, the two edge words share one
   initial permutation, and the comparison is centered conditionally. -/

namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Finset Usha411

variable {k m n : ℕ}

lemma general_collision (hk : 1 ≤ k)
    (W : (Fin m → Fin k × Fin k) → ℝ) (hW : ∀ q, |W q| ≤ 1)
    {u : Fin m → Bool} {p : Fin m → Fin k × Fin k}
    (hSame : ∀ q, apart u q → W q = W p) :
    |W p - 1/(k:ℝ)^(2*m) * ∑ q, W q| ≤ 8*(m:ℝ)^2/k := by
  have hk_pos : (0:ℝ) < k := by positivity
  let flat (e : Fin m → Fin k × Fin k) : Fin m ⊕ Fin m → Fin k := Sum.elim (fun s => (e s).1) (fun s => (e s).2)
  let GoodE : Finset (Fin m → Fin k × Fin k) := univ.filter (fun e => Function.Injective (flat e))
  have hbad_card : ((univ \ GoodE).card : ℝ) ≤ 4 * (m : ℝ) ^ 2 * (k : ℝ) ^ (2 * m) / (k : ℝ) := by
    let flatEquiv : (Fin m → Fin k × Fin k) ≃ (Fin m ⊕ Fin m → Fin k) :=
      { toFun := flat
        invFun := fun g s => (g (Sum.inl s), g (Sum.inr s))
        left_inv := fun e => by funext s; simp [flat]
        right_inv := fun g => by funext x; cases x <;> rfl }
    have hsub : (univ \ GoodE).image flatEquiv ⊆
        ((univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m))).biUnion
          (fun pq => if pq.1 ≠ pq.2 then univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g pq.1 = g pq.2) else ∅) := by
      intro g hg
      rcases mem_image.mp hg with ⟨e, he, rfl⟩
      have hnot : ¬ Function.Injective (flat e) := fun h => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ e, h⟩)
      unfold Function.Injective at hnot; push Not at hnot
      rcases hnot with ⟨p, q, hpq, hne⟩
      refine mem_biUnion.mpr ⟨(p, q), mem_product.mpr ⟨mem_univ p, mem_univ q⟩, ?_⟩
      rw [ite_eq_left hne]; exact mem_filter.mpr ⟨mem_univ _, hpq⟩
    have hpair_card : ∀ p q : Fin m ⊕ Fin m, p ≠ q →
        (univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g p = g q)).card * k = k ^ (2 * m) := by
      intro p q hpq
      have hbij : (univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g p = g q)).card =
          Fintype.card ({ x : Fin m ⊕ Fin m // x ≠ q } → Fin k) := by
        let e1 : { g : Fin m ⊕ Fin m → Fin k // g p = g q } ≃ ({ x : Fin m ⊕ Fin m // x ≠ q } → Fin k) :=
          { toFun := fun g x => g.1 x.1
            invFun := fun h => ⟨fun x => if hx : x = q then h ⟨p, hpq⟩ else h ⟨x, hx⟩, by
              dsimp only; rw [dite_eq_right hpq, dite_eq_left rfl]⟩
            left_inv := fun g => by
              apply Subtype.ext; funext x; dsimp only
              by_cases hx : x = q
              · subst hx; rw [dite_eq_left rfl]; exact g.2
              · rw [dite_eq_right hx]
            right_inv := fun h => by
              funext ⟨x, hx⟩; dsimp only; rw [dite_eq_right hx] }
        rw [← Fintype.card_subtype, Fintype.card_congr e1]
      rw [hbij, Fintype.card_fun, Fintype.card_fin]
      have hsub_card : Fintype.card { x : Fin m ⊕ Fin m // x ≠ q } + 1 = 2 * m := by
        have h1 : Fintype.card { x : Fin m ⊕ Fin m // x ≠ q } = ((univ : Finset (Fin m ⊕ Fin m)).erase q).card := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        rw [h1, card_erase_of_mem (mem_univ q), card_univ, Fintype.card_sum, Fintype.card_fin]
        have hm1 : 1 ≤ 2 * m := by
          have : 0 < Fintype.card (Fin m ⊕ Fin m) := Fintype.card_pos_iff.mpr ⟨p⟩
          rw [Fintype.card_sum, Fintype.card_fin] at this; omega
        omega
      rw [← pow_succ, hsub_card]
    have hnat_le : (univ \ GoodE).card * k ≤ (2 * m) * (2 * m) * k ^ (2 * m) := by
      have hcard_eq := card_image_of_injective (univ \ GoodE) flatEquiv.injective
      rw [← hcard_eq]
      calc ((univ \ GoodE).image flatEquiv).card * k
          ≤ (((univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m))).biUnion
              (fun pq => if pq.1 ≠ pq.2 then univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g pq.1 = g pq.2) else ∅)).card * k :=
            Nat.mul_le_mul_right k (card_le_card hsub)
        _ ≤ (∑ pq ∈ (univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m)),
              (if pq.1 ≠ pq.2 then univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g pq.1 = g pq.2) else ∅).card) * k :=
            Nat.mul_le_mul_right k card_biUnion_le
        _ = ∑ pq ∈ (univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m)),
              (if pq.1 ≠ pq.2 then univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g pq.1 = g pq.2) else ∅).card * k :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _pq ∈ (univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m)), k ^ (2 * m) := by
            apply sum_le_sum; intro pq _
            by_cases hne : pq.1 ≠ pq.2
            · rw [ite_eq_left hne, hpair_card pq.1 pq.2 hne]
            · rw [ite_eq_right hne, card_empty, zero_mul]; exact Nat.zero_le _
        _ = (2 * m) * (2 * m) * k ^ (2 * m) := by
            rw [sum_const, card_product, card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul]; ring
    rw [le_div_iff₀ hk_pos]
    have hR : (((univ \ GoodE).card * k : ℕ) : ℝ) ≤ (((2*m)*(2*m)*k^(2*m) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_le
    push_cast at hR
    linarith only [hR]
  have heq (q) (hq : q ∈ GoodE) : W q = W p := by
    apply hSame
    have hinj := (mem_filter.mp hq).2
    intro i j _ _
    exact ⟨fun hij => ⟨fun h => hij (Sum.inl.inj (hinj h)), fun h => hij (Sum.inr.inj (hinj h))⟩,
      fun h => Sum.inl_ne_inr (hinj h)⟩
  let r := (k:ℝ)^(2*m)
  have hr : 0 < r := by unfold r; positivity
  have hc : 1/r * ∑ _q : Fin m → Fin k × Fin k, W p = W p := by
    rw [sum_const, card_univ, nsmul_eq_mul, pairCard, ← mul_assoc, one_div_mul_cancel hr.ne', one_mul]
  rw [← hc, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1/r)]
  have hz : ∑ q ∈ GoodE, (W p - W q) = 0 := sum_eq_zero fun q hq => sub_eq_zero.mpr (heq q hq).symm
  rw [← sum_sdiff (subset_univ GoodE), hz, add_zero]
  have hb : |∑ q ∈ univ \ GoodE, (W p - W q)| ≤ ((univ \ GoodE).card:ℝ)*2 := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := univ \ GoodE) (f := fun q => |W p-W q|) (g := fun _ => (2:ℝ))
       fun q _ => (abs_sub _ _).trans (by linarith [hW p,hW q]))
  calc
    _ ≤ 1/r * ((4*(m:ℝ)^2*r/k)*2) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right hbad_card (by norm_num))) (by positivity)
    _ = _ := by field_simp; ring

lemma fork_same (η lam : ℝ) (F : List (ℕ → ℝ) → ℝ)
    {u : Fin (n+n) → Bool} {p q : Fin (n+n) → Fin k × Fin k} (hp : apart u p) (hq : apart u q) :
    unifK k (pairBoth η lam F u p) = unifK k (pairBoth η lam F u q) := by
  let m := n+n
  let S := {i : Fin m // u i = true}
  let e := (Fintype.equivFin S).symm
  have pairs (r : Fin m → Fin k × Fin k) (hr : apart u r) :
      Function.Injective (fun i => (r (e i).1).1) ∧
      Function.Injective (fun i => (r (e i).1).2) ∧ ∀ i j, (r (e i).1).1 ≠ (r (e j).1).2 := by
    have d (i j) := hr _ _ (e i).2 (e j).2
    refine ⟨?_, ?_, fun i j => (d i j).2⟩
    · exact fun i j H => e.injective (Subtype.ext (by_contra fun w => ((d i j).1 w).1 H))
    · exact fun i j H => e.injective (Subtype.ext (by_contra fun w => ((d i j).1 w).2 H))
  obtain ⟨a,b,c⟩ := pairs p hp
  obtain ⟨d,f,g⟩ := pairs q hq
  obtain ⟨γ, hγ⟩ := exists_perm_map_disjoint_pairs _ _ _ _ a b c d f g
  have h (i) (hi : u i = true) : γ (p i).1 = (q i).1 ∧ γ (p i).2 = (q i).2 := by
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    simpa only [hj] using hγ j
  have hs (i : Fin m) :
      (if u i then Equiv.swap (q i).1 (q i).2 else 1) =
      MulAut.conj γ (if u i then Equiv.swap (p i).1 (p i).2 else 1) := by
    split
    · rename_i hi
      rw [← (h i hi).1, ← (h i hi).2, Equiv.swap_apply_apply, MulAut.conj_apply]
    · exact (map_one _).symm
  rw [← unifK_conj k γ (pairBoth η lam F u q)]
  apply congrArg (unifK k)
  funext π
  have he (a : Fin n → Fin m) :
      record η (u ∘ a) (q ∘ a) (γ * π * γ⁻¹) = record η (u ∘ a) (p ∘ a) π := by
    unfold record
    apply congrArg List.ofFn
    funext j
    simp only [Function.comp_apply, hs]
    rw [show γ * π * γ⁻¹ = MulAut.conj γ π from rfl]
    have heq (L : List (Fin n)) :
        (L.map (fun i => MulAut.conj γ (if u (a i) then
          Equiv.swap (p (a i)).1 (p (a i)).2 else 1))).prod =
        MulAut.conj γ (L.map (fun i => if u (a i) then
          Equiv.swap (p (a i)).1 (p (a i)).2 else 1)).prod := by
      rw [map_list_prod, List.map_map]
      rfl
    rw [heq, ← map_mul, MulAut.conj_apply, readK_conj]
  unfold pairBoth centered
  rw [he, he, finite_conj]

lemma pairBoth_bound (hk : 1 ≤ k)
    (η q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F)
    (u : Fin (n+n) → Bool) (p : Fin (n+n) → Fin k × Fin k) (π : Equiv.Perm (Fin k)) :
    |pairBoth η q F u p π| ≤ 1 := by
  have hc (v : Fin n → Bool) (s : Fin n → Fin k × Fin k) : |centered η q F v s π| ≤ 1 :=
    center_bound (hf.1 _) (finite_bound hk η q hq hq' F hf n π)
  rw [pairBoth, abs_mul]
  exact mul_le_one₀ (hc _ _) (abs_nonneg _) (hc _ _)

lemma maskBoth_bound (hk : 1 ≤ k)
    (η q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F)
    (u : Fin (n+n) → Bool) : |maskBoth k η q F u| ≤ 1 := by
  unfold maskBoth
  apply prefU
  intro π
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (k:ℝ)^(2*(n+n)))]
  have h1 : |∑ p, pairBoth η q F u p π| ≤ ∑ _ : Fin (n+n) → Fin k × Fin k, (1:ℝ) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => pairBoth_bound hk η q hq hq' F hf _ _ _)
  rw [sum_const, card_univ, nsmul_eq_mul, pairCard, mul_one] at h1
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (one_div_mul_cancel (by positivity))

lemma fork_collision (hk : 1 ≤ k)
    (η q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F)
    {u : Fin (n+n) → Bool} {p : Fin (n+n) → Fin k × Fin k} (hp : apart u p) :
    |unifK k (pairBoth η q F u p) - maskBoth k η q F u| ≤ 8*((n+n:ℕ):ℝ)^2/k := by
  unfold maskBoth
  rw [unifK_smul, unifK_sum]
  exact general_collision hk (fun p => unifK k (pairBoth η q F u p))
    (fun p => prefU (pairBoth_bound hk η q hq hq' F hf u p))
    (fun r hr => fork_same η q F hr hp)


end
end Path765
