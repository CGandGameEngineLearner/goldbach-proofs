import Mathlib
import Conjectures.TriangleLogSaving.Gu01

open Finset
open scoped Classical
namespace GpTree
noncomputable section
def view (f g : ℤ → ℤ → ℝ) (A : Finset ℤ) (x : ℤ) : ℤ → ℝ × ℝ :=
  fun a => if a ∈ A then (f x a, g x a) else (0,0)

private def dim (P : ℤ → ℤ → ℝ × ℝ) (T : Finset ℤ) :=
  Module.finrank ℝ (Submodule.span ℝ (P '' (T : Set ℤ)))

private lemma dim_drop (P : ℤ → ℤ → ℝ × ℝ) (T : Finset ℤ)
    (F : (ℤ → ℝ × ℝ) →ₗ[ℝ] ℝ) (u : ℤ) (hu : u ∈ T) (hne : F (P u) ≠ 0) :
    dim P (T.filter fun x => F (P x) = 0) < dim P T := by
  let V := T.filter fun x => F (P x) = 0
  let L := Submodule.span ℝ (P '' (T : Set ℤ))
  let K := Submodule.span ℝ (P '' (V : Set ℤ))
  have hfin : FiniteDimensional ℝ L :=
    FiniteDimensional.span_of_finite ℝ (T.finite_toSet.image P)
  have sub : K ≤ L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.subset_span ⟨x,(mem_filter.mp hx).1,rfl⟩
  have hker : K ≤ LinearMap.ker F := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact LinearMap.mem_ker.mpr (mem_filter.mp hx).2
  refine Submodule.finrank_lt_finrank_of_lt (show K < L from lt_of_le_not_ge sub ?_)
  intro he
  have huL : P u ∈ L := Submodule.subset_span ⟨u,hu,rfl⟩
  exact hne (LinearMap.mem_ker.mp (hker (he huL)))

private lemma dim_grow (P Q : ℤ → ℤ → ℝ × ℝ) (T U : Finset ℤ) (hu : U ⊆ T)
    (j : ℤ) (he : ∀ x a, a ≠ j → Q x a = P x a) : dim Q U ≤ dim P T + 2 := by
  let e₁ : ℤ → ℝ × ℝ := fun a => if a = j then (1,0) else (0,0)
  let e₂ : ℤ → ℝ × ℝ := fun a => if a = j then (0,1) else (0,0)
  let B : Finset (ℤ → ℝ × ℝ) := {e₁,e₂}
  let V := Submodule.span ℝ (B : Set (ℤ → ℝ × ℝ))
  let L := Submodule.span ℝ (P '' (T : Set ℤ))
  have hfin : FiniteDimensional ℝ L :=
    FiniteDimensional.span_of_finite ℝ (T.finite_toSet.image P)
  have hfinV : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ B.finite_toSet
  have hV : Module.finrank ℝ V ≤ 2 := by
    apply le_trans (finrank_span_finset_le_card B)
    exact (card_insert_le e₁ {e₂}).trans (by simp)
  have h₁ : e₁ ∈ V := Submodule.subset_span (show e₁ ∈ (B : Set (ℤ → ℝ × ℝ)) by simp [B])
  have h₂ : e₂ ∈ V := Submodule.subset_span (show e₂ ∈ (B : Set (ℤ → ℝ × ℝ)) by simp [B])
  have hle : Submodule.span ℝ (Q '' (U : Set ℤ)) ≤ L ⊔ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    have hp : P x ∈ L := Submodule.subset_span ⟨x,hu hx,rfl⟩
    let w := Q x j - P x j
    refine Submodule.mem_sup.mpr ⟨P x,hp,_,V.add_mem (V.smul_mem w.1 h₁) (V.smul_mem w.2 h₂),?_⟩
    funext a
    by_cases ha : a = j
    · subst a
      ext <;> simp [e₁,e₂,w]
    · simp [e₁,e₂,ha,he x a ha]
  apply le_trans (Submodule.finrank_mono hle)
  change Module.finrank ℝ (L ⊔ V : Submodule ℝ (ℤ → ℝ × ℝ)) ≤ Module.finrank ℝ L + 2
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L V
  omega

private lemma dim_root (f g : ℤ → ℤ → ℝ) (S : Finset ℤ) :
    dim (view f g {0}) S ≤ 2 := by
  let zero : ℤ → ℤ → ℝ × ℝ := 0
  have hz : dim zero S = 0 := by
    have eq : Submodule.span ℝ (zero '' (S : Set ℤ)) = ⊥ := by
      refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
      rintro _ ⟨x,_,rfl⟩
      exact Submodule.zero_mem _
    rw [dim,eq]
    simp
  have h := dim_grow zero (view f g {0}) S S (Subset.refl _) 0 (by
    intro x a ha
    simp [view,ha,zero])
  simpa only [hz,zero_add] using h

private lemma tree_card (k d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (J : Finset ℤ) (hJ : J.card ≤ k) (Z : Finset (Finset ℤ))
    (Y : ℤ → Finset (Finset ℤ))
    (hZ : Z.card ≤ 2^(d-1)*k^r)
    (hY : ∀ a ∈ J, (Y a).card ≤ 2^(d-1)*k^(r-1)) :
    (Z ∪ J.biUnion Y).card ≤ 2^d*k^r := by
  have huv : (J.biUnion Y).card ≤ 2^(d-1)*k^r := by
    calc
      _ ≤ ∑ a ∈ J, (Y a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ J, 2^(d-1)*k^(r-1) := sum_le_sum hY
      _ = J.card * (2^(d-1)*k^(r-1)) := by rw [sum_const,smul_eq_mul]
      _ ≤ k * (2^(d-1)*k^(r-1)) := Nat.mul_le_mul_right _ hJ
      _ = _ := by
        rw [mul_comm k, mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add hZ huv).trans_eq
  rw [← add_mul, ← mul_two, ← pow_succ, Nat.sub_add_cancel hd]

lemma cover (k : ℕ) (hk : 1 ≤ k) (S : Finset ℤ) (f g : ℤ → ℤ → ℝ)
    (hf : ∀ x ∈ S, f x 0 ≠ 0)
    (h : ∀ A : Finset ℤ, 0 ∈ A → A.card < k → ∀ u ∈ S,
     ∃ (J : Finset ℤ) (F : (ℤ → ℝ × ℝ) →ₗ[ℝ] ℝ), J.card ≤ k ∧ F (view f g A u) ≠ 0 ∧
      ∀ x ∈ S, F (view f g A x) ≠ 0 → ∃ a ∈ J, a ∉ A ∧ (f x a ≠ 0 ∨ g x a ≠ 0)) :
    ∃ T : Finset (Finset ℤ), T.card ≤ 2^(3*k)*k^k ∧
      ∀ x ∈ S, ∃ A ∈ T, A.card = k ∧ ∀ a ∈ A, f x a ≠ 0 ∨ g x a ≠ 0 := by
  have step : ∀ (d : ℕ) (A U : Finset ℤ), 0 ∈ A → A.card ≤ k → U ⊆ S →
      (∀ x ∈ U, ∀ a ∈ A, f x a ≠ 0 ∨ g x a ≠ 0) →
      3*(k-A.card) + dim (view f g A) U ≤ d →
      ∃ T : Finset (Finset ℤ), T.card ≤ 2^d*k^(k-A.card) ∧
        ∀ x ∈ U, ∃ B ∈ T, B.card = k ∧ ∀ a ∈ B, f x a ≠ 0 ∨ g x a ≠ 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro A U ha hac hu hit hd
      by_cases hfull : A.card = k
      · refine ⟨{A},?_,fun x hx => ⟨A,mem_singleton_self _,hfull,hit x hx⟩⟩
        simp only [card_singleton,hfull,Nat.sub_self,pow_zero,mul_one]
        exact Nat.one_le_pow _ _ (by omega)
      by_cases hne : U.Nonempty
      · obtain ⟨u,hu'⟩ := hne
        obtain ⟨J,F,hJ,hFu,hstep⟩ := h A ha (by omega) u (hu hu')
        let Z := U.filter fun x => F (view f g A x) = 0
        have hzu : Z ⊆ U := filter_subset _ _
        have hzlt : dim (view f g A) Z < dim (view f g A) U :=
          dim_drop _ _ F u hu' hFu
        obtain ⟨T₀,ht₀,hcover₀⟩ := ih (d-1) (by omega) A Z ha hac (hzu.trans hu)
          (fun x hx => hit x (hzu hx)) (by omega)
        let W := fun a => U.filter fun x => f x a ≠ 0 ∨ g x a ≠ 0
        have parts : ∀ a ∈ J \ A, ∃ T : Finset (Finset ℤ),
            T.card ≤ 2^(d-1)*k^(k-A.card-1) ∧
            ∀ x ∈ W a, ∃ B ∈ T, B.card = k ∧ ∀ b ∈ B, f x b ≠ 0 ∨ g x b ≠ 0 := by
          intro a ham
          have hna := (mem_sdiff.mp ham).2
          have hwu : W a ⊆ U := filter_subset _ _
          have hinc : dim (view f g (insert a A)) (W a) ≤ dim (view f g A) U + 2 := by
            apply dim_grow _ _ _ _ hwu a
            intro x b hb
            simp only [view,mem_insert,hb,false_or]
          have hcard : (insert a A).card = A.card+1 := card_insert_of_notMem hna
          have hw : ∀ x ∈ W a, ∀ b ∈ insert a A, f x b ≠ 0 ∨ g x b ≠ 0 := by
            intro x hx b hb
            rcases mem_insert.mp hb with rfl | hb'
            · exact (mem_filter.mp hx).2
            · exact hit x (hwu hx) b hb'
          obtain ⟨T,hT,hcov⟩ := ih (d-1) (by omega) (insert a A) (W a)
            (mem_insert_of_mem ha) (by omega) (hwu.trans hu) hw (by omega)
          rw [show k-(insert a A).card = k-A.card-1 by omega] at hT
          exact ⟨T,hT,hcov⟩
        choose! Y hY hcov using parts
        refine ⟨T₀ ∪ (J \ A).biUnion Y,
          tree_card k d (k-A.card) (by omega) (by omega) (J \ A)
            ((card_le_card sdiff_subset).trans hJ) T₀ Y ht₀ hY, ?_⟩
        intro x hx
        by_cases he : F (view f g A x) = 0
        · obtain ⟨B,hB,hk',hB'⟩ := hcover₀ x (mem_filter.mpr ⟨hx,he⟩)
          exact ⟨B,mem_union_left _ hB,hk',hB'⟩
        · obtain ⟨a,haj,hna,hxa⟩ := hstep x (hu hx) he
          have hja := mem_sdiff.mpr ⟨haj,hna⟩
          obtain ⟨B,hB,hk',hB'⟩ := hcov a hja x (mem_filter.mpr ⟨hx,hxa⟩)
          exact ⟨B,mem_union_right _ (mem_biUnion.mpr ⟨a,hja,hB⟩),hk',hB'⟩
      · exact ⟨∅, by simp, fun x hx => (hne ⟨x,hx⟩).elim⟩
  have hroot : ∀ x ∈ S, ∀ a ∈ ({0} : Finset ℤ), f x a ≠ 0 ∨ g x a ≠ 0 := by
    intro x hx a ha
    rw [mem_singleton.mp ha]
    exact Or.inl (hf x hx)
  obtain ⟨T,hT,hc⟩ := step (3*k) {0} S (mem_singleton_self _)
    (by simpa only [card_singleton] using hk) (Subset.refl _) hroot
    (by rw [card_singleton]; have := dim_root f g S; omega)
  refine ⟨T,hT.trans (Nat.mul_le_mul_left _ ?_),hc⟩
  exact Nat.pow_le_pow_right hk (Nat.sub_le _ _)

end
end GpTree


namespace GpMove
noncomputable section
open GpTree

def shift (P : Finset ℕ) (f : ℤ → ℝ) (z : ℤ) : ℝ := ∑ p ∈ P, f (z-(p:ℤ))

def cut (A : Finset ℤ) (f : ℤ → ℝ) : ℤ →₀ ℝ :=
  Finsupp.indicator A (fun a _ => f a)

lemma atCut {A : Finset ℤ} (f : ℤ → ℝ) {a : ℤ} (ha : a ∈ A) : cut A f a = f a :=
  Finsupp.indicator_of_mem ha (fun a _ => f a)

lemma cut_sub (A : Finset ℤ) (f : ℤ → ℝ) : (cut A f).support ⊆ A :=
  Finsupp.support_indicator_subset A (fun a _ => f a)

lemma zero_off {A : Finset ℤ} {X : ℤ →₀ ℝ} (h : X.support ⊆ A)
    {a : ℤ} (ha : a ∉ A) : X a = 0 := by
  by_contra he
  exact ha (h (Finsupp.mem_support_iff.mpr he))

lemma flip {A B : Finset ℤ} {X V : ℤ →₀ ℝ}
    (hx : X.support ⊆ B) (hv : V.support ⊆ A) (z : ℤ) :
    ∑ a ∈ A, X (z-a) * V a = ∑ b ∈ B, V (z-b) * X b := by
  calc
    _ = ∑ a ∈ A, ∑ b ∈ B, if b = z-a then X b * V a else 0 := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_ite_eq']
      split
      · rfl
      · rename_i hn
        rw [zero_off hx hn, zero_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      simp_rw [show ∀ a : ℤ, b = z-a ↔ a = z-b from fun a => by omega, sum_ite_eq']
      split
      · exact mul_comm ..
      · rename_i hn
        rw [zero_off hv hn, zero_mul]

lemma exchange (A : Finset ℤ) (P W : Finset ℕ)
    (X Y U V : ℤ →₀ ℝ) (hu : U.support ⊆ A) (hv : V.support ⊆ A)
    (hxy : ∀ z, shift W X z = shift P Y z) (z : ℤ) :
    shift P (fun t => ∑ a ∈ A, (X (t-a) * V a - Y (t-a) * U a)) z =
      ∑ b ∈ X.support, (shift P V (z-b) - shift W U (z-b)) * X b := by
  have aux (D : Finset ℕ) (G : ℤ →₀ ℝ) (hg : G.support ⊆ A) :
      ∑ a ∈ A, shift D X (z-a) * G a = ∑ b ∈ X.support, shift D G (z-b) * X b := by
    simp only [shift, sum_mul]
    rw [sum_comm, sum_comm (s := X.support)]
    refine sum_congr rfl fun p _ => ?_
    simp_rw [show ∀ a : ℤ, z-a-(p:ℤ) = z-(p:ℤ)-a from fun a => by omega]
    exact flip (Subset.refl X.support) hg _
  have ex : shift P (fun t => ∑ a ∈ A, (X (t-a) * V a - Y (t-a) * U a)) z =
      (∑ a ∈ A, shift P X (z-a) * V a) - ∑ a ∈ A, shift P Y (z-a) * U a := by
    unfold shift
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [show ∀ p : ℕ, z-(p:ℤ)-a = z-a-(p:ℤ) from fun p => by omega,
      sum_sub_distrib, sum_mul]
  rw [ex]
  simp_rw [← hxy, sub_mul, sum_sub_distrib]
  rw [aux _ V hv, aux _ U hu]

lemma lead {P : Finset ℕ} (hp : P.Nonempty) {H : ℤ → ℝ} {z : ℤ}
    (hb : ∃ d, ∀ t, H t ≠ 0 → d ≤ t)
    (hc : ∀ t < z, shift P H t = 0) :
    H (z-(P.min' hp:ℤ)) = shift P H z := by
  have at_first (r : ℤ) (h : ∀ t, H t ≠ 0 → r ≤ t) :
      shift P H (r+(P.min' hp:ℤ)) = H r := by
    unfold shift
    rw [sum_eq_single_of_mem _ (min'_mem P hp), add_sub_cancel_right]
    intro a ha hne
    by_contra hn
    have := h _ hn
    have := min'_le P a ha
    omega
  have early (t : ℤ) (ht : H t ≠ 0) : z-(P.min' hp:ℤ) ≤ t := by
    obtain ⟨m, hm, hl⟩ := Int.exists_least_of_bdd (P := fun t => H t ≠ 0) hb ⟨t,ht⟩
    by_contra hn
    have := hl t ht
    exact hm ((at_first m hl).symm.trans (hc _ (by omega)))
  simpa only [sub_add_cancel] using (at_first _ early).symm

lemma edge (A : Finset ℤ) (ha : 0 ∈ A) (P W : Finset ℕ) (hp : P.Nonempty)
    (X Y U V : ℤ →₀ ℝ) (hu : U.support ⊆ A) (hv : V.support ⊆ A)
    (hxy : ∀ z, shift W X z = shift P Y z)
    (x : ℤ) (hx : x ∈ X.support) (hl : ∀ b ∈ X.support, x ≤ b)
    (r : ℤ) (hr : ∀ t, shift P V t - shift W U t ≠ 0 → r ≤ t) :
    let j := r - (P.min' hp:ℤ)
    ∑ a ∈ A, (X (x+(j-a)) * V a - Y (x+(j-a)) * U a) =
      (shift P V r - shift W U r) * X x := by
  let H : ℤ → ℝ := fun t => ∑ a ∈ A, (X (t-a) * V a - Y (t-a) * U a)
  have hb : ∃ d, ∀ t, H t ≠ 0 → d ≤ t := by
    let B := X.support ∪ Y.support
    have hB : B.Nonempty := ⟨x,mem_union_left _ hx⟩
    have hA : A.Nonempty := ⟨0,ha⟩
    refine ⟨B.min' hB + A.min' hA,fun t ht => ?_⟩
    by_contra hn
    apply ht
    refine sum_eq_zero fun a ma => ?_
    have no : t-a ∉ B := by
      intro hm
      have := min'_le B _ hm
      have := min'_le A a ma
      omega
    rw [zero_off (show X.support ⊆ B from subset_union_left) no,
        zero_off (show Y.support ⊆ B from subset_union_right) no, zero_mul, zero_mul, sub_self]
  have hc (t : ℤ) (ht : t < x+r) : shift P H t = 0 := by
    rw [show shift P H t = _ from exchange A P W X Y U V hu hv hxy t]
    refine sum_eq_zero fun b mb => ?_
    apply mul_eq_zero_of_left
    by_contra hn
    have := hl b mb
    have := hr _ hn
    omega
  have h := lead hp hb hc
  rw [show shift P H (x+r) = _ from exchange A P W X Y U V hu hv hxy _,
    sum_eq_single_of_mem x hx, add_sub_cancel_left] at h
  · dsimp only
    simp_rw [show ∀ a, x+(r-(P.min' hp:ℤ)-a) = x+r-(P.min' hp:ℤ)-a from fun a => by omega]
    exact h
  · intro b mb ne
    apply mul_eq_zero_of_left
    by_contra hn
    have := hl b mb
    have := hr _ hn
    omega

def test (A : Finset ℤ) (U V : ℤ →₀ ℝ) (j : ℤ) (c : ℝ) :
    (ℤ → ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun w := (∑ a ∈ A, ((w (j-a)).1 * V a - (w (j-a)).2 * U a)) - c * (w 0).1
  map_add' f g := by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul, mul_add,
      sum_sub_distrib, sum_add_distrib]
    ring
  map_smul' t f := by
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      RingHom.id_apply, sum_sub_distrib, mul_sub, mul_sum, mul_assoc]
    ring

lemma test_value (A : Finset ℤ) (U V : ℤ →₀ ℝ) (j : ℤ) (c : ℝ)
    (w : ℤ → ℝ × ℝ) :
    test A U V j c w =
      (∑ a ∈ A, ((w (j-a)).1 * V a - (w (j-a)).2 * U a)) - c * (w 0).1 := rfl

lemma view_cut (A : Finset ℤ) (f g : ℤ → ℤ → ℝ) (x a : ℤ) :
    view f g A x a = (cut A (f x) a, cut A (g x) a) := by
  by_cases ha : a ∈ A
  · rw [atCut _ ha,atCut _ ha]
    simp [view,ha]
  · rw [zero_off (cut_sub A _) ha,zero_off (cut_sub A _) ha]
    simp [view,ha]

lemma pivot (A : Finset ℤ) (ha : 0 ∈ A) (f g : ℤ → ℤ → ℝ)
    (u j : ℤ) (hu : f u 0 ≠ 0) (c : ℝ) (hc : c ≠ 0) :
    test A (cut A (f u)) (cut A (g u)) j c (view f g A u) ≠ 0 := by
  rw [test_value]
  simp only [view_cut, sum_sub_distrib, flip (cut_sub A (f u)) (cut_sub A (g u)) j,
    sub_self, atCut _ ha, zero_sub, ne_eq, neg_eq_zero, mul_eq_zero, hc, hu, or_self, not_false_eq_true]

lemma separate (A : Finset ℤ) (ha : 0 ∈ A) (P W : Finset ℕ)
    (U V : ℤ →₀ ℝ) (hu : U.support ⊆ A) (hv : V.support ⊆ A)
    (h : ¬ ∀ z, shift W U z = shift P V z) :
    ∃ r, shift P V r - shift W U r ≠ 0 ∧
      ∀ t, shift P V t - shift W U t ≠ 0 → r ≤ t := by
  push Not at h
  obtain ⟨z,hz⟩ := h
  refine Int.exists_least_of_bdd (P := fun r => shift P V r - shift W U r ≠ 0)
    ?_ ⟨z, sub_ne_zero.mpr (Ne.symm hz)⟩
  have hA : A.Nonempty := ⟨0,ha⟩
  refine ⟨A.min' hA,fun t ht => ?_⟩
  by_contra hn
  have hn' (p : ℕ) : t-(p:ℤ) ∉ A := by
    intro hm
    have := min'_le A _ hm
    omega
  apply ht
  unfold shift
  rw [sum_eq_zero (fun p _ => zero_off hv (hn' p)),
      sum_eq_zero (fun p _ => zero_off hu (hn' p)), sub_self]

lemma step (k : ℕ) (S : Finset ℤ) (P W : Finset ℕ) (hp : P.Nonempty)
    (X Y : ℤ → ℤ →₀ ℝ)
    (hX : ∀ x ∈ S, x ∈ (X x).support)
    (hl : ∀ x ∈ S, ∀ b ∈ (X x).support, x ≤ b)
    (he : ∀ x ∈ S, ∀ z, shift W (X x) z = shift P (Y x) z)
    (hlarge : ∀ U V : ℤ →₀ ℝ, U ≠ 0 → (∀ z, shift W U z = shift P V z) →
      2*k < U.support.card + V.support.card)
    (A : Finset ℤ) (ha : 0 ∈ A) (hk : A.card < k) (u : ℤ) (hu : u ∈ S) :
    let f := fun (x a : ℤ) => X x (x+a)
    let g := fun (x a : ℤ) => Y x (x+a)
    ∃ (J : Finset ℤ) (F : (ℤ → ℝ × ℝ) →ₗ[ℝ] ℝ), J.card ≤ k ∧
      F (view f g A u) ≠ 0 ∧ ∀ x ∈ S, F (view f g A x) ≠ 0 →
        ∃ a ∈ J, a ∉ A ∧ (f x a ≠ 0 ∨ g x a ≠ 0) := by
  intro f g
  let U := cut A (f u)
  let V := cut A (g u)
  have hU : U.support ⊆ A := cut_sub _ _
  have hV : V.support ⊆ A := cut_sub _ _
  have h0 : f u 0 ≠ 0 := by
    simpa only [f, add_zero] using Finsupp.mem_support_iff.mp (hX u hu)
  have ne : U ≠ 0 := by
    intro hz
    apply h0
    rw [← atCut (f u) ha]
    exact congrArg (fun v : ℤ →₀ ℝ => v 0) hz
  obtain ⟨r,hr,hmin⟩ := separate A ha P W U V hU hV (by
    intro eq
    have := hlarge U V ne eq
    have := card_le_card hU
    have := card_le_card hV
    omega)
  let j := r-(P.min' hp:ℤ)
  let c := shift P V r - shift W U r
  refine ⟨A.image (fun a => j-a), test A U V j c,
    card_image_le.trans hk.le, pivot A ha f g u j h0 c hr, ?_⟩
  intro x hx bad
  by_contra hn
  have vis (a : ℤ) (ma : a ∈ A) : view f g A x (j-a) = (f x (j-a), g x (j-a)) := by
    by_cases mi : j-a ∈ A
    · simp [view,mi]
    have hz : ¬(f x (j-a) ≠ 0 ∨ g x (j-a) ≠ 0) :=
      fun h => hn ⟨j-a, mem_image.mpr ⟨a,ma,rfl⟩,mi,h⟩
    push Not at hz
    simp [view,mi,hz.1,hz.2]
  apply bad
  rw [test_value,sub_eq_zero]
  have eq := edge A ha P W hp (X x) (Y x) U V hU hV (he x hx)
    x (hX x hx) (hl x hx) r hmin
  have vx : (view f g A x 0).1 = X x x := by simp [view,ha,f]
  rw [vx]
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun a ma => ?_
  rw [vis a ma]
end
end GpMove

open Finset
open scoped Classical
namespace GpCount
lemma count (n k e y : ℕ) (S : Finset ℤ) (T : Finset (Finset ℤ)) (C : ℝ)
    (hk : e < k) (hk' : 2*(k:ℝ) ≤ Real.sqrt (Real.log n))
    (hy : 2 ≤ y) (hy' : 2*y < n) (hs : ∀ x ∈ S, 0 ≤ x ∧ x ≤ n)
    (ht : T.card ≤ 2^(3*k)*k^k)
    (hg : ∀ x ∈ S, ∃ A ∈ T, A.card = k ∧ ∃ E : Finset ℤ, E.card ≤ e ∧
      ∀ a ∈ A, a ∉ E → ∃ b : ℕ, x+a = (b:ℤ) ∧ 2*b < n ∧ (n-b).Prime)
    (sieve : ∀ D : Finset ℤ, D.Nonempty → (D.card:ℝ) ≤ Real.sqrt (Real.log n) →
      (∀ a ∈ D, |a| ≤ 2*(n:ℤ)) → ∀ y : ℕ, 2 ≤ y → ∀ T : Finset ℕ,
      (∀ x ∈ T, x ≤ n ∧ ∀ a ∈ D, ∀ p ∈ y.primesLE, ¬(p:ℤ) ∣ (x:ℤ) + a) →
      (T.card:ℝ) ≤ 4*n*(C*Real.log (Real.log n)/Real.log ((y:ℝ)+1))^D.card +
        (y:ℝ)^(16*D.card)) (hC : 0 < C) :
    (S.card:ℝ) ≤ (2:ℝ)^(3*k)*(k:ℝ)^k*2^k *
      (4*n*(C*Real.log (Real.log n)/Real.log ((y:ℝ)+1))^(k-e) +
       (y:ℝ)^(16*(k-e))) := by
  let R := 4*n*(C*Real.log (Real.log n)/Real.log ((y:ℝ)+1))^(k-e) +
       (y:ℝ)^(16*(k-e))
  have hlog : 0 ≤ Real.log (Real.log n) := by
    have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    exact Real.log_nonneg (Real.one_le_sqrt.mp (by linarith only [hk1,hk']))
  have hly : 0 ≤ Real.log ((y:ℝ)+1) := Real.log_nonneg (by simp)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let U := T.filter fun A => A.card = k
  let W := fun A : Finset ℤ => A.powerset.filter fun D => D.card = k-e
  let L := U.biUnion W
  have hL : L.card ≤ 2^(3*k)*k^k*2^k := by
    calc
      _ ≤ ∑ A ∈ U, (W A).card := card_biUnion_le
      _ ≤ ∑ _A ∈ U, 2^k := by
        refine sum_le_sum fun A ha => ?_
        apply le_trans (card_filter_le _ _)
        rw [card_powerset,(mem_filter.mp ha).2]
      _ = U.card * 2^k := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ht)
  let hit := fun x a : ℤ => ∃ b : ℕ, x+a = (b:ℤ) ∧ 2*b < n ∧ (n-b).Prime
  let B := fun D : Finset ℤ => S.filter fun x => ∀ a ∈ D, hit x a
  have hcover : S ⊆ L.biUnion B := by
    intro x hx
    obtain ⟨A,hA,hkA,E,hE,hgood⟩ := hg x hx
    have hbig : k-e ≤ (A \ E).card := by
      have haux : A.card ≤ (A \ E).card + E.card := card_le_card_sdiff_add_card
      omega
    obtain ⟨D,hD,hcard⟩ := exists_subset_card_eq hbig
    refine mem_biUnion.mpr ⟨D,?_,mem_filter.mpr ⟨hx,?_⟩⟩
    · exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨hA,hkA⟩,
        mem_filter.mpr ⟨mem_powerset.mpr (hD.trans sdiff_subset), hcard⟩⟩
    · intro a ha
      exact hgood a (mem_sdiff.mp (hD ha)).1 (mem_sdiff.mp (hD ha)).2
  have hleaf (D : Finset ℤ) (hd : D ∈ L) : ((B D).card:ℝ) ≤ R := by
    obtain ⟨_,_,hd'⟩ := mem_biUnion.mp hd
    have hcard : D.card = k-e := (mem_filter.mp hd').2
    by_cases hne : (B D).Nonempty
    · let F := D.image fun a : ℤ => a-(n:ℤ)
      have hF : F.card = k-e := by
        unfold F
        rw [card_image_of_injective _ (by
          intro a b he; exact sub_left_inj.mp he),hcard]
      have hFne : F.Nonempty := card_pos.mp (by omega)
      have hFsmall : (F.card:ℝ) ≤ Real.sqrt (Real.log n) := by
        apply le_trans _ hk'
        exact_mod_cast (show F.card ≤ 2*k by omega)
      have hFb : ∀ a ∈ F, |a| ≤ 2*(n:ℤ) := by
        obtain ⟨x,hx⟩ := hne
        obtain ⟨hxs,hgood⟩ := mem_filter.mp hx
        obtain ⟨hx0,hxn⟩ := hs x hxs
        intro a ha
        obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
        obtain ⟨b,he,hb,_⟩ := hgood u hu
        exact abs_le.mpr ⟨by omega,by omega⟩
      let X := (B D).image Int.toNat
      have hnat (x : ℤ) (hx : x ∈ B D) : (x.toNat:ℤ) = x :=
        Int.toNat_of_nonneg (hs x (mem_filter.mp hx).1).1
      have hX : X.card = (B D).card := by
        apply card_image_of_injOn
        intro x hx z hz he
        exact (hnat x hx).symm.trans ((congrArg (fun a : ℕ => (a:ℤ)) he).trans (hnat z hz))
      have havoid : ∀ x ∈ X, x ≤ n ∧ ∀ a ∈ F, ∀ p ∈ y.primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a := by
        intro x hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        obtain ⟨hzS,hgood⟩ := mem_filter.mp hz
        obtain ⟨hz0,hzn⟩ := hs z hzS
        refine ⟨by omega,?_⟩
        intro a ha p hp hdiv
        obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
        obtain ⟨b,he,hb,hprime⟩ := hgood u hu
        obtain ⟨hpy,hpp⟩ := Nat.mem_primesLE.mp hp
        have hpd : p ∣ n-b := by
          rw [← Int.natCast_dvd_natCast, Int.ofNat_sub (by omega : b ≤ n),
            show (n:ℤ)-b = -((z.toNat:ℤ)+(u-n)) by omega,Int.dvd_neg]
          exact hdiv
        have hle := (Nat.minFac_le_of_dvd hpp.two_le hpd).trans hpy
        rw [hprime.minFac_eq] at hle
        omega
      have hfin := sieve F hFne hFsmall hFb y hy X havoid
      rwa [hX,hF] at hfin
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
      exact hR
  have hc : (S.card:ℝ) ≤ ∑ D ∈ L, ((B D).card:ℝ) := by
    exact_mod_cast ((card_le_card hcover).trans card_biUnion_le)
  apply (hc.trans (sum_le_sum hleaf)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hR
end GpCount

namespace GpScale
open Filter

private lemma sieveCut (k n : ℕ) (hk : 0 < k) (hn : 0 < n)
    (hl : 64*(k:ℝ) ≤ Real.log n) :
    ∃ y : ℕ, 2 ≤ y ∧ 2*y < n ∧
      Real.log n ≤ 64*(k:ℝ)*Real.log ((y:ℝ)+1) ∧
      (y:ℝ)^(16*k) ≤ Real.sqrt n := by
  let b := 64*k
  let u := Real.exp (Real.log n / b)
  let y := ⌊u⌋₊
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hb : (0:ℝ) < b := by unfold b; positivity
  have hu : 0 < u := Real.exp_pos _
  have hu2 : 2 ≤ u := by
    have h := (one_le_div hb).mpr (by simpa [b] using hl)
    exact (by linarith : 2 ≤ Real.log n / b + 1).trans (Real.add_one_le_exp _)
  have hy : 2 ≤ y := (Nat.le_floor_iff hu.le).mpr (by simpa using hu2)
  have powu : u^b = n := by
    unfold u
    rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hb.ne',Real.exp_log hp]
  have ly := pow_le_pow_left₀ (Nat.cast_nonneg y) (Nat.floor_le hu.le : (y:ℝ) ≤ u) b
  have uy := pow_le_pow_left₀ hu.le (Nat.lt_floor_add_one u).le b
  rw [powu] at ly uy
  refine ⟨y,hy,?_,?_,?_⟩
  · have hyb : y^b ≤ n := by exact_mod_cast ly
    have hy3 : 2*y < y^3 := by
      rw [pow_succ]
      exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by omega)
    exact hy3.trans_le ((Nat.pow_le_pow_right (by omega) (by unfold b; omega : 3 ≤ b)).trans hyb)
  · simpa only [Real.log_pow,y,b,Nat.cast_mul,Nat.cast_ofNat] using Real.log_le_log hp uy
  · apply (Real.le_sqrt (by positivity) hp.le).mpr
    rw [← pow_mul]
    have hy1 : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
    exact (pow_le_pow_right₀ hy1 (by unfold b; omega : 16*k*2 ≤ b)).trans ly

private lemma mainFactor (B A u : ℝ) (k e : ℕ)
    (hb : 0 < B) (ha : 0 ≤ A) (hba : 4 * B * A ≤ 1)
    (hk : 16 ≤ (k:ℝ)) (hu : 8*u ≤ k)
    (he : (e:ℝ) ≤ u) (hel : (e:ℝ)*Real.log B ≤ u) :
    B^k * A^(k-e) * Real.exp u ≤ 1/8 := by
  have ek : e ≤ k := by exact_mod_cast (show (e:ℝ) ≤ k by linarith)
  have hsmall : B * A ≤ Real.exp (-1) := by
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_three] :
      Real.exp 1 ≤ 4) (mul_nonneg hb.le ha)).trans (by linarith)
  calc
    _ = B^e * (B*A)^(k-e) * Real.exp u := by
      rw [mul_pow,← mul_assoc,← pow_add,Nat.add_sub_of_le ek]
    _ ≤ B^e * (Real.exp (-1))^(k-e) * Real.exp u := by
      gcongr
    _ = Real.exp ((e:ℝ)*Real.log B + ((k-e:ℕ):ℝ)*(-1) + u) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hb]
    _ ≤ Real.exp (-8) := by
      rw [Real.exp_le_exp,Nat.cast_sub ek]
      linarith
    _ ≤ _ := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 8])

private lemma errFactor (B u : ℝ) (n k : ℕ) (hn : (0:ℝ) < n)
    (hb : 0 < B) (hs : (k:ℝ)*Real.log B + u + 1 ≤ Real.log n/2) :
    2 * (B^k * Real.exp u) ≤ Real.sqrt n := by
  calc
    _ ≤ Real.exp 1 * (B^k * Real.exp u) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (by positivity)
    _ = Real.exp ((k:ℝ)*Real.log B + u + 1) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_log hb,mul_comm]
    _ ≤ Real.exp (Real.log n/2) := Real.exp_le_exp.mpr hs
    _ = _ := by rw [Real.exp_half,Real.exp_log hn]

private lemma combine (n k e y : ℕ) (A u : ℝ) (hn : (0:ℝ) < n)
    (hy : 2 ≤ y) (hyE : (y:ℝ)^(16*k) ≤ Real.sqrt n)
    (ha : 0 ≤ A) (hba : 4 * (16*(k:ℝ)) * A ≤ 1)
    (hk : 16 ≤ (k:ℝ)) (hu : 8*u ≤ k)
    (he : (e:ℝ) ≤ u) (hel : (e:ℝ)*Real.log (16*k) ≤ u)
    (hs : (k:ℝ)*Real.log (16*k) + u + 1 ≤ Real.log n/2) :
    (2:ℝ)^(3*k)*(k:ℝ)^k*2^k *
      (4*n*A^(k-e)+(y:ℝ)^(16*(k-e))) * Real.exp u ≤ n := by
  let B := 16*(k:ℝ)
  have hb : 0 < B := by unfold B; linarith
  have eq : (2:ℝ)^(3*k)*(k:ℝ)^k*2^k = B^k := by
    rw [pow_mul,← mul_pow,← mul_pow]
    unfold B
    congr 1
    ring
  have m := mainFactor B A u k e hb ha hba hk hu he hel
  have z := errFactor B u n k hn hb hs
  have small : (y:ℝ)^(16*(k-e)) ≤ Real.sqrt n :=
    (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ y by omega) : (1:ℝ) ≤ y)
      (by omega : 16*(k-e) ≤ 16*k)).trans hyE
  have em : B^k * Real.exp u * (y:ℝ)^(16*(k-e)) ≤ (n:ℝ)/2 := by
    have h := mul_le_mul z small (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hn.le] at h
    linarith only [h]
  rw [eq]
  linarith only [em,mul_le_mul_of_nonneg_left m hn.le]

private lemma scaleProps (C α L : ℝ) (hC : 0 < C) (hα : 0 < α)
    (ha : α ≤ 1/64) (hc : 4096*C*α ≤ 1)
    (hL : 0 < L) (hU : 1 ≤ Real.log L)
    (hH : 64/α ≤ Real.sqrt (L / Real.log L)) :
    let H := Real.sqrt (L / Real.log L)
    let k := ⌊α*H⌋₊
    let u := α/16 * H
    16 ≤ (k:ℝ) ∧ 8*u ≤ k ∧ 2*(k:ℝ) ≤ Real.sqrt L ∧ 64*(k:ℝ) ≤ L ∧
      4096*C*(k:ℝ)^2 * Real.log L ≤ L ∧
      (k:ℝ)*Real.log (16*k) + u + 1 ≤ L/2 := by
  intro H k u
  have U : 0 < Real.log L := zero_lt_one.trans_le hU
  have H0 : 0 ≤ H := Real.sqrt_nonneg _
  have Hsq : H^2 * Real.log L = L := by
    unfold H
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ U.ne']
  have Hbig : 64 ≤ α*H := by
    rw [mul_comm]
    exact (div_le_iff₀ hα).mp hH
  have H64 : 64 ≤ H := Hbig.trans (mul_le_of_le_one_left H0 (by linarith))
  have kmax : (k:ℝ) ≤ α*H := Nat.floor_le (by positivity)
  have kmin : α*H < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have k16 : 16 ≤ (k:ℝ) := by linarith only [kmin,Hbig]
  have kH : 2*(k:ℝ) ≤ H := by nlinarith only [kmax,ha,H0]
  have hu : 8*u ≤ k := by unfold u; linarith only [kmin,k16]
  have kU : 64*(k:ℝ)*Real.log L ≤ L := by
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [kH,H64,H0] : 64*(k:ℝ) ≤ H^2) U.le).trans_eq Hsq
  have kL : 64*(k:ℝ) ≤ L :=
    (le_mul_of_one_le_right (by positivity) hU).trans kU
  refine ⟨k16,hu,kH.trans ?_,kL,?_,?_⟩
  · exact Real.sqrt_le_sqrt (div_le_self hL.le hU)
  · have ksq := pow_le_pow_left₀ (Nat.cast_nonneg k) kmax 2
    have a2 : 4096*C*α^2 ≤ 1 := by
      have z := mul_le_mul_of_nonneg_right hc hα.le
      linarith only [z,ha]
    calc
      _ ≤ 4096*C*(α*H)^2 * Real.log L := by gcongr
      _ = (4096*C*α^2)*(H^2*Real.log L) := by ring
      _ ≤ _ := by rw [Hsq]; exact mul_le_of_le_one_left hL.le a2
  · have kp : (0:ℝ) < k := by linarith
    have logb := Real.log_le_log (by positivity : 0 < 16*(k:ℝ)) (by linarith : 16*(k:ℝ) ≤ L)
    have le := mul_le_mul_of_nonneg_left logb kp.le
    linarith only [le,kU,hu,kL,k16]

lemma estimate (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n →
    let L := Real.log n
    let H := Real.sqrt (L / Real.log L)
    0 < Real.log L ∧ ∃ k e y : ℕ, e < k ∧ 2*(k:ℝ) ≤ Real.sqrt L ∧
    2 ≤ y ∧ 2*y < n ∧ (∀ b : ℕ, (b:ℝ) * Real.log L ≤ c*H → b ≤ e) ∧
    (2:ℝ)^(3*k)*(k:ℝ)^k*2^k *
      (4*n*(C*Real.log L/Real.log ((y:ℝ)+1))^(k-e) +
       (y:ℝ)^(16*(k-e))) * Real.exp (c*H) ≤ n := by
  let α := min (1/64:ℝ) (1/(4096*C))
  have hα : 0 < α := by unfold α; positivity
  have ha : α ≤ 1/64 := min_le_left _ _
  have hc : 4096*C*α ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4096*C)).mp (min_le_right _ _)
  let T := 64/α
  have hT : 0 < T := by unfold T; positivity
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim2 := Real.tendsto_log_atTop.comp lim
  have sm := Real.isLittleO_log_id_atTop.bound (by positivity : 0 < 1/T^2)
  refine ⟨α/16,by positivity,?_⟩
  apply eventually_atTop.mp
  filter_upwards [lim.eventually_ge_atTop 1, lim2.eventually_ge_atTop 1,
      lim.eventually sm] with n hL hU hsm
  intro hn L H
  change 1 ≤ L at hL
  change 1 ≤ Real.log L at hU
  have lpos : 0 < L := zero_lt_one.trans_le hL
  have upos : 0 < Real.log L := zero_lt_one.trans_le hU
  have hsmall : Real.log L ≤ 1/T^2 * L := by
    change ‖Real.log L‖ ≤ 1/T^2 * ‖L‖ at hsm
    simpa only [Real.norm_eq_abs,abs_of_pos lpos,abs_of_pos upos] using hsm
  have hH : T ≤ H := by
    apply (Real.le_sqrt hT.le (div_nonneg lpos.le upos.le)).mpr
    rw [le_div_iff₀ upos]
    calc
      _ ≤ T^2*(1/T^2*L) := mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
      _ = L := by field_simp
  let k := ⌊α*H⌋₊
  let u := α/16 * H
  let e := ⌊u / Real.log L⌋₊
  obtain ⟨hk,hu,hk2,hkl,hprod,err⟩ := scaleProps C α L hC hα ha hc lpos hU hH
  change 16 ≤ (k:ℝ) at hk
  change 8*u ≤ (k:ℝ) at hu
  have kp : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  have ue : 0 ≤ u := by unfold u H; positivity
  have eu : (e:ℝ) * Real.log L ≤ u :=
    (le_div_iff₀ upos).mp (Nat.floor_le (div_nonneg ue upos.le))
  have ele : (e:ℝ) ≤ u := (le_mul_of_one_le_right (Nat.cast_nonneg _) hU).trans eu
  have ek : e < k := by exact_mod_cast (show (e:ℝ) < k by linarith only [ele,hu,hk])
  obtain ⟨y,hy,hyn,hlog,hyerr⟩ := sieveCut k n kp (by omega) hkl
  refine ⟨upos,k,e,y,ek,hk2,hy,hyn,?_,?_⟩
  · intro b hb
    exact Nat.le_floor ((le_div_iff₀ upos).mpr hb)
  · have yp : 0 < Real.log ((y:ℝ)+1) :=
      Real.log_pos (lt_add_of_pos_left _ (by exact_mod_cast (show 0 < y by omega)))
    have kr : 0 < (k:ℝ) := by exact_mod_cast kp
    have logb : Real.log (16*(k:ℝ)) ≤ Real.log L := by
      apply Real.log_le_log (by positivity)
      change 64*(k:ℝ) ≤ L at hkl
      linarith
    refine combine n k e y _ u (by exact_mod_cast (show 0 < n by omega)) hy hyerr
      (div_nonneg (mul_nonneg hC.le upos.le) yp.le) ?_ hk hu ele
      ((mul_le_mul_of_nonneg_left logb (Nat.cast_nonneg e)).trans eu) err
    rw [← mul_div_assoc,div_le_iff₀ yp,one_mul]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 64*(k:ℝ))
    exact le_trans (le_of_eq (by ring :
      64*(k:ℝ)*(4*(16*(k:ℝ))*(C*Real.log L)) = 4096*C*(k:ℝ)^2*Real.log L))
      (hprod.trans hlog)

end GpScale

theorem Conjectures.TriangleLogSaving.Gp03 : (open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let B := I.filter fun x => (n-x).Prime
let R := B.filter fun x => n < x.minFac^3
let liftZ := fun C : Finset ℕ => C.image (fun i => (i:ℤ))
let mul := fun (C : Finset ℕ) (f : ℤ →₀ ℝ) (z : ℤ) => ∑ j ∈ C, f (z-(j:ℤ))
∀ C D : Finset ℕ, C.Nonempty → D.Nonempty → C ⊆ R → D ⊆ R → Disjoint C D →
∀ P W : Finset ℕ, P.Nonempty → W.Nonempty →
 (∀ X Y : ℤ →₀ ℝ, X ≠ 0 → (∀ z : ℤ, mul W X z = mul P Y z) →
   Real.sqrt L < X.support.card + (Y.support.card:ℝ)) →
let H := Real.sqrt (L / Real.log L)
let S := (liftZ C).filter fun x => ∃ X Y : ℤ →₀ ℝ, X.support ⊆ liftZ C ∧
 x ∈ X.support ∧ (∀ y ∈ X.support, x ≤ y) ∧
 ((Y.support \ liftZ D).card:ℝ) * Real.log L ≤ c*H ∧
 ∀ z : ℤ, mul W X z = mul P Y z
(S.card:ℝ)*Real.exp (c*H) ≤ n) := by
  obtain ⟨K,hK,N,hN⟩ := SiftGU.tupleSieve
  obtain ⟨c,hc,M,hM⟩ := GpScale.estimate K hK
  refine ⟨c,hc,max N M,?_⟩
  intro n hn hn' _ L I B R liftZ mul C D _ _ hC hD _ P W hp _ hbig H S
  obtain ⟨_,k,e,y,hk,hk',hy,hy',hex,hest⟩ :=
    hM n (le_trans (le_max_right _ _) hn) hn'
  have pick (x : ℤ) (hx : x ∈ S) :
      ∃ X Y : ℤ →₀ ℝ, X.support ⊆ liftZ C ∧ x ∈ X.support ∧
        (∀ b ∈ X.support, x ≤ b) ∧
        ((Y.support \ liftZ D).card:ℝ)*Real.log L ≤ c*H ∧
        ∀ z, GpMove.shift W X z = GpMove.shift P Y z :=
    (mem_filter.mp hx).2
  choose! X Y hsub hX hl hb he using pick
  have bound (U V : ℤ →₀ ℝ) (hu : U ≠ 0)
      (h : ∀ z, GpMove.shift W U z = GpMove.shift P V z) :
      2*k < U.support.card + V.support.card := by
    exact_mod_cast lt_of_le_of_lt hk' (hbig U V hu h)
  let f := fun (x a : ℤ) => X x (x+a)
  let g := fun (x a : ℤ) => Y x (x+a)
  have hf (x : ℤ) (hx : x ∈ S) : f x 0 ≠ 0 := by
    simpa only [f, add_zero] using Finsupp.mem_support_iff.mp (hX x hx)
  obtain ⟨T,ht,hit⟩ := GpTree.cover k (by omega) S f g hf
    (GpMove.step k S P W hp X Y hX hl he bound)
  have inside (i : ℕ) (hi : i ∈ R) : 2*i < n ∧ (n-i).Prime :=
    ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2.2,
     (mem_filter.mp (mem_filter.mp hi).1).2⟩
  have lm (A : Finset ℕ) (x : ℤ) : x ∈ liftZ A ↔ ∃ i ∈ A, (i:ℤ) = x := by
    simp [liftZ]
  have mono (A : Finset ℕ) (hA : A ⊆ R) : liftZ A ⊆ liftZ R := by
    intro x hx
    obtain ⟨b,mb,hb'⟩ := (lm A _).mp hx
    exact (lm R _).mpr ⟨b,hA mb,hb'⟩
  have hs (x : ℤ) (hx : x ∈ S) : 0 ≤ x ∧ x ≤ n := by
    obtain ⟨b,hb',rfl⟩ := (lm C _).mp ((mem_filter.mp hx).1)
    have := (inside b (hC hb')).1
    omega
  refine le_trans (mul_le_mul_of_nonneg_right
    (GpCount.count n k e y S T K hk hk' hy hy' hs ht ?_
      (hN n (le_trans (le_max_left _ _) hn)) hK) (Real.exp_pos _).le) hest
  intro x hx
  obtain ⟨A,hA,ha,hpos⟩ := hit x hx
  let E := ((Y x).support \ liftZ D).image (fun b => b-x)
  have hE : E.card ≤ e := card_image_le.trans (hex _ (hb x hx))
  refine ⟨A,hA,ha,E,hE,?_⟩
  intro a ma good
  have hm : x+a ∈ liftZ R := by
    rcases hpos a ma with h | h
    · exact mono C hC (hsub x hx (Finsupp.mem_support_iff.mpr h))
    · apply mono D hD
      by_contra hnz
      exact good (mem_image.mpr ⟨x+a,
        mem_sdiff.mpr ⟨Finsupp.mem_support_iff.mpr h,hnz⟩,by omega⟩)
  obtain ⟨b,mb,hb'⟩ := (lm R _).mp hm
  exact ⟨b,hb'.symm,inside b mb⟩
