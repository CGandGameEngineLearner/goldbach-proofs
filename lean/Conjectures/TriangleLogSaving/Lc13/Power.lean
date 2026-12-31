import Conjectures.TriangleLogSaving.Lc13.Lift
import Conjectures.TriangleLogSaving.Lc13.AlgebraP

namespace LeafD
open Finset

theorem baseTest (m : ℕ) : Test m m := by
  let f (i : Fin m) (T : Finset (Fin m)) : ℝ := if i ∈ T then 1 else 0
  obtain ⟨hb,hz,ho⟩ := detect f (by intro i T; by_cases hi : i ∈ T <;> simp [f, hi])
    (by simp [f])
  have hp := rep_flip (rep_prod univ 1 (fun i T => 1 - f i T)
    (fun i _ => rep_flip (rep_x i)))
  refine test_iff.mpr ⟨_, ?_, hb, hz, fun i => ho _ ⟨i, by simp [f]⟩⟩
  simpa only [card_univ, Fintype.card_fin, one_mul] using hp

private theorem testMul {m n d k : ℕ} (h : Test m d) (h' : Test n k) :
    Test (m*n) (d*k) := by
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  let x (i : Fin m) (j : Fin n) (T : Finset (Fin (m*n))) : ℝ :=
    if e (i,j) ∈ T then 1 else 0
  obtain ⟨b,hb,bb,zb,ob⟩ := h'
  let W (i : Fin m) (T : Finset (Fin (m*n))) := univ.filter fun j => e (i,j) ∈ T
  let g (i : Fin m) (T : Finset (Fin (m*n))) := ∑ U ∈ (W i T).powerset, b U
  have hg (i) : Rep k (g i) := by
    have hp := rep_subst b hb (x i) (fun j => rep_x (e (i,j)))
    rw [one_mul] at hp
    convert hp using 1
    funext T
    unfold g
    rw [← sum_subset (subset_univ ((W i T).powerset)) (f := fun U => b U * ∏ j ∈ U, x i j T)
      (by
        intro U _ hu
        rw [mem_powerset] at hu
        obtain ⟨j,hj,he⟩ := not_subset.mp hu
        rw [prod_eq_zero hj (show x i j T = 0 by simpa [x, W] using he), mul_zero])]
    refine sum_congr rfl fun U hu => ?_
    rw [prod_eq_one (f := fun j => x i j T) fun j hj =>
      ite_eq_left (mem_filter.mp ((mem_powerset.mp hu) hj)).2, mul_one]
  obtain ⟨F,hF,bF,zF,oF⟩ := eval_comp rep_subst h g hg (fun i T => bb (W i T))
    (fun i => by unfold g; rw [show W i ∅ = ∅ by simp [W]]; exact zb)
  rw [Nat.mul_comm k d] at hF
  refine test_iff.mpr ⟨F, hF, bF, zF, ?_⟩
  intro t
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective t
  apply oF
  refine ⟨i, ?_, ?_⟩
  · dsimp only [g]
    rw [show W i {e (i,j)} = {j} by ext; simp [W, e.injective.eq_iff]]
    exact ob j
  · intro y hy
    by_contra hne
    unfold g at hy
    rw [show W y {e (i,j)} = ∅ by ext; simp [W, e.injective.eq_iff, hne]] at hy
    exact zero_ne_one (zb.symm.trans hy)

theorem testPow {m d : ℕ} (h : Test m d) (j : ℕ) : Test (m^j) (d^j) := by
  induction j with
  | zero => simpa using baseTest 1
  | succ j ih => rw [pow_succ, pow_succ]; exact testMul ih h

private theorem masked {m d : ℕ} (h : Test m d) {ι : Type} [Fintype ι]
    (e : ι ↪ Fin m) (P : ι → Prop) :
    ∃ g : Finset ι → ℝ, Rep d g ∧ binaryV g ∧ g ∅ = 0 ∧
      ∀ T, (∃! i, i ∈ T ∧ P i) → g T = 1 := by
  classical
  let f (j : Fin m) (T : Finset ι) : ℝ := if ∃ i ∈ T, P i ∧ e i = j then 1 else 0
  have hf (j) : Rep 1 (f j) := by
    by_cases hj : ∃ i, P i ∧ e i = j
    · obtain ⟨i,hi,rfl⟩ := hj
      simpa [f, e.injective.eq_iff, hi] using rep_x i
    · have hz (T : Finset ι) : f j T = 0 := by
        unfold f
        split
        · next hh =>
            obtain ⟨i,_,hi⟩ := hh
            exact (hj ⟨i,hi⟩).elim
        · rfl
      exact ⟨fun _ => 0, by simp, by simp [hz]⟩
  obtain ⟨g,hg,bg,zg,og⟩ := eval_comp rep_subst h f hf
    (by intro j T; unfold f; split <;> simp) (by simp [f])
  rw [one_mul] at hg
  refine ⟨g,hg,bg,zg,?_⟩
  rintro T ⟨i,⟨hi,pi⟩,hu⟩
  apply og
  refine ⟨e i, by simp [f, e.injective.eq_iff, hi, pi], ?_⟩
  intro j hj
  simp [f] at hj
  obtain ⟨y,hy,py,rfl⟩ := hj
  exact congrArg e (hu y ⟨hy,py⟩)

theorem pairs {m d : ℕ} (h : Test m d) (ι : Type) [Fintype ι]
    (r : ℕ) (hm : Fintype.card ι ≤ m) (hr : Fintype.card ι ≤ 2^r) :
    ∃ f : Finset ι → ℝ, Rep (d*(r+1)) f ∧ binaryV f ∧ f ∅ = 0 ∧
      ∀ T : Finset ι, T.Nonempty → T.card ≤ 2 → f T = 1 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin m) by simpa using hm)
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin r → Bool) by simpa [Fintype.card_fun] using hr)
  let P : Option (Fin r) → ι → Prop
    | none => fun _ => True
    | some j => fun i => c i j = true
  choose g hg bg zg og using fun j => masked h e (P j)
  obtain ⟨bb,zz,oo⟩ := detect g bg zg
  have hp := rep_flip (rep_prod univ d (fun j T => 1 - g j T) (fun j _ => rep_flip (hg j)))
  rw [card_univ, Fintype.card_option, Fintype.card_fin] at hp
  refine ⟨_, hp, bb, zz, ?_⟩
  intro T hn ht
  apply oo
  have hpos := card_pos.mpr hn
  rcases (show T.card = 1 ∨ T.card = 2 by omega) with h1|h2
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h1
    exact ⟨none, og none _ ⟨i, by simp [P], by simp [P]⟩⟩
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (c.injective.ne hxy)
  refine ⟨some j, og _ _ ?_⟩
  cases hx : c x j <;> cases hy : c y j <;> simp [hx,hy] at hj
  · exact ⟨y, by simp [P,hy], by rintro z ⟨hz,hz'⟩; rcases mem_insert.mp hz with rfl|hz <;> simp_all [P]⟩
  · exact ⟨x, by simp [P,hx], by rintro z ⟨hz,hz'⟩; rcases mem_insert.mp hz with rfl|hz <;> simp_all [P]⟩

end LeafD
