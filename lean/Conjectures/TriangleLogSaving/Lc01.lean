import Mathlib

namespace LC1356

private theorem lone {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (U : Matrix I J ℝ) (V : Matrix J I ℝ) (b : J → ℝ)
    (hU : ∀ i t, 0 ≤ U i t)
    (hV : ∀ t i, V t i = 0 ∨ V t i = b t)
    (eq : V * U = 1) (t : J) :
    ∃ i, V t i ≠ 0 ∧ ∀ u, u ≠ t → V u i = 0 := by
  have diag : ∑ i, V t i * U i t = 1 := by rw [← Matrix.mul_apply, eq, Matrix.one_apply_eq]
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (diag.trans_ne one_ne_zero)
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hi
  refine ⟨i,h₁,?_⟩
  intro u hu
  have off : ∑ j, V u j * U j t = 0 := by rw [← Matrix.mul_apply, eq, Matrix.one_apply_ne hu]
  rcases le_total 0 (b u) with h | h
  · have nonneg (j : I) : 0 ≤ V u j * U j t := by
      apply mul_nonneg _ (hU _ _)
      rcases hV u j with e | e
      · rw [e]
      · rwa [e]
    exact (mul_eq_zero.mp (congrFun ((Fintype.sum_eq_zero_iff_of_nonneg nonneg).mp off) i)).resolve_right h₂
  · have nonneg (j : I) : 0 ≤ -(V u j * U j t) := by
      apply neg_nonneg.mpr
      apply mul_nonpos_of_nonpos_of_nonneg _ (hU _ _)
      rcases hV u j with e | e
      · rw [e]
      · rwa [e]
    have off' : ∑ j, -(V u j * U j t) = 0 := by rw [Finset.sum_neg_distrib, off, neg_zero]
    exact (mul_eq_zero.mp (neg_eq_zero.mp
      (congrFun ((Fintype.sum_eq_zero_iff_of_nonneg nonneg).mp off') i))).resolve_right h₂

set_option maxHeartbeats 800000 in
theorem lower {l : ℕ} (P : Finset ℕ) (hP : 2 ≤ P.card)
    (a : Finset (Fin l) → ℝ) (X Y : ℕ → Finset (Fin l)) :
    let f := fun T : Finset (Fin l) => ∑ U ∈ T.powerset, a U
    let S := Finset.univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0
    (∀ i : P, ∀ j : P, f (X i ∩ Y j) = if i = j then 1 else 0) →
    (∀ j : P, f (X 0 ∩ Y j) = 0) →
    P.card ≤ S.card ∧ ((∀ T, f T = 0 ∨ f T = 1) → P.card < S.card) := by
  classical
  intro f S data zero
  have eval (T : Finset (Fin l)) :
      f T = a ∅ + ∑ t : S, if t.val ⊆ T then a t.val else 0 := by
    have he : ∅ ∉ S := by simp [S]
    let g (t : Finset (Fin l)) := if t ⊆ T then a t else 0
    calc
      _ = ∑ t ∈ T.powerset, g t := Finset.sum_congr rfl fun t ht =>
        (ite_eq_left (Finset.mem_powerset.mp ht)).symm
      _ = ∑ t ∈ Finset.univ, g t := by
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro t _ ht
        exact ite_eq_right (mt Finset.mem_powerset.mpr ht)
      _ = ∑ t ∈ insert ∅ S, g t := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro t _ ht
        simp only [Finset.mem_insert, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        unfold g
        split_ifs with h
        · by_contra hn; exact ht (Or.inr ⟨fun e => ht (Or.inl e),hn⟩)
        · rfl
      _ = _ := by
        rw [Finset.sum_insert he, ← Finset.sum_finset_coe]
        simp only [g, Finset.empty_subset, ↓reduceIte]
        rfl
  let b (t : S) := if t.val ⊆ X 0 then -(a t.val) else a t.val
  let U : Matrix P S ℝ := Matrix.of fun i t =>
    if (t.val ⊆ X i ↔ t.val ⊆ X 0) then 0 else 1
  let V : Matrix S P ℝ := Matrix.of fun t j => if t.val ⊆ Y j then b t else 0
  have eq : U * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← data i j, ← sub_zero (f _), ← zero j,
      eval,eval,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [U,V,b,Matrix.of_apply,Finset.subset_inter_iff]
    by_cases h : t.val ⊆ X i <;> by_cases k : t.val ⊆ X 0 <;> by_cases hj : t.val ⊆ Y j <;>
      simp [h,k,hj]
  have hr := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  rw [eq, Matrix.rank_one, Fintype.card_coe, Fintype.card_coe] at hr
  refine ⟨hr,?_⟩
  intro full
  by_contra! less
  have hcard : Fintype.card P = Fintype.card S := by
    rw [Fintype.card_coe, Fintype.card_coe]; exact le_antisymm hr less
  have rev := (Matrix.mul_eq_one_comm_of_card_eq P S ℝ hcard).mp eq
  have coef (t : S) : (a ∅ = 0 ∧ a t.val = 1) ∨ (a ∅ = 1 ∧ a t.val = -1) := by
    have hU (i : P) (t : S) : 0 ≤ U i t := by simp only [U, Matrix.of_apply]; split <;> norm_num
    have hV (t : S) (i : P) : V t i = 0 ∨ V t i = b t := by
      simp only [V, Matrix.of_apply]; split <;> simp
    obtain ⟨i,_,hi⟩ := lone U V b hU hV rev t
    have key (z : ℕ) : f (X z ∩ Y i) =
        a ∅ + if t.val ⊆ X z ∩ Y i then a t.val else 0 := by
      rw [eval,Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
      intro u _ hu
      have ha : a u.val ≠ 0 := (Finset.mem_filter.mp u.property).2.2
      refine ite_eq_right ?_
      intro he
      have e := hi u hu
      simp only [V,Matrix.of_apply,ite_eq_left ((Finset.subset_inter_iff.mp he).2)] at e
      unfold b at e
      split at e
      · exact ha (neg_eq_zero.mp e)
      · exact ha e
    have e1 := data i i
    have e0 := zero i
    rw [key,ite_eq_left (rfl : i = i)] at e1
    rw [key] at e0
    split at e1 <;> split at e0 <;> grind
  have hf := full Finset.univ
  rw [eval] at hf
  simp only [Finset.subset_univ, ↓reduceIte] at hf
  have hs : 2 ≤ (Fintype.card S : ℝ) := by exact_mod_cast (show 2 ≤ Fintype.card S by simpa using hP.trans hr)
  by_cases h : a ∅ = 0
  · have ha (t : S) : a t.val = 1 := by have := coef t; grind
    simp only [ha,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hf
    rcases hf with hv | hv <;> linarith
  · have ha (t : S) : a t.val = -1 := ((coef t).resolve_left fun x => h x.1).2
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have h1 := ((coef ⟨u,hu⟩).resolve_left fun x => h x.1).1
    simp only [ha,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hf
    rcases hf with hv | hv <;> linarith

end LC1356

namespace LC1356

theorem upper (P : Finset ℕ) (hP : 2 ≤ P.card) (hz : 0 ∉ P) (full : Bool) :
    ∃ (l : ℕ) (a : Finset (Fin l) → ℝ) (X : ℕ → Finset (Fin l)),
      let f := fun T : Finset (Fin l) => ∑ U ∈ T.powerset, a U
      (full = true → ∀ T, f T = 0 ∨ f T = 1) ∧
      (∀ i : P, ∀ j : P, f (X i ∩ X j) = if i = j then 1 else 0) ∧
      (∀ j : P, f (X 0 ∩ X j) = 0) ∧
      (Finset.univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card ≤ P.card + (if full then 1 else 0) := by
  classical
  let n := Fintype.card P
  have hn : n = P.card := Fintype.card_coe _
  let e : P ≃ Fin n := Fintype.equivFin P
  let D : Finset (Fin n) := Finset.univ
  let E (i : P) := D.erase (e i)
  let A := Finset.univ.image E
  have mem (i : P) : E i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have ns (i : P) : ¬D ⊆ E i :=
    fun h => Finset.notMem_erase _ _ (h (Finset.mem_univ (e i)))
  have nd : D ∉ A := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact ns i hi.ge
  have top {T S : Finset (Fin n)} (ht : T ≠ D) (hs : S ∈ A) (sub : S ⊆ T) : S = T := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    have hlt := Finset.card_lt_card (show T ⊂ D from
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T,ht⟩)
    have hcard : (E i).card = D.card - 1 := Finset.card_erase_of_mem (Finset.mem_univ (e i))
    exact Finset.eq_of_subset_of_card_le sub (by omega)
  let a (U : Finset (Fin n)) : ℝ := if U ∈ A then 1 else if U = D ∧ full then -(A.card : ℝ) else 0
  let X (x : ℕ) := if hx : x ∈ P then E ⟨x,hx⟩ else ∅
  have Xi (i : P) : X i = E i := dite_eq_left i.property
  refine ⟨n,a,X,?_⟩
  intro f
  have low (T : Finset (Fin n)) (ht : T ≠ D) : f T = if T ∈ A then 1 else 0 := by
    unfold f
    rw [Finset.sum_eq_single_of_mem T (Finset.mem_powerset.mpr Finset.Subset.rfl)]
    · simp [a,ht]
    intro S hs hne
    have sub := Finset.mem_powerset.mp hs
    have nm : S ∉ A := fun h => hne (top ht h sub)
    have hd : S ≠ D := by
      intro h
      rw [h] at sub
      exact ht (Finset.Subset.antisymm (Finset.subset_univ T) sub)
    simp [a,nm,hd]
  have ca : A.card ≤ P.card := Finset.card_image_le.trans (by simp)
  refine ⟨?_,?_,?_,?_⟩
  · intro hf T
    by_cases ht : T = D
    · subst T
      left
      have sub : insert D A ⊆ D.powerset := fun U _ => Finset.mem_powerset.mpr (Finset.subset_univ U)
      unfold f
      rw [← Finset.sum_subset sub, Finset.sum_insert nd]
      · have eq : ∑ U ∈ A, a U = ∑ _U ∈ A, (1 : ℝ) :=
          Finset.sum_congr rfl (fun U h => ite_eq_left h)
        rw [eq]
        simp [a,nd,hf]
      · intro U _ h
        simp only [Finset.mem_insert,not_or] at h
        simp [a,h.1,h.2]
    rw [low T ht]
    split <;> simp
  · intro i j
    rw [Xi,Xi]
    have small : E i ∩ E j ≠ D :=
      fun h => ns i (h ▸ Finset.inter_subset_left)
    rw [low _ small]
    by_cases h : i = j
    · subst j; simp [mem]
    have nm : E i ∩ E j ∉ A := by
      intro hu
      have he := top (show E i ≠ D from fun h => ns i h.ge) hu Finset.inter_subset_left
      have sub : E i ⊆ E j := he ▸ Finset.inter_subset_right
      have m : e j ∈ E i := Finset.mem_erase.mpr
        ⟨fun h' => h (e.injective h'.symm),Finset.mem_univ _⟩
      exact Finset.notMem_erase _ _ (sub m)
    simp [nm,h]
  · intro j
    have x0 : X 0 = ∅ := dite_eq_right hz
    have hD : D.card = P.card := by simp [D,hn]
    have ne : (∅ : Finset (Fin n)) ≠ D := fun h => by rw [← h,Finset.card_empty] at hD; omega
    have em : (∅ : Finset (Fin n)) ∉ A := by
      intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      have hc : (E i).card = D.card - 1 := Finset.card_erase_of_mem (Finset.mem_univ (e i))
      rw [hi,Finset.card_empty] at hc
      omega
    rw [x0,Finset.empty_inter,low _ ne,ite_eq_right em]
  · have sub : (Finset.univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0) ⊆
        if full then insert D A else A := by
      intro U hu
      have h := (Finset.mem_filter.mp hu).2.2
      by_cases hm : U ∈ A
      · split <;> simp [hm]
      · unfold a at h
        rw [ite_eq_right hm] at h
        split at h
        · rename_i hs; simp [hs.1,hs.2]
        · contradiction
    apply (Finset.card_le_card sub).trans
    split <;> simp [nd,ca]
end LC1356


theorem Conjectures.TriangleLogSaving.Lc01 : (open scoped Classical in
∀ N : ℕ, 0 < N → Even N →
let P := (Finset.range N).filter fun p => N ≤ 4*p ∧ 2*p < N ∧ p.Prime ∧ (N-p).Prime
2 ≤ P.card →
let fits := fun (full : Bool) (s : ℕ) =>
  ∃ (l : ℕ) (a : Finset (Fin l) → ℝ) (X : ℕ → Finset (Fin l)) (Y : ℕ → Finset (Fin l)),
    let f := fun T : Finset (Fin l) => ∑ U ∈ T.powerset, a U
    (full = true → ∀ T, f T = 0 ∨ f T = 1) ∧
    (∀ i ∈ insert 0 P, ∀ j ∈ P, f (X i ∩ Y j) = if i+(N-j)=N then 1 else 0) ∧
    (Finset.univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card ≤ s
∀ s : ℕ, (fits false s ↔ P.card ≤ s) ∧ (fits true s ↔ P.card+1 ≤ s)) := by
  classical
  intro N _ _ P hP fits s
  have bounds (j : P) : 0 < j.val ∧ j.val < N :=
    ⟨(Finset.mem_filter.mp j.property).2.2.2.1.pos,Finset.mem_range.mp
      (Finset.mem_filter.mp j.property).1⟩
  have hz : 0 ∉ P := fun h => (Nat.lt_irrefl 0) (bounds ⟨0,h⟩).1
  have eq (i j : P) : i.val + (N - j.val) = N ↔ i = j := by
    rw [Subtype.ext_iff]
    have := bounds j
    omega
  have ne (j : P) : 0 + (N - j.val) ≠ N := by have := bounds j; omega
  have goal (b : Bool) : fits b s ↔ P.card + (if b then 1 else 0) ≤ s := by
    constructor
    · rintro ⟨l,a,X,Y,hb,hxy,hs⟩
      have low := LC1356.lower P hP a X Y
        (fun i j => by
          have he := hxy i (Finset.mem_insert_of_mem i.property) j j.property
          rw [if_congr (eq i j) rfl rfl] at he
          exact he)
        (fun j => by
          have he := hxy 0 (Finset.mem_insert_self _ _) j j.property
          rw [ite_eq_right (ne j)] at he
          exact he)
      cases b
      · exact low.1.trans hs
      · exact (low.2 (hb rfl)).trans_le hs
    · intro hs
      obtain ⟨l,a,X,hb,hxy,hz',hc⟩ := LC1356.upper P hP hz b
      refine ⟨l,a,X,X,hb,?_,hc.trans hs⟩
      intro i hi j hj
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [ite_eq_right (ne ⟨j,hj⟩)]
        exact hz' ⟨j,hj⟩
      · rw [if_congr (eq ⟨i,hi⟩ ⟨j,hj⟩) rfl rfl]
        exact hxy ⟨i,hi⟩ ⟨j,hj⟩
  exact ⟨goal false,goal true⟩
