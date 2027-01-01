import Mathlib

theorem Conjectures.SampleCompression.StrictHalfTransfer : (by
  classical
  let valid (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) :=
    ∃ z ∈ R, E z = ∅
  let read (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (U : Finset X) (i : ℕ) :=
    i ∈ R ∧ Disjoint U (E i) ∧ ∀ j ∈ R, j < i → ¬ Disjoint U (E j)
  let win (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (K : Finset X) (strict : Bool) :=
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
      (∀ i, U i ⊆ K ∧ read X R E (U i) (r i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x : X, let e := ∑ i, if x ∈ E (r i) then w i else 0
               if strict then e < 1/2 else e ≤ 1/2
  let cap (s : Bool) (c : ℝ) := ∀ (X : Type) [Fintype X] (R : Finset ℕ) (E : ℕ → Finset X),
    valid X R E → 2 ≤ R.card →
    ∃ K : Finset X, (K.card:ℝ) * Real.log 2 ≤ c * Real.log R.card ∧ win X R E K s
  exact ∀ c : ℝ, 0 ≤ c → (cap false c ↔ cap true c)) := by
  classical
  intro valid read win cap c hc
  constructor
  case mpr =>
    intro h X inst R E hv hr
    obtain ⟨K,hK,I,fi,w,U,r,hu,hw,hs,he⟩ := h X R E hv hr
    refine ⟨K,hK,I,fi,w,U,r,hu,hw,hs,fun x => ?_⟩
    simpa using le_of_lt (show (∑ i, if x ∈ E (r i) then w i else 0) < 1/2 from he x)
  intro h X inst R E hv hr
  have l := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  let m := ⌊c * Real.log R.card / Real.log 2⌋₊ + 1
  have hm : c * Real.log R.card < m * Real.log 2 := by
    apply (div_lt_iff₀ l).mp
    simpa [m] using Nat.lt_floor_add_one (c * Real.log R.card / Real.log 2)
  have grow : ∃ n : ℕ, 0 < n ∧
      c * Real.log (((R.card:ℝ)^n * (n*m+1) + 1)) < n * (m * Real.log 2) := by
    let δ := ((m:ℝ) * Real.log 2 - c * Real.log R.card) / (c+1)
    have hd : 0 < δ := div_pos (by linarith) (by linarith)
    have ev := (Real.isLittleO_log_id_atTop.def (show 0 < δ / (m+2) by positivity))
    have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ)*(m+2)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    obtain ⟨n, hn, he⟩ := ((Filter.eventually_gt_atTop 0).and (ht.eventually ev)).exists
    refine ⟨n,hn,?_⟩
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hr' : (1:ℝ) ≤ R.card := by exact_mod_cast (by omega : 1 ≤ R.card)
    have hp := one_le_pow₀ hr' (n := n)
    have hl := Real.log_le_log (by positivity : (0:ℝ) < (R.card:ℝ)^n * (n*m+1)+1)
      (show _ ≤ (R.card:ℝ)^n * (n*(m+2)) by nlinarith [mul_le_mul_of_nonneg_left hn' (show 0 ≤ (R.card:ℝ)^n by positivity)])
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
    simp only [id_eq, Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < n*(m+2) by positivity)] at he
    have hh : Real.log ((n:ℝ)*(m+2)) ≤ n*δ := by
      apply (le_abs_self _).trans
      apply he.trans
      exact le_of_eq (by field_simp)
    have eq : δ * (c+1) = m * Real.log 2 - c * Real.log R.card := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (hl.trans (add_le_add_right hh _)) hc,
      congrArg (fun x : ℝ => (n:ℝ)*x) eq, mul_pos (show (0:ℝ) < n by positivity) hd]
  obtain ⟨n,hn,hg⟩ := grow
  obtain ⟨z,hz,ez⟩ := hv
  let B := Fin (n*m+1)
  let A := (Fin n → ↥R) × B
  let Z := Fin n × X × A
  let : Nonempty A := ⟨(fun _ => ⟨z,hz⟩, ⟨0,by omega⟩)⟩
  let e := Fintype.equivFin A
  let s (a : A) := ∑ j, (a.1 j).val
  let f (a : A) := s a * Fintype.card A + (e a).val
  have mono : ∀ a b, s a < s b → f a < f b := by
    intro a b hab
    have hle := Nat.mul_le_mul_right (Fintype.card A) (show s a + 1 ≤ s b from hab)
    rw [Nat.add_mul,one_mul] at hle
    unfold f
    have := (e a).isLt
    omega
  have inj : Function.Injective f := by
    intro a b hab
    have he : s a = s b := by
      rcases lt_trichotomy (s a) (s b) with h'|h'|h'
      · exact False.elim ((mono a b h').ne hab)
      · exact h'
      · exact False.elim ((mono b a h').ne hab.symm)
    unfold f at hab
    rw [he] at hab
    exact e.injective (Fin.ext (Nat.add_left_cancel hab))
  let S := Finset.univ.image f
  let d := S.sup id + 1
  have fd (a : A) : f a < d := Nat.lt_succ_of_le (Finset.le_sup (f := id)
    (show f a ∈ S from Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩))
  let T := insert d S
  have ht : T.card = R.card^n * (n*m+1) + 1 := by
    have nd : d ∉ S := by
      intro hd
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hd
      exact (fd a).ne ha
    rw [show T = insert d S from rfl,Finset.card_insert_of_notMem nd]
    simp [S,Finset.card_image_of_injective _ inj,A,B]
  let g := Function.invFun f
  let D (k : ℕ) := if k = d then (∅ : Finset Z) else
    Finset.univ.filter (fun y : Z => y.2.1 ∈ E ((g k).1 y.1).val ∨ y.2.2 = g k)
  have de (a : A) (y : Z) : y ∈ D (f a) ↔ y.2.1 ∈ E (a.1 y.1).val ∨ y.2.2 = a := by
    simp [D,(fd a).ne,g,Function.leftInverse_invFun inj a]
  have tt : 2 ≤ T.card := by
    rw [ht]
    have := Nat.mul_pos (pow_pos (show 0 < R.card by omega) n) (show 0 < n*m+1 by omega)
    omega
  obtain ⟨K,hK,I,fi,w,U,r,hu,hw,hs,he⟩ :=
    h Z T D ⟨d,Finset.mem_insert_self ..,by simp [D]⟩ tt
  rw [ht] at hK
  push_cast at hK
  have small : K.card < n*m := by
    have hlt := hK.trans_lt hg
    rw [← mul_assoc] at hlt
    exact_mod_cast (lt_of_mul_lt_mul_right hlt l.le)
  obtain ⟨b,hb⟩ : ∃ b : B, b ∉ K.image (fun y => y.2.2.2) := by
    have hl : (K.image (fun y => y.2.2.2)).card < (Finset.univ : Finset B).card := by
      simp only [Finset.card_univ,B,Fintype.card_fin]
      exact lt_trans (Finset.card_image_le.trans_lt small) (Nat.lt_succ_self _)
    obtain ⟨b,_,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
    exact ⟨b,hb⟩
  have avoid (i : I) (a : A) (ha : a.2 = b)
      (ha' : ∀ y ∈ U i, y.2.1 ∉ E (a.1 y.1).val) : r i ≤ f a := by
    by_contra! hlt
    apply (hu i).2.2.2 (f a) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)) hlt
    apply Finset.disjoint_left.mpr
    intro y hy hd
    have eq := (de a y).mp hd |>.resolve_left (ha' y hy)
    exact hb (Finset.mem_image.mpr ⟨y,(hu i).1 hy,by rw [eq,ha]⟩)
  have rr (i : I) : f (g (r i)) = r i := by
    rcases Finset.mem_insert.mp (hu i).2.1 with hi|hi
    · let a : A := (fun _ => ⟨z,hz⟩,b)
      have le := avoid i a rfl (by
        intro y _ hy
        exact (Finset.notMem_empty _ : y.2.1 ∉ (∅ : Finset X)) (by
          simp [a,ez] at hy))
      exact False.elim ((fd a).not_ge (hi ▸ le))
    · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hi
      rw [← ha]
      exact congrArg f (Function.leftInverse_invFun inj a)
  let a (i : I) := g (r i)
  have clean (i : I) (y : Z) (hy : y ∈ U i) : y.2.1 ∉ E ((a i).1 y.1).val := by
    intro bad
    apply Finset.disjoint_left.mp (hu i).2.2.1 hy
    rw [← rr i]
    exact (de _ _).mpr (.inl bad)
  let P (j : Fin n) (L : Finset Z) := (L.filter (fun y => y.1 = j)).image (fun y => y.2.1)
  obtain ⟨j,hj⟩ : ∃ j : Fin n, (P j K).card < m := by
    by_contra! big
    apply small.not_ge
    calc
      n*m = ∑ _ : Fin n, m := by simp
      _ ≤ ∑ j : Fin n, (K.filter (fun y => y.1 = j)).card :=
        Finset.sum_le_sum fun j _ => (big j).trans Finset.card_image_le
      _ = K.card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter K Finset.univ Prod.fst]
        simp
  refine ⟨P j K,?_,I,fi,w,fun i => P j (U i),fun i => ((a i).1 j).val,?_,hw,hs,?_⟩
  · apply (le_div_iff₀ l).mp
    exact (Nat.cast_le.mpr (show (P j K).card ≤ ⌊c * Real.log R.card / Real.log 2⌋₊ by omega)).trans
      (Nat.floor_le (div_nonneg (mul_nonneg hc (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R.card)))) l.le))
  · intro i
    refine ⟨Finset.image_mono _ (Finset.filter_subset_filter _ (hu i).1), ((a i).1 j).property,?_,?_⟩
    · apply Finset.disjoint_left.mpr
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy,eq⟩ := Finset.mem_filter.mp hy
      rw [← eq]
      exact clean i y hy
    · intro k hk lt dis
      let u : A := (Function.update (a i).1 j ⟨k,hk⟩,b)
      have le := avoid i u rfl (by
        intro y hy
        by_cases eq : y.1 = j
        · simp only [u,eq,Function.update_self]
          exact Finset.disjoint_left.mp dis (Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,eq⟩,rfl⟩)
        · simpa [u,eq] using clean i y hy)
      have sl : s u < s (a i) := by
        apply Finset.sum_lt_sum
        · intro p _
          by_cases eq : p = j
          · subst p
            simpa [u] using lt.le
          · simp [u,eq]
        · exact ⟨j,Finset.mem_univ _,by simpa [u] using lt⟩
      exact (mono _ _ sl).not_ge (by simpa only [a,rr] using le)
  · intro x
    change (∑ i, if x ∈ E ((a i).1 j).val then w i else 0) < 1/2
    have bound (p : A) : (∑ i, if x ∈ E ((a i).1 j).val ∨ p = a i then w i else 0) ≤ 1/2 := by
      let y : Z := (j,x,p)
      have eq (i : I) : y ∈ D (r i) ↔ x ∈ E ((a i).1 j).val ∨ p = a i := by
        conv => lhs; rw [← rr i]
        exact de (a i) y
      have h' := he y
      simpa [eq] using h'
    obtain ⟨i,hi,hm⟩ : ∃ i, 0 < w i ∧ x ∉ E ((a i).1 j).val := by
      by_contra! bad
      have le := bound (fun _ => ⟨z,hz⟩,b)
      have hle : (∑ i, w i) ≤ 1/2 := by
        refine le_trans (Finset.sum_le_sum ?_) le
        intro i _
        split
        · exact le_rfl
        · rename_i h'
          exact le_of_not_gt fun hp => h' (.inl (bad i hp))
      linarith
    refine lt_of_lt_of_le (Finset.sum_lt_sum ?_ ?_) (bound (a i))
    · intro k _
      by_cases hk : x ∈ E ((a k).1 j).val
      · simp [hk]
      · simp only [hk,ite_false]
        split <;> simp [hw]
    · exact ⟨i,Finset.mem_univ _,by simp [hm,hi]⟩
