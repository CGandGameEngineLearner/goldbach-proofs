import Mathlib

namespace GhNight

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)
def edge (z : Quad) : Finset ℕ := {z.1.1,z.1.2,z.2.1,z.2.2}
def ok (z : Quad) : Prop :=
  z.1.1 < z.1.2 ∧ z.1.2 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.1.1+z.2.2=z.1.2+z.2.1
def box (V : Finset ℕ) := (V ×ˢ V) ×ˢ (V ×ˢ V)

theorem edge_mem (z : Quad) (V : Finset ℕ) : edge z ⊆ V ↔ z ∈ box V := by
  simp [edge,box,Finset.insert_subset_iff,and_assoc]

theorem size {z : Quad} (h : ok z) : (edge z).card = 4 := by
  rcases z with ⟨⟨a,b⟩,c,d⟩
  simp only [ok] at h
  simp [edge,Finset.card_insert_of_notMem,show a ≠ b by omega,show a ≠ c by omega,
    show a ≠ d by omega,show b ≠ c by omega,show b ≠ d by omega,show c ≠ d by omega]

theorem eq_edge {z w : Quad} (hz : ok z) (hw : ok w) (e : edge z ⊆ edge w) : z = w := by
  rcases z with ⟨⟨a,b⟩,c,d⟩
  rcases w with ⟨⟨l,m⟩,r,s⟩
  simp only [ok] at hz hw
  simp [edge,Finset.insert_subset_iff] at e
  have ea : a = l := by omega
  have ed : d = s := by omega
  have eb : b = m := by omega
  have ec : c = r := by omega
  rw [ea,eb,ec,ed]

def closure3 (U : Finset ℕ) := U ∪ (U ×ˢ U ×ˢ U).image fun x => x.1 + x.2.1 - x.2.2

theorem cover {z : Quad} (hz : ok z) (U : Finset ℕ) (x : ℕ)
    (hs : edge z ⊆ insert x U) : z ∈ box (closure3 U) := by
  rcases z with ⟨⟨a,b⟩,c,d⟩
  simp only [ok] at hz
  simp [edge,Finset.insert_subset_iff] at hs
  have aux (l m r y : ℕ) (hl : l ∈ U) (hm : m ∈ U) (hr : r ∈ U)
      (he : l+m=y+r) : y ∈ closure3 U :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(l,m,r),by simp [hl,hm,hr],by dsimp; omega⟩)
  have hu (y) (h : y ∈ U) : y ∈ closure3 U := Finset.mem_union_left _ h
  simp only [box,Finset.mem_product]
  by_cases ha : a = x
  · have hb := hs.2.1.resolve_left (by omega)
    have hc := hs.2.2.1.resolve_left (by omega)
    have hd := hs.2.2.2.resolve_left (by omega)
    exact ⟨⟨aux b c d a hb hc hd (by omega),hu _ hb⟩,hu _ hc,hu _ hd⟩
  have aa := hs.1.resolve_left ha
  by_cases hb : b = x
  · have hc := hs.2.2.1.resolve_left (by omega)
    have hd := hs.2.2.2.resolve_left (by omega)
    exact ⟨⟨hu _ aa,aux a d c b aa hd hc (by omega)⟩,hu _ hc,hu _ hd⟩
  have bb := hs.2.1.resolve_left hb
  by_cases hc : c = x
  · have hd := hs.2.2.2.resolve_left (by omega)
    exact ⟨⟨hu _ aa,hu _ bb⟩,aux a d b c aa hd bb (by omega),hu _ hd⟩
  have cc := hs.2.2.1.resolve_left hc
  exact ⟨⟨hu _ aa,hu _ bb⟩,hu _ cc,aux b c a d bb cc aa (by omega)⟩

theorem near_card (V E : Finset ℕ) (F : Finset Quad) (k : ℕ) (hk : k ≤ 3)
    (he : E.card ≤ 4) (hf : ∀ z ∈ F, ok z ∧ edge z ⊆ V ∧ (edge z \ E).card = k+1) :
    F.card ≤ V.card^k * 1000000000000 := by
  have inc : F ⊆ (V.powersetCard k).biUnion (fun U => box (closure3 (E ∪ U))) := by
    intro z hz
    obtain ⟨ho,hs,hd⟩ := hf z hz
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (edge z \ E).card by omega)
    refine Finset.mem_biUnion.mpr ⟨(edge z \ E).erase x,Finset.mem_powersetCard.mpr ⟨?_,?_⟩,
      cover ho _ x ?_⟩
    · exact fun y hy => hs (Finset.mem_sdiff.mp (Finset.mem_erase.mp hy).2).1
    · rw [Finset.card_erase_of_mem hx,hd,Nat.add_sub_cancel]
    · intro y hy
      by_cases e : y = x
      · exact Finset.mem_insert.mpr (Or.inl e)
      apply Finset.mem_insert_of_mem
      by_cases m : y ∈ E
      · exact Finset.mem_union_left _ m
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,Finset.mem_sdiff.mpr ⟨hy,m⟩⟩)
  apply (Finset.card_le_card inc).trans
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ V.powersetCard k, 1000000000000 := by
      apply Finset.sum_le_sum
      intro U hU
      have h := (Finset.mem_powersetCard.mp hU).2
      have a : (E ∪ U).card ≤ 7 := (Finset.card_union_le _ _).trans (by omega)
      have b : (closure3 (E ∪ U)).card ≤ 350 := by
        apply (Finset.card_union_le _ _).trans
        apply (Nat.add_le_add a Finset.card_image_le).trans
        simp only [Finset.card_product]
        exact Nat.add_le_add_left (Nat.mul_le_mul a (Nat.mul_le_mul a a)) _
      simp only [box,Finset.card_product]
      exact (Nat.mul_le_mul (Nat.mul_le_mul b b) (Nat.mul_le_mul b b)).trans (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul,Finset.card_powersetCard]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

noncomputable def avg (V : Finset ℕ) (q : ℝ) (f : Finset ℕ → ℝ) :=
  ∑ X ∈ V.powerset, q^X.card * (1-q)^(V.card-X.card) * f X

theorem avg_insert {V : Finset ℕ} {a : ℕ} (ha : a ∉ V) (q : ℝ) (f : Finset ℕ → ℝ) :
    avg (insert a V) q f = (1-q)*avg V q f + q*avg V q (fun X => f (insert a X)) := by
  unfold avg
  rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro X hX
    have h := Finset.card_le_card (Finset.mem_powerset.mp hX)
    rw [show V.card+1-X.card=V.card-X.card+1 by omega,pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro X hX
    have h : a ∉ X := fun h => ha (Finset.mem_powerset.mp hX h)
    rw [Finset.card_insert_of_notMem h,pow_succ,Nat.add_sub_add_right]
    ring

theorem avg_one (V : Finset ℕ) (q : ℝ) : avg V q (fun _ => 1) = 1 := by
  induction V using Finset.induction_on with
  | empty => simp [avg]
  | @insert a V ha ih => rw [avg_insert ha,ih]; ring

theorem force (V E : Finset ℕ) (q : ℝ) (f : Finset ℕ → ℝ) (h : E ⊆ V) :
    avg V q (fun X => if E ⊆ X then f X else 0) =
      q^E.card * avg V q (fun X => f (E ∪ X)) := by
  induction V using Finset.induction_on generalizing E f with
  | empty =>
    have : E = ∅ := Finset.subset_empty.mp h
    simp [this]
  | @insert a V ha ih =>
    rw [avg_insert ha,avg_insert ha]
    by_cases m : a ∈ E
    · have h0 : avg V q (fun X => if E ⊆ X then f X else 0) = 0 := by
        unfold avg
        apply Finset.sum_eq_zero
        intro X hX
        dsimp only; rw [if_neg (fun he : E ⊆ X => ha (Finset.mem_powerset.mp hX (he m))),mul_zero]
      have e := ih (E.erase a) (fun X => f (insert a X)) (Finset.subset_insert_iff.mp h)
      have r (X : Finset ℕ) : insert a (E.erase a ∪ X) = E ∪ X := by
        rw [← Finset.insert_union,Finset.insert_erase m]
      simp only [r] at e
      have s (X : Finset ℕ) : E ∪ insert a X = E ∪ X := by
        ext i
        simp only [Finset.mem_union,Finset.mem_insert]
        grind
      simp only [h0,Finset.subset_insert_iff,s,e]
      rw [show E.card = (E.erase a).card+1 by
        rw [Finset.card_erase_of_mem m]; have := Finset.card_pos.mpr ⟨a,m⟩; omega,pow_succ]
      ring
    · have hs : E ⊆ V := by simpa [Finset.subset_insert_iff,Finset.erase_eq_of_notMem m] using h
      have e := ih E (fun X => f (insert a X)) hs
      have r (X : Finset ℕ) : E ∪ insert a X = insert a (E ∪ X) := by ext; simp
      simp only [Finset.subset_insert_iff,Finset.erase_eq_of_notMem m,r,ih E f hs,e]
      ring

noncomputable def val (u : Quad → ℝ) (F : Finset Quad) (X : Finset ℕ) :=
  ∏ z ∈ F, if edge z ⊆ X then u z else 1

theorem limits (u : Quad → ℝ) (hu : ∀ z, u z ∈ Set.Icc (0:ℝ) 1) (F : Finset Quad)
    (X : Finset ℕ) : val u F X ∈ Set.Icc (0:ℝ) 1 := by
  induction F using Finset.induction_on with
  | empty => simp [val]
  | @insert z F hz ih =>
    have h : (if edge z ⊆ X then u z else 1) ∈ Set.Icc (0:ℝ) 1 := by split; exact hu z; simp
    unfold val at *
    rw [Finset.prod_insert hz]
    exact ⟨mul_nonneg h.1 ih.1,mul_le_one₀ h.2 ih.1 ih.2⟩

theorem compare (u : Quad → ℝ) (hu : ∀ z, u z ∈ Set.Icc (0:ℝ) 1) (F : Finset Quad)
    (E X : Finset ℕ) :
    |val u F (E ∪ X) - val u F X| ≤
      ∑ z ∈ F, if (edge z \ E) ⊆ X ∧ ¬ Disjoint (edge z) E then (1:ℝ) else 0 := by
  induction F using Finset.induction_on with
  | empty => simp [val]
  | @insert z F hz ih =>
    let g := fun Y => if edge z ⊆ Y then u z else (1:ℝ)
    have hg : |g (E ∪ X)| ≤ 1 := by
      unfold g
      split
      · rw [abs_of_nonneg (hu z).1]; exact (hu z).2
      · simp
    have hdiff : |g (E ∪ X) - g X| ≤
        if (edge z \ E) ⊆ X ∧ ¬ Disjoint (edge z) E then (1:ℝ) else 0 := by
      unfold g
      by_cases h : edge z ⊆ X
      · rw [if_pos h,if_pos (h.trans Finset.subset_union_right),sub_self,abs_zero]
        split <;> norm_num
      rw [if_neg h]
      by_cases m : edge z ⊆ E ∪ X
      · have a : edge z \ E ⊆ X := fun i hi =>
          (Finset.mem_union.mp (m (Finset.mem_sdiff.mp hi).1)).resolve_left (Finset.mem_sdiff.mp hi).2
        have b : ¬Disjoint (edge z) E := fun d => h fun i hi =>
          (Finset.mem_union.mp (m hi)).resolve_left (Finset.disjoint_left.mp d hi)
        rw [if_pos m,if_pos ⟨a,b⟩]
        have h1 := (hu z).1
        have h2 := (hu z).2
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      rw [if_neg m,sub_self,abs_zero]
      split <;> norm_num
    rw [Finset.sum_insert hz]
    have hi (Y) : val u (insert z F) Y = g Y * val u F Y := Finset.prod_insert hz
    rw [hi,hi,show g (E ∪ X) * val u F (E ∪ X) - g X * val u F X =
      (g (E ∪ X)-g X)*val u F X + g (E ∪ X)*(val u F (E ∪ X)-val u F X) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have hh := limits u hu F X
    rw [abs_of_nonneg hh.1]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hh.2).trans hdiff)
      ((mul_le_of_le_one_left (abs_nonneg _) hg).trans ih)

theorem avg_compare (u : Quad → ℝ) (hu : ∀ z, u z ∈ Set.Icc (0:ℝ) 1) (F : Finset Quad)
    (E V : Finset ℕ) (hf : ∀ z ∈ F, edge z ⊆ V) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    |avg V q (fun X => val u F (E ∪ X)) - avg V q (val u F)| ≤
      ∑ z ∈ F with ¬Disjoint (edge z) E, q^(edge z \ E).card := by
  have hq0 := hq.1
  have hq1 := sub_nonneg.mpr hq.2
  let w := fun X : Finset ℕ => q^X.card * (1-q)^(V.card-X.card)
  unfold avg
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ X ∈ V.powerset, ∑ z ∈ F, w X *
        (if (edge z \ E) ⊆ X ∧ ¬ Disjoint (edge z) E then (1:ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro X _
      have hw : 0 ≤ w X := by unfold w; positivity
      rw [← mul_sub,abs_mul,abs_of_nonneg hw,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (compare u hu F E X) hw
    _ = _ := by
      rw [Finset.sum_comm,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases hd : Disjoint (edge z) E
      · simp [hd]
      have hh := force V (edge z \ E) q (fun _ => 1) ((Finset.sdiff_subset).trans (hf z hz))
      rw [avg_one,mul_one] at hh
      simpa only [hd,not_false_eq_true,and_true,if_true,avg,w] using hh

noncomputable def budget (n q : ℝ) := 1000000000000*(q+n*q^2+n^2*q^3)

theorem near_bound (F : Finset Quad) (V : Finset ℕ) (n : ℕ) (hv : V.card ≤ n)
    (hf : ∀ z ∈ F, ok z ∧ edge z ⊆ V) (w : Quad) (hw : ok w) (hn : w ∉ F)
    (q : ℝ) (hq : 0 ≤ q) :
    (∑ z ∈ F with ¬Disjoint (edge z) (edge w), q^(edge z \ edge w).card) ≤ budget n q := by
  let S := F.filter fun z => ¬Disjoint (edge z) (edge w)
  let d := fun z => (edge z \ edge w).card
  have h (z) (hz : z ∈ S) : d z ∈ ({1,2,3} : Finset ℕ) := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
    have h3 := size (hf z h1).1
    have h4 := Finset.card_sdiff_add_card_inter (edge z) (edge w)
    have h5 : 0 < (edge z ∩ edge w).card := Finset.card_pos.mpr (by
      obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp h2
      exact ⟨a,Finset.mem_inter.mpr ⟨ha,hb⟩⟩)
    have h6 : d z ≠ 0 := by
      intro e
      have es := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp e)
      exact hn ((eq_edge (hf z h1).1 hw es) ▸ h1)
    simp only [Finset.mem_insert,Finset.mem_singleton,d] at *
    omega
  have b (k : ℕ) (hk : k ≤ 3) :
      (∑ z ∈ S with d z = k+1, q^d z) ≤
        (n:ℝ)^k * 1000000000000 * q^(k+1) := by
    let T := S.filter fun z => d z = k+1
    have a := near_card V (edge w) T k hk (size hw).le (by
      intro z hz
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hz
      obtain ⟨ho,hs⟩ := hf z (Finset.mem_filter.mp hx).1
      exact ⟨ho,hs,he⟩)
    have c : T.card ≤ n^k * 1000000000000 := a.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv _))
    calc
      _ = ∑ _z ∈ T, q^(k+1) := Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast c
  change (∑ z ∈ S, q^d z) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to h]
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Finset.sum_singleton,
    Nat.reduceEqDiff,not_false_eq_true,or_self]
  have a := b 0 (by decide)
  have c := b 1 (by decide)
  have e := b 2 (by decide)
  norm_num at a c e ⊢
  unfold budget
  linarith

theorem global_card (F : Finset Quad) (V : Finset ℕ) (n : ℕ) (hv : V.card ≤ n)
    (hf : ∀ z ∈ F, ok z ∧ edge z ⊆ V) : F.card ≤ n^3 := by
  have h : F.card ≤ (V ×ˢ V ×ˢ V).card := by
    apply Finset.card_le_card_of_injOn (fun z => (z.1.1,z.1.2,z.2.1))
    · intro z hz
      have e := (edge_mem z V).mp (hf z hz).2
      simp only [box,Finset.mem_product] at e
      exact Finset.mem_product.mpr ⟨e.1.1,Finset.mem_product.mpr ⟨e.1.2,e.2.1⟩⟩
    · rintro ⟨⟨a,b⟩,c,d⟩ hz ⟨⟨i,j⟩,k,l⟩ hw e
      have h1 := (hf _ hz).1
      have h2 := (hf _ hw).1
      simp [ok] at h1 h2 e
      simp only [Prod.mk.injEq]
      omega
  simp only [Finset.card_product] at h
  exact h.trans ((Nat.mul_le_mul hv (Nat.mul_le_mul hv hv)).trans_eq (by ring))

theorem ex_err {x : ℝ} (hx : 0 ≤ x) : |1-x-Real.exp (-x)| ≤ x^2 := by
  have a := Real.add_one_le_exp (-x)
  have b := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at b
  have h := mul_le_mul_of_nonneg_left (show 1-x ≤ Real.exp (-x) by linarith) hx
  exact abs_le.mpr ⟨by nlinarith,by nlinarith [sq_nonneg x]⟩

noncomputable def cost (n q : ℝ) := q^4 * budget n q + (q^4)^2

theorem estimate (V : Finset ℕ) (n : ℕ) (hv : V.card ≤ n) (q : ℝ)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (u : Quad → ℝ) (hu : ∀ z, u z ∈ Set.Icc (0:ℝ) 1)
    (F : Finset Quad) (hf : ∀ z ∈ F, ok z ∧ edge z ⊆ V) :
    |avg V q (val u F) - Real.exp (∑ z ∈ F, q^4*(u z-1))| ≤
      F.card * cost n q := by
  induction F using Finset.induction_on with
  | empty => simp [show val u ∅ = fun _ => 1 by funext; simp [val],avg_one]
  | @insert z F hz ih =>
    have hf' := fun w (hw : w ∈ F) => hf w (Finset.mem_insert_of_mem hw)
    obtain ⟨ho,hs⟩ := hf z (Finset.mem_insert_self _ _)
    have h0 := hq.1
    have h1 := (hu z).1
    have h2 := (hu z).2
    let x := q^4*(1-u z)
    let a := avg V q (val u F)
    let b := avg V q (fun X => val u F (edge z ∪ X))
    let e := Real.exp (∑ w ∈ F, q^4*(u w-1))
    have hx : 0 ≤ x := mul_nonneg (by positivity) (sub_nonneg.mpr h2)
    have hxq : x ≤ q^4 := mul_le_of_le_one_right (by positivity) (by linarith)
    have hx1 : x ≤ 1 := hxq.trans (pow_le_one₀ h0 hq.2)
    have he : |e| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.mpr
      exact Finset.sum_nonpos fun w _ => mul_nonpos_of_nonneg_of_nonpos
        (by positivity) (sub_nonpos.mpr (hu w).2)
    have hab : |b-a| ≤ budget n q :=
      (avg_compare u hu F (edge z) V (fun w hw => (hf' w hw).2) q hq).trans
        (near_bound F V n hv hf' z ho hz q h0)
    have hstep : avg V q (val u (insert z F)) = a - x*b := by
      have hh := force V (edge z) q (val u F) hs
      rw [size ho] at hh
      change _ = a - q^4*(1-u z)*b
      rw [mul_right_comm,show q^4*b = _ from hh.symm]
      unfold a avg
      rw [Finset.sum_mul,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro X _
      unfold val
      rw [Finset.prod_insert hz]
      by_cases m : edge z ⊆ X <;> simp only [m,ite_true,ite_false,not_false_eq_true] <;> ring
    rw [hstep,Finset.sum_insert hz,Real.exp_add,Finset.card_insert_of_notMem hz,Nat.cast_add,Nat.cast_one,
      show q^4*(u z-1) = -x by unfold x; ring]
    change |a-x*b-Real.exp (-x)*e| ≤ _
    rw [show a-x*b-Real.exp (-x)*e =
      (1-x)*(a-e) + x*(a-b) + (1-x-Real.exp (-x))*e by ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [abs_mul (1-x),abs_mul x,abs_mul (1-x-Real.exp (-x)),abs_of_nonneg (sub_nonneg.mpr hx1),abs_of_nonneg hx,abs_sub_comm a b]
    have hA := (mul_le_of_le_one_left (abs_nonneg (a-e)) (show 1-x ≤ 1 by linarith)).trans (ih hf')
    have hB := mul_le_mul hxq hab (abs_nonneg _) (by positivity)
    have hC := (mul_le_of_le_one_right (abs_nonneg _) he).trans
      ((ex_err hx).trans (pow_le_pow_left₀ hx hxq 2))
    exact (add_le_add (add_le_add hA hB) hC).trans_eq (by unfold cost; ring)

theorem eventual (ε : ℝ) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ q : ℝ, 0 ≤ q → q^4*(n:ℝ)^3 ≤ (Real.log n)^10 →
      (n:ℝ)^3 * cost n q ≤ ε := by
  let d := ε/4000000000000
  have hd : 0 < d := by unfold d; positivity
  have H (k : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, (Real.log n)^k ≤ d^4*(n:ℝ) := by
    have hh := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (show (0:ℝ) < 1 by norm_num)).bound
      (show 0 < d^4 by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hh] with n hn
    simp only [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast] at hn
    exact (le_abs_self _).trans hn
  apply Filter.eventually_atTop.mp
  filter_upwards [H 50,H 60,H 70,H 80,Filter.eventually_ge_atTop 1] with n h5 h6 h7 h8 hn
  intro q hq h
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have aux (r k j : ℕ) (e : 4*r+1+j = 3*k) (hh : (Real.log n)^(10*k) ≤ d^4*(n:ℝ)) :
      (n:ℝ)^r*q^k ≤ d := by
    apply (pow_le_pow_iff_left₀ (by positivity) hd.le (show (4:ℕ) ≠ 0 by decide)).mp
    apply le_of_mul_le_mul_right _ hn0
    calc
      _ ≤ ((n:ℝ)^r*q^k)^4*n * (n:ℝ)^j := le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ hn1)
      _ = (q^4*(n:ℝ)^3)^k := by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul, mul_comm k 4, ← e]
        simp only [pow_add,pow_one,mul_comm r 4]
        ring
      _ ≤ ((Real.log n)^10)^k := pow_le_pow_left₀ (by positivity) h k
      _ ≤ _ := by rw [← pow_mul]; exact hh
  have a := aux 3 5 2 rfl h5
  have b := aux 4 6 1 rfl h6
  have c := aux 5 7 0 rfl h7
  have f := aux 3 8 11 rfl h8
  unfold cost budget
  unfold d at a b c f
  linarith

def hits (M X : Finset ℕ) (j : ℕ) :=
  ((box X).filter fun z => z.1.1 < z.1.2 ∧ z.1.2 < z.2.1 ∧ z.2.1 < z.2.2 ∧
    z.1.1+z.2.2=z.1.2+z.2.1 ∧ (edge z ∩ M).card = j).card

theorem conclusion (ε : ℝ) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ V M : Finset ℕ, V.card ≤ n →
    ∀ q u v : ℝ, q ∈ Set.Icc (0:ℝ) 1 → u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 →
      q^4*(n:ℝ)^3 ≤ (Real.log n)^10 →
    |(∑ X ∈ V.powerset, q^X.card * (1-q)^(V.card-X.card) *
      u^(hits M X 0) * v^(hits M X 1)) -
      Real.exp (q^4*((u-1)*hits M V 0 + (v-1)*hits M V 1))| ≤ ε := by
  classical
  obtain ⟨n₀,hn₀⟩ := eventual ε he
  refine ⟨n₀,?_⟩
  intro n hn V M hv q u v hq hu hw h
  let F := (box V).filter ok
  let j := fun z => (edge z ∩ M).card
  let w := fun z => (if j z = 0 then u else 1) * (if j z = 1 then v else 1)
  have hf (z) (hz : z ∈ F) : ok z ∧ edge z ⊆ V :=
    ⟨(Finset.mem_filter.mp hz).2,(edge_mem z V).mpr (Finset.mem_filter.mp hz).1⟩
  have hW (z) : w z ∈ Set.Icc (0:ℝ) 1 := by
    unfold w
    by_cases a : j z = 0
    · simp [a,hu]
    by_cases b : j z = 1
    · simp [b,hw]
    simp [a,b]
  have hc (X) (hx : X ⊆ V) (i) :
      hits M X i = (F.filter fun z => edge z ⊆ X ∧ j z = i).card := by
    unfold hits
    congr 1
    ext z
    simp only [F,Finset.mem_filter,← edge_mem,ok,j]
    exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨⟨a.trans hx,b,c,d,e⟩,a,f⟩,
      fun ⟨⟨_,b,c,d,e⟩,a,f⟩ => ⟨a,b,c,d,e,f⟩⟩
  have hval (X) (hx : X ⊆ V) : val w F X = u^hits M X 0 * v^hits M X 1 := by
    rw [hc X hx,hc X hx,← Finset.prod_const,← Finset.prod_const,
      Finset.prod_filter (s := F) (fun z => edge z ⊆ X ∧ j z = 0),Finset.prod_filter (s := F) (fun z => edge z ⊆ X ∧ j z = 1),← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro z _
    by_cases a : edge z ⊆ X <;> simp [a,w]
  have hh : (∑ z ∈ F, q^4*(w z-1)) = q^4*((u-1)*hits M V 0 + (v-1)*hits M V 1) := by
    rw [← Finset.mul_sum,hc V (by rfl),hc V (by rfl),mul_comm (u-1),mul_comm (v-1),
      ← nsmul_eq_mul,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_const,
      Finset.sum_filter (s := F) (fun z => edge z ⊆ V ∧ j z = 0),Finset.sum_filter (s := F) (fun z => edge z ⊆ V ∧ j z = 1),← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro z hz
    have a := (hf z hz).2
    by_cases b : j z = 0
    · simp [w,a,b]
    simp [w,a,b]
    split <;> ring
  have hA : avg V q (val w F) = ∑ X ∈ V.powerset, q^X.card * (1-q)^(V.card-X.card) *
      u^(hits M X 0) * v^(hits M X 1) := by
    apply Finset.sum_congr rfl
    intro X hx
    rw [hval X (Finset.mem_powerset.mp hx),← mul_assoc]
  rw [← hA,← hh]
  apply (estimate V n hv q hq w hW F hf).trans
  apply le_trans _ (hn₀ n hn q hq.1 h)
  have h0 := hq.1
  apply mul_le_mul_of_nonneg_right _ (by unfold cost budget; positivity)
  exact_mod_cast global_card F V n hv hf

end GhNight


theorem Conjectures.TriangleLogSaving.Gh10 : (open scoped Classical in
∀ c ε : ℝ, 0 < c → 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Z := (n:ℝ)/L^2
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let R := I.filter fun x => (n-x).Prime ∧ n < x.minFac^3
let G := R.filter Nat.Prime
let T := (R \ G).filter fun x => x.minFac^5 ≤ n^2
let M := ((R \ G) \ T).filter fun x => 4*x.minFac^2 ≤ n
let t := (T.card:ℝ)
let m := (M.card:ℝ)
let V := T ∪ M
let count := fun (X : Finset ℕ) (j : ℕ) =>
 let Y : Finset (ℕ × ℕ) := X ×ˢ X
 ((Y ×ˢ Y).filter fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
  let a := z.1.1
  let b := z.1.2
  let g := z.2.1
  let h := z.2.2
  a < b ∧ b < g ∧ g < h ∧ a+h=b+g ∧ (({a,b,g,h} : Finset ℕ) ∩ M).card = j).card
c*Z ≤ t → c*Z ≤ m →
∀ q u v : ℝ, q ∈ Set.Icc (0:ℝ) 1 → u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 → q^4*(n:ℝ)^3 ≤ L^10 →
|(∑ X ∈ V.powerset, q^X.card * (1-q)^(V.card-X.card) *
 u^(count X 0) * v^(count X 1)) -
 Real.exp (q^4*((u-1)*count V 0 + (v-1)*count V 1))| ≤ ε) := by
  intro c ε _ he
  obtain ⟨n₀,hn₀⟩ := GhNight.conclusion ε he
  refine ⟨n₀,?_⟩
  intro n hn _ _ L Z I R G T M t m V count _ _ q u v hq hu hv h
  have hV : V ⊆ Finset.Icc 1 n := by
    intro x hx
    have hr : x ∈ R := by
      rcases Finset.mem_union.mp hx with a|a
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp a).1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp a).1).1).1
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have hcard : V.card ≤ n := (Finset.card_le_card hV).trans (by rw [Nat.card_Icc]; omega)
  exact hn₀ n hn V M hcard q u v hq hu hv h
