import Mathlib
private theorem gbCover : (open scoped Classical in
∀ n : ℕ, ∀ P Q E : Finset ℕ, P ∪ Q ∪ E ⊆ Finset.Icc 0 n →
 Disjoint P Q → Disjoint (P ∪ Q) E → P.Nonempty → P.card = Q.card →
∀ B : Finset ℕ,
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
let _pack := fun t : Finset ℕ → ℝ =>
  (∀ W ∈ family, 0 ≤ t W) ∧
  (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
let _value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
∀ f t i : ℝ, opt E f t i → i < t → ∀ w, valid w → val w = f →
∀ a b : ℕ, a ≠ b → (E.filter fun x => w x = 1) = {a,b} →
∀ W ∈ family, 0 < (W ∩ B).card → a ∈ W ∨ b ∈ W) := by
  classical
  intro n P Q E _ _ _ _ _ B M J opt valid val legal family pack value f t i ho _ w hw hv a b _ hk W hW hpos
  by_contra hn
  obtain ⟨_,hne,hsub,hs⟩ := Finset.mem_filter.mp hW
  obtain ⟨r,hr,hm⟩ := Finset.exists_max_image W w hne
  have hr1 : w r ≠ 1 := by
    intro he
    have h : r ∈ E.filter fun x => w x = 1 := Finset.mem_filter.mpr ⟨hsub hr,he⟩
    rw [hk,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact hn (Or.inl hr)
    · exact hn (Or.inr hr)
  let ε := 1 - w r
  have he : 0 < ε := sub_pos.mpr (lt_of_le_of_ne (hw.1 _ (hsub hr)).2 hr1)
  let u := fun x => if x ∈ W then ε else 0
  let z := fun x => w x + u x
  have hz : valid z := by
    constructor
    · intro x hx
      obtain ⟨hl,hu⟩ := hw.1 x hx
      dsimp [z,u]
      split
      · exact ⟨add_nonneg hl he.le,by have := hm x ‹_›; dsimp [ε]; linarith⟩
      · rw [add_zero]; exact ⟨hl,hu⟩
    intro d hd
    have h0 : (∑ x ∈ E, M d x * u x) = 0 := by
      rw [← Finset.sum_subset hsub (f := fun x => M d x * u x)
        (by intro x _ hx; simp [u,hx])]
      calc
        _ = ∑ x ∈ W, M d x * ε := Finset.sum_congr rfl (fun x hx => by simp [u,hx])
        _ = 0 := by rw [← Finset.sum_mul,hs d hd,zero_mul]
    simp only [z,mul_add,Finset.sum_add_distrib,hw.2 d hd,h0,add_zero]
  have hplus : 0 < ∑ x ∈ E ∩ B, u x := by
    apply Finset.sum_pos'
    · intro x _
      dsimp [u]
      split
      · exact he.le
      · exact le_rfl
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
    obtain ⟨hxw,hxb⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨hsub hxw,hxb⟩,by simpa [u,hxw] using he⟩
  have hbound : val z ≤ f := ho.2.1 z hz
  unfold val at hbound hv
  simp only [z,Finset.sum_add_distrib,hv] at hbound
  exact (not_le_of_gt (lt_add_of_pos_right f hplus)) hbound

private theorem gbCut {X : Type} (A B : Finset X) (y : X → ℝ) (v : X → ℕ) (n : ℕ)
    (hn : 0 < n) (ha : ∀ x ∈ A, v x ≤ n) (hb : ∀ x ∈ B, v x ≤ n) :
    ∃ U V : Finset X, U ⊆ A ∧ V ⊆ B ∧ (∀ x ∈ U, ∀ z ∈ V, n < v x + v z) ∧
      (∑ x ∈ A, y x * (v x : ℝ)) + (∑ x ∈ B, y x * (v x : ℝ)) ≤
      (n:ℝ) * ((∑ x ∈ U, y x) + ∑ z ∈ V, y z) := by
  classical
  let S := fun (T : Finset X) (r : ℕ) => T.filter fun x => r < v x
  let H := fun T r => ∑ x ∈ S T r, y x
  have he (T : Finset X) (ht : ∀ x ∈ T, v x ≤ n) :
      (∑ x ∈ T, y x * (v x : ℝ)) = ∑ r ∈ Finset.range n, H T r := by
    simp only [H, S, Finset.sum_filter]
    rw [Finset.sum_comm (s := Finset.range n)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h : (Finset.range n).filter (fun r => r < v x) = Finset.range (v x) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      exact and_iff_right_of_imp (fun hr => hr.trans_le (ht x hx))
    rw [← Finset.sum_filter, h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  let F := fun r => H A r + H B (n-1-r)
  obtain ⟨r, hr, hmax⟩ := (Finset.range n).exists_max_image F ⟨0, Finset.mem_range.mpr hn⟩
  refine ⟨S A r, S B (n-1-r), Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx z hz
    have h := (Finset.mem_filter.mp hx).2
    have h' := (Finset.mem_filter.mp hz).2
    have := Finset.mem_range.mp hr
    omega
  · rw [he _ ha, he _ hb, ← Finset.sum_range_reflect (H B), ← Finset.sum_add_distrib]
    have h := Finset.sum_le_sum hmax
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    exact h

theorem Conjectures.TriangleLogSaving.Gb02 : (open scoped Classical in
∀ n : ℕ, ∀ P Q E : Finset ℕ, P ∪ Q ∪ E ⊆ Finset.Icc 0 n →
 Disjoint P Q → Disjoint (P ∪ Q) E → P.Nonempty → P.card = Q.card →
∀ B : Finset ℕ,
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
let pack := fun t : Finset ℕ → ℝ =>
  (∀ W ∈ family, 0 ≤ t W) ∧
  (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
∀ f t i : ℝ, opt E f t i → i < t → ∀ w, valid w → val w = f →
∀ a b : ℕ, a ≠ b → (E.filter fun x => w x = 1) = {a,b} →
∀ y, pack y → value y = t →
let A₁ := family.filter fun W => 0 < y W ∧ 0 < (W ∩ B).card ∧ a ∈ W ∧ b ∉ W
let A₂ := family.filter fun W => 0 < y W ∧ 0 < (W ∩ B).card ∧ b ∈ W ∧ a ∉ W
let G := family.filter fun W => 0 < y W ∧ 0 < (W ∩ B).card ∧ a ∈ W ∧ b ∈ W
∃ U V : Finset (Finset ℕ), U ⊆ A₁ ∧ V ⊆ A₂ ∧ U.Nonempty ∧ V.Nonempty ∧
 (∀ W ∈ U, ∀ Z ∈ V, ∃ x ∈ E, x ≠ a ∧ x ≠ b ∧ x ∈ W ∧ x ∈ Z) ∧
 t ≤ i * ((∑ W ∈ U, y W) + (∑ W ∈ V, y W) + (∑ W ∈ G, y W))) := by
  classical
  intro n P Q E hn hpq hd hp hc B M J opt valid val legal family pack value f t i ho hit w hw he a b hab hk y hy hyt A₁ A₂ G
  have cover : ∀ W ∈ family, 0 < (W ∩ B).card → a ∈ W ∨ b ∈ W :=
    gbCover n P Q E hn hpq hd hp hc B f t i ho hit w hw he a b hab hk
  obtain ⟨_,_,_,_,⟨Z,_,hZ⟩,hmax⟩ := ho
  let v := fun W : Finset ℕ => (W ∩ B).card
  let N := v Z
  have hi : (N : ℝ) = i := hZ
  have hbound (W) (h : W ∈ family) : v W ≤ N := by
    have hh : (v W : ℝ) ≤ i := hmax W (Finset.mem_filter.mp h).2.2
    rw [← hi] at hh
    exact_mod_cast hh
  have hpos : 0 < N := by
    by_contra! h
    have hz : value y = 0 := by
      refine Finset.sum_eq_zero fun W hW => ?_
      have e : (W ∩ B).card = 0 := Nat.eq_zero_of_le_zero ((hbound W hW).trans h)
      rw [e,Nat.cast_zero,mul_zero]
    have : 0 ≤ i := hi ▸ Nat.cast_nonneg N
    linarith
  have bound : ∀ W ∈ A₁, v W ≤ N := fun W hW => hbound _ (Finset.mem_filter.mp hW).1
  have bound' : ∀ W ∈ A₂, v W ≤ N := fun W hW => hbound _ (Finset.mem_filter.mp hW).1
  obtain ⟨U,V,hU,hV,hcross,cut⟩ := gbCut A₁ A₂ y v N hpos bound bound'
  rw [hi] at cut
  have ua (W) (h : W ∈ U) : W ∈ family ∧ a ∈ W ∧ b ∉ W := by
    obtain ⟨e,_,_,l,r⟩ := Finset.mem_filter.mp (hU h)
    exact ⟨e,l,r⟩
  have vb (W) (h : W ∈ V) : W ∈ family ∧ b ∈ W ∧ a ∉ W := by
    obtain ⟨e,_,_,l,r⟩ := Finset.mem_filter.mp (hV h)
    exact ⟨e,l,r⟩
  have abg (W) (h : W ∈ G) : W ∈ family ∧ a ∈ W ∧ b ∈ W := by
    obtain ⟨e,_,_,l,r⟩ := Finset.mem_filter.mp h
    exact ⟨e,l,r⟩
  have d12 : Disjoint A₁ A₂ := by
    simp only [Finset.disjoint_left,A₁,A₂,Finset.mem_filter]; tauto
  have dg : Disjoint (A₁ ∪ A₂) G := by
    simp only [Finset.disjoint_left,A₁,A₂,G,Finset.mem_filter,Finset.mem_union]; tauto
  let cost := fun W => y W * (v W : ℝ)
  have tv : t = (∑ W ∈ A₁, cost W) + (∑ W ∈ A₂, cost W) + ∑ W ∈ G, cost W := by
    rw [← Finset.sum_union d12,← Finset.sum_union dg,← hyt]
    symm
    apply Finset.sum_subset
    · exact Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    · intro W hW hn
      by_cases e : y W = 0
      · simp [cost,e]
      by_cases e' : (W ∩ B).card = 0
      · simp [cost,v,e']
      have p := lt_of_le_of_ne (hy.1 _ hW) (Ne.symm e)
      have q := Nat.pos_of_ne_zero e'
      have h := cover W hW q
      simp only [A₁,A₂,G,Finset.mem_union,Finset.mem_filter,hW,p,q,true_and] at hn
      tauto
  have gu : ∑ W ∈ G, cost W ≤ i * ∑ W ∈ G, y W := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun W hW => ?_
    unfold cost
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hmax W (Finset.mem_filter.mp (abg W hW).1).2.2) (hy.1 _ (abg W hW).1)
  have res : t ≤ i * ((∑ W ∈ U, y W) + (∑ W ∈ V, y W) + ∑ W ∈ G, y W) := by
    rw [tv,mul_add]
    exact add_le_add cut gu
  have cap (x : ℕ) (hx : x ∈ E) (R : Finset (Finset ℕ)) (dr : Disjoint R G)
      (hr : ∀ W ∈ R, W ∈ family ∧ x ∈ W) (hg : ∀ W ∈ G, x ∈ W) :
      (∑ W ∈ R, y W) + ∑ W ∈ G, y W ≤ 1 := by
    rw [← Finset.sum_union dr]
    have sub (W) (h : W ∈ R ∪ G) : W ∈ family ∧ x ∈ W := by
      rcases Finset.mem_union.mp h with h|h
      · exact hr _ h
      · exact ⟨(abg _ h).1,hg _ h⟩
    apply le_trans _ (hy.2 x hx)
    calc
      _ = ∑ W ∈ R ∪ G, if x ∈ W then y W else 0 :=
        Finset.sum_congr rfl fun W hW => (if_pos (sub _ hW).2).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun W hW => (sub W hW).1)
        (fun W hW _ => ite_nonneg (hy.1 W hW) le_rfl)
  have posi : 0 ≤ i := hi ▸ Nat.cast_nonneg N
  refine ⟨U,V,hU,hV,?_,?_,?_,res⟩
  · by_contra! e
    have hb : b ∈ E := (Finset.mem_filter.mp (show b ∈ E.filter (fun x => w x = 1) by rw [hk];simp)).1
    have h := cap b hb V (Finset.disjoint_left.mpr fun W h k => (vb W h).2.2 (abg W k).2.1)
      (fun W h => ⟨(vb W h).1,(vb W h).2.1⟩) (fun W h => (abg W h).2.2)
    rw [e,Finset.sum_empty,zero_add] at res
    exact hit.not_ge (res.trans (mul_le_of_le_one_right posi h))
  · by_contra! e
    have ha : a ∈ E := (Finset.mem_filter.mp (show a ∈ E.filter (fun x => w x = 1) by rw [hk];simp)).1
    have h := cap a ha U (Finset.disjoint_left.mpr fun W h k => (ua W h).2.2 (abg W k).2.2)
      (fun W h => ⟨(ua W h).1,(ua W h).2.1⟩) (fun W h => (abg W h).2.1)
    rw [e,Finset.sum_empty,add_zero] at res
    exact hit.not_ge (res.trans (mul_le_of_le_one_right posi h))
  · intro X hx Y hy'
    have lx : legal X := (Finset.mem_filter.mp (ua _ hx).1).2.2
    have ly : legal Y := (Finset.mem_filter.mp (vb _ hy').1).2.2
    have nn : ¬ Disjoint X Y := by
      intro dd
      have l : legal (X ∪ Y) := by
        refine ⟨Finset.union_subset lx.1 ly.1,fun d hd => ?_⟩
        rw [Finset.sum_union dd,lx.2 d hd,ly.2 d hd,add_zero]
      have h := hmax _ l
      rw [Finset.union_inter_distrib_right,Finset.card_union_of_disjoint
        (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left dd),← hi] at h
      exact (hcross _ hx _ hy').not_ge (by exact_mod_cast h)
    obtain ⟨x,hx',hy''⟩ := Finset.not_disjoint_iff.mp nn
    exact ⟨x,lx.1 hx',fun e => (vb Y hy').2.2 (e ▸ hy''),fun e => (ua X hx).2.2 (e ▸ hx'),hx',hy''⟩
