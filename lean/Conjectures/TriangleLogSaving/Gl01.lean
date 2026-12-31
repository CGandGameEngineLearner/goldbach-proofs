import Mathlib
private lemma glTransfer (F H : Finset (Finset ℕ)) (G : Finset ℕ) (z : Finset ℕ → ℝ)
    (h : ∀ W ∈ F, (W ∩ G).Nonempty → W ∩ G ∈ H)
    (g : Finset ℕ → ℝ) (hg : g ∅ = 0) :
    (∑ V ∈ H, (∑ W ∈ F, if W ∩ G = V then z W else 0) * g V) =
      ∑ W ∈ F, z W * g (W ∩ G) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W hW
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq]
  split
  · rfl
  · rename_i hn
    rw [Finset.not_nonempty_iff_eq_empty.mp (fun e => hn (h W hW e)),hg,mul_zero]

private lemma glProject (E G B J : Finset ℕ) (M : ℕ → ℕ → ℝ)
    (hG : G ⊆ E)
    (hs : ∀ w : ℕ → ℝ, (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) →
        ∀ d ∈ J, ∑ x ∈ G, M d x * w x = 0)
    (t : ℝ) :
    let F := fun A : Finset ℕ => A.powerset.filter fun W => W.Nonempty ∧
      W ⊆ A ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
    let pack := fun (A : Finset ℕ) (z : Finset ℕ → ℝ) =>
      (∀ W ∈ F A, 0 ≤ z W) ∧
      (∀ x ∈ A, (∑ W ∈ F A, if x ∈ W then z W else 0) ≤ 1)
    (∀ z, pack G z → (∑ W ∈ F G, z W * ((W ∩ B).card:ℝ)) ≤ t) →
    ∀ z, pack E z → (∑ W ∈ F E, z W * (((W ∩ G) ∩ B).card:ℝ)) ≤ t := by
  classical
  intro F pack ht z hz
  have sub (W) (hw : W ∈ F E) (hne : (W ∩ G).Nonempty) : W ∩ G ∈ F G := by
    obtain ⟨_,_,he,h⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,hne,
      Finset.inter_subset_right,?_⟩
    have aux := hs (fun x => if x ∈ W then 1 else 0) (by
      intro d hd
      simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter]
      have he' : E.filter (fun x => x ∈ W) = W := by ext x; simp; grind
      rw [he']; exact h d hd)
    intro d hd
    specialize aux d hd
    simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter] at aux
    have eq : G.filter (fun x => x ∈ W) = W ∩ G := by ext; simp [and_comm]
    rwa [eq] at aux
  let y := fun V => ∑ W ∈ F E, if W ∩ G = V then z W else 0
  have py : pack G y := by
    constructor
    · intro V _
      exact Finset.sum_nonneg fun W hW => ite_nonneg (hz.1 W hW) le_rfl
    · intro x hx
      have aux := glTransfer (F E) (F G) G z sub (fun V => if x ∈ V then 1 else 0) (by simp)
      simp only [mul_ite,mul_one,mul_zero,Finset.mem_inter,hx,and_true] at aux
      exact aux.le.trans (hz.2 _ (hG hx))
  exact (glTransfer (F E) (F G) G z sub (fun V => ((V ∩ B).card:ℝ)) (by simp)).symm.le.trans (ht y py)

private theorem glLower (E G B J : Finset ℕ) (M : ℕ → ℕ → ℝ) (hG : G ⊆ E) (t u : ℝ) :
    let win := fun (E : Finset ℕ) (t : ℝ) =>
      let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
      let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
      let pack := fun t : Finset ℕ → ℝ =>
        (∀ W ∈ family, 0 ≤ t W) ∧
        (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
      let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
      (∃ z, pack z ∧ value z = t)
    win G t → win (E \ G) u → win E (t+u) := by
  classical
  let fam (F : Finset ℕ) := F.powerset.filter fun W =>
    W.Nonempty ∧ W ⊆ F ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  have mono (F : Finset ℕ) (h : F ⊆ E) : fam F ⊆ fam E := by
    intro W hw
    obtain ⟨_,hn,hs,hz⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hs.trans h),hn,hs.trans h,hz⟩
  let H := E \ G
  have hH : H ⊆ E := Finset.sdiff_subset
  intro win hg hh
  obtain ⟨p,⟨hp,cp⟩,vp⟩ := hg
  obtain ⟨q,⟨hq,cq⟩,vq⟩ := hh
  let ext (F : Finset ℕ) (z : Finset ℕ → ℝ) := fun W => if W ∈ fam F then z W else 0
  have sumext (F : Finset ℕ) (h : F ⊆ E) (z : Finset ℕ → ℝ) (c : Finset ℕ → ℝ) :
      (∑ W ∈ fam E, ext F z W * c W) = ∑ W ∈ fam F, z W * c W := by
    rw [← Finset.sum_subset (mono F h) (f := fun W => ext F z W * c W)
      (by intro W _ hw; simp [ext,hw])]
    exact Finset.sum_congr rfl (fun W hw => by simp [ext,hw])
  let r := fun W => ext G p W + ext H q W
  have hsum (c : Finset ℕ → ℝ) : (∑ W ∈ fam E, r W * c W) =
      (∑ W ∈ fam G, p W * c W) + ∑ W ∈ fam H, q W * c W := by
    simp only [r, add_mul, Finset.sum_add_distrib, sumext G hG, sumext H hH]
  refine ⟨r,⟨?_,?_⟩,?_⟩
  · intro W _
    apply add_nonneg
    · dsimp [ext]
      split
      · exact hp W ‹_›
      · exact le_rfl
    · dsimp [ext]
      split
      · exact hq W ‹_›
      · exact le_rfl
  · intro x hx
    have hs := hsum (fun W => if x ∈ W then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at hs
    change (∑ W ∈ fam E, if x ∈ W then r W else 0) ≤ 1
    rw [hs]
    have hz (F : Finset ℕ) (z : Finset ℕ → ℝ) (hn : x ∉ F) :
        (∑ W ∈ fam F, if x ∈ W then z W else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro W hW
      have hw : W ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
      exact ite_eq_right (fun h' => hn (hw h'))
    by_cases hm : x ∈ G
    · rw [hz H q (fun h => (Finset.mem_sdiff.mp h).2 hm),add_zero]
      exact cp _ hm
    rw [hz G p hm,zero_add]
    exact cq _ (Finset.mem_sdiff.mpr ⟨hx,hm⟩)
  · exact (hsum (fun W => ((W ∩ B).card : ℝ))).trans (congrArg₂ (· + ·) vp vq)

private theorem glSplit : (open scoped Classical in
∀ n : ℕ, ∀ P Q E : Finset ℕ, P ∪ Q ∪ E ⊆ Finset.Icc 0 n →
 Disjoint P Q → Disjoint (P ∪ Q) E → P.Nonempty → P.card = Q.card →
(∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
∀ _B : Finset ℕ, ∀ a ∈ P, ∀ b ∈ Q, ∀ m : ℕ, 0 < m →
  (∀ x ∈ P, x % m = a % m) → (∀ x ∈ Q, x % m = b % m) →
∀ G ⊆ E, (∀ x ∈ G, ∀ y ∈ E, (x+y) % m = (a+b) % m → y ∈ G) →
  (∀ x ∈ G, ∀ y ∈ E, x % m = y % m → y ∈ G) →
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
∀ w : ℕ → ℝ, (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) →
  ∀ d ∈ J, ∑ x ∈ G, M d x * w x = 0) := by
  classical
  intro n P Q E hn _ hdis _ _ ht B a _ b _ m _ hP hQ G hG hga hgb M J w hw
  obtain ⟨s, hs, ht⟩ := ht
  let C (A : Finset ℕ) (d : ℤ) (x : ℕ) :=
    ((A.filter fun p : ℕ => (x:ℤ) - p = d).card : ℝ)
  let L (d : ℤ) (x : ℕ) := C P d x - C Q (-d) x
  have ht' (d : ℤ) (x : ℕ) : C P (d+s) x = C Q d x := by
    unfold C
    congr 1
    apply Finset.card_nbij (fun p : ℕ => ((p:ℤ)+s).toNat)
    · intro p hp
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨q, hq, eq⟩ := (ht _).mp ⟨p, hp, rfl⟩
      dsimp only
      rw [eq, Int.toNat_natCast]
      exact Finset.mem_filter.mpr ⟨hq, by omega⟩
    · intro p hp p' hp' _
      have h := (Finset.mem_filter.mp hp).2
      have h' := (Finset.mem_filter.mp hp').2
      omega
    · intro q hq
      obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
      obtain ⟨p, hp, eq⟩ := (ht _).mpr ⟨q, hq, rfl⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, by omega⟩, by dsimp only; omega⟩
  have hshift (d : ℤ) (x : ℕ) : L (d+s) x = -L (-d) x := by
    unfold L
    rw [ht', ← ht' (-(d+s)), show -(d+s)+s = -d by omega, neg_neg, neg_sub]
  have hpart (A : Finset ℕ) (x : ℕ) (d : ℤ) (hd : d ≠ 0) :
      C A d x + C A (-d) x = ((A.filter fun p => Nat.dist p x = d.natAbs).card : ℝ) := by
    unfold C
    have hdisj : Disjoint (A.filter fun p : ℕ => (x:ℤ) - p = d)
        (A.filter fun p : ℕ => (x:ℤ) - p = -d) := by
      simp only [Finset.disjoint_left, Finset.mem_filter]
      intro p hp hp'
      omega
    rw [← Nat.cast_add, ← Finset.card_union_of_disjoint hdisj]
    congr 2
    ext p
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    unfold Nat.dist
    by_cases hp : p ∈ A <;> simp [hp]
    omega
  have hpart' (d : ℤ) (hd : d ≠ 0) (x : ℕ) : M d.natAbs x = L d x + L (-d) x := by
    unfold M L
    rw [← hpart P x d hd, ← hpart Q x d hd, neg_neg]
    ring
  have hb (x : ℕ) (hx : x ∈ E) := (Finset.mem_Icc.mp (hn (Finset.mem_union_right _ hx))).2
  have hL (d : ℤ) (x : ℕ) (hne : L d x ≠ 0) :
      (∃ p ∈ P, (x:ℤ) - p = d) ∨ (∃ q ∈ Q, (x:ℤ) - q = -d) := by
    by_contra! h
    have h1 : (P.filter fun p : ℕ => (x:ℤ) - p = d) = ∅ := Finset.filter_eq_empty_iff.mpr h.1
    have h2 : (Q.filter fun p : ℕ => (x:ℤ) - p = -d) = ∅ := Finset.filter_eq_empty_iff.mpr h.2
    exact hne (by simp [L, C, h1, h2])
  have hout (d : ℤ) (hd : d = 0 ∨ n < d.natAbs) (x : ℕ) (hx : x ∈ E) : L d x = 0 := by
    by_contra h
    have hnx := hb x hx
    have hxx : x ∉ P ∪ Q := Finset.disjoint_right.mp hdis hx
    rcases hL d x h with ⟨p, hp, he⟩ | ⟨p, hp, he⟩
    · have hu := Finset.mem_union_left Q hp
      have hnp := (Finset.mem_Icc.mp (hn (Finset.mem_union_left E hu))).2
      exact hxx ((show p = x by omega) ▸ hu)
    · have hu := Finset.mem_union_right P hp
      have hnp := (Finset.mem_Icc.mp (hn (Finset.mem_union_left E hu))).2
      exact hxx ((show p = x by omega) ▸ hu)
  let F (T : Finset ℕ) (d : ℤ) := ∑ x ∈ T, L d x * w x
  have hzero (d : ℤ) (hd : d = 0 ∨ n < d.natAbs) : F E d = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [hout d hd x hx, zero_mul]
  have hper : Function.Periodic (F E) s := by
    intro d
    have hsum : F E d + F E (-d) = 0 := by
      by_cases hd : d = 0 ∨ n < d.natAbs
      · rw [hzero d hd, hzero (-d) (by omega), zero_add]
      have h := hw d.natAbs (Finset.mem_Icc.mpr (by omega))
      simpa only [hpart' d (by omega), add_mul, Finset.sum_add_distrib, F] using h
    have he : F E (d+s) = -F E (-d) := by simp only [F, hshift, neg_mul, Finset.sum_neg_distrib]
    rw [he, eq_neg_of_add_eq_zero_left hsum |>.symm]
  have hall (d : ℤ) : F E d = 0 := by
    let N : ℤ := n + d.natAbs + 1
    have hn' : 0 < N := by unfold N; omega
    rw [← hper.zsmul N d, zsmul_eq_mul, Int.cast_id]
    apply hzero
    rcases lt_or_gt_of_ne hs with h | h
    · have := mul_le_mul_of_nonneg_left (show s ≤ -1 by omega) hn'.le
      unfold N at *
      omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ s by omega) hn'.le
      unfold N at *
      omega
  have hreal (d : ℤ) : F G d = 0 := by
    by_cases h : ∃ x ∈ G, L d x ≠ 0
    · obtain ⟨x, hx, hh⟩ := h
      refine Eq.trans (Finset.sum_subset hG ?_) (hall d)
      intro y hy hy'
      suffices hly : L d y = 0 by rw [hly, zero_mul]
      by_contra hny
      apply hy'
      rcases hL d x hh with ⟨p, hp, ep⟩ | ⟨p, hp, ep⟩ <;>
        rcases hL d y hny with ⟨q, hq, eq⟩ | ⟨q, hq, eq⟩
      · have hpq : Nat.ModEq m q p := (hP q hq).trans (hP p hp).symm
        exact hgb x hx y hy (hpq.add_right_cancel (by rw [show x+q = y+p by omega]))
      · apply hga x hx y hy
        rw [show x+y = p+q by omega]
        exact Nat.ModEq.add (hP p hp) (hQ q hq)
      · apply hga x hx y hy
        rw [show x+y = q+p by omega]
        exact Nat.ModEq.add (hP q hq) (hQ p hp)
      · have hpq : Nat.ModEq m q p := (hQ q hq).trans (hQ p hp).symm
        exact hgb x hx y hy (hpq.add_right_cancel (by rw [show x+q = y+p by omega]))
    · push Not at h
      exact Finset.sum_eq_zero fun x hx => by rw [h x hx, zero_mul]
  intro d hd
  have h1 := (Finset.mem_Icc.mp hd).1
  have ha := hpart' (d:ℤ) (by omega)
  rw [Int.natAbs_natCast] at ha
  simp only [ha, add_mul, Finset.sum_add_distrib]
  exact (congrArg₂ (· + ·) (hreal d) (hreal (-d))).trans (zero_add _)

private theorem glValid (M : ℕ → ℕ → ℝ) (J G E B : Finset ℕ) (hG : G ⊆ E)
    (hsplit : ∀ w : ℕ → ℝ, (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) →
      ∀ d ∈ J, ∑ x ∈ G, M d x * w x = 0) (f g : ℝ) :
    let opt := fun (E : Finset ℕ) (f : ℝ) =>
      let valid := fun w : ℕ → ℝ =>
        (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
      let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
      (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f)
    opt G f → opt (E \ G) g → opt E (f+g) := by
  intro opt hg hh
  obtain ⟨⟨u, ⟨hu, hu'⟩, huf⟩, hf⟩ := hg
  obtain ⟨⟨v, ⟨hv, hv'⟩, hvg⟩, hh⟩ := hh
  have hs (r : ℕ → ℝ) : (∑ x ∈ E, r x) = (∑ x ∈ G, r x) + ∑ x ∈ E \ G, r x := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hG]
  have hs' (r : ℕ → ℝ) : (∑ x ∈ E ∩ B, r x) =
      (∑ x ∈ G ∩ B, r x) + ∑ x ∈ (E \ G) ∩ B, r x := by
    have hd : Disjoint (G ∩ B) ((E \ G) ∩ B) :=
      Finset.disjoint_sdiff.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.sum_union hd, ← Finset.union_inter_distrib_right, Finset.union_sdiff_of_subset hG]
  constructor
  · let w := fun x => if x ∈ G then u x else v x
    have hw (x : ℕ) (hx : x ∈ G) : w x = u x := by simp [w, hx]
    have hw' (x : ℕ) (hx : x ∈ E \ G) : w x = v x := by simp [w, (Finset.mem_sdiff.mp hx).2]
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      by_cases h : x ∈ G
      · rw [hw x h]
        exact hu x h
      · have hy := Finset.mem_sdiff.mpr ⟨hx,h⟩
        rw [hw' x hy]
        exact hv x hy
    · intro d hd
      rw [hs, Finset.sum_congr rfl (fun x hx => congrArg (M d x * ·) (hw x hx)),
        Finset.sum_congr (s₁ := E \ G) rfl (fun x hx => congrArg (M d x * ·) (hw' x hx)),
        hu' d hd, hv' d hd, add_zero]
    · dsimp only at huf hvg ⊢
      rw [hs', ← huf, ← hvg]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx => hw x (Finset.mem_inter.mp hx).1)
        (Finset.sum_congr rfl fun x hx => hw' x (Finset.mem_inter.mp hx).1)
  · intro w hw
    have he := hsplit w hw.2
    dsimp only
    rw [hs']
    refine add_le_add (hf w ⟨fun x hx => hw.1 x (hG hx), he⟩)
      (hh w ⟨fun x hx => hw.1 x (Finset.mem_sdiff.mp hx).1, ?_⟩)
    intro d hd
    have he' := hw.2 d hd
    rw [hs, he d hd, zero_add] at he'
    exact he'

private theorem glLegal (M : ℕ → ℕ → ℝ) (J G E B : Finset ℕ) (hG : G ⊆ E)
    (hsplit : ∀ w : ℕ → ℝ, (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) →
      ∀ d ∈ J, ∑ x ∈ G, M d x * w x = 0) (f g : ℝ) :
    let opt := fun (E : Finset ℕ) (f : ℝ) =>
      let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
      (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = f) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ f)
    opt G f → opt (E \ G) g → opt E (f+g) := by
  intro opt hg hh
  obtain ⟨⟨u, ⟨hu, hu'⟩, huf⟩, hf⟩ := hg
  obtain ⟨⟨v, ⟨hv, hv'⟩, hvg⟩, hh⟩ := hh
  have hcard (S T : Finset ℕ) (hd : Disjoint S T) :
      (((S ∪ T) ∩ B).card : ℝ) = ((S ∩ B).card : ℝ) + ((T ∩ B).card : ℝ) := by
    rw [Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_left Finset.inter_subset_left),
      Nat.cast_add]
  constructor
  · have hd : Disjoint u v := Finset.disjoint_sdiff.mono hu hv
    refine ⟨u ∪ v, ⟨Finset.union_subset (hu.trans hG) (hv.trans Finset.sdiff_subset), ?_⟩, ?_⟩
    · intro d hd'
      rw [Finset.sum_union hd, hu' d hd', hv' d hd', add_zero]
    · rw [hcard _ _ hd, huf, hvg]
  · rintro W ⟨hw, hz⟩
    have eq (d : ℕ) (S : Finset ℕ) :
        (∑ x ∈ S, M d x * (if x ∈ W then 1 else 0)) = ∑ x ∈ S ∩ W, M d x := by
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
    have he := hsplit (fun x => if x ∈ W then 1 else 0) (by
      intro d hd
      rw [eq, Finset.inter_eq_right.mpr hw, hz d hd])
    have hl (d : ℕ) (hd : d ∈ J) : ∑ x ∈ G ∩ W, M d x = 0 := (eq d G).symm.trans (he d hd)
    have hu : (G ∩ W) ∪ ((E \ G) ∩ W) = W := by
      rw [← Finset.union_inter_distrib_right, Finset.union_sdiff_of_subset hG,
        Finset.inter_eq_right.mpr hw]
    have hd : Disjoint (G ∩ W) ((E \ G) ∩ W) :=
      Finset.disjoint_sdiff.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← hu, hcard _ _ hd]
    refine add_le_add (hf _ ⟨Finset.inter_subset_left, hl⟩)
      (hh _ ⟨Finset.inter_subset_left, ?_⟩)
    intro d h
    have hh' := hz d h
    rw [← hu, Finset.sum_union hd, hl d h, zero_add] at hh'
    exact hh'

theorem Conjectures.TriangleLogSaving.Gl01 : (open scoped Classical in
∀ n : ℕ, ∀ P Q E : Finset ℕ, P ∪ Q ∪ E ⊆ Finset.Icc 0 n →
 Disjoint P Q → Disjoint (P ∪ Q) E → P.Nonempty → P.card = Q.card →
(∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
∀ B : Finset ℕ, ∀ a ∈ P, ∀ b ∈ Q, ∀ m : ℕ, 0 < m →
  (∀ x ∈ P, x % m = a % m) → (∀ x ∈ Q, x % m = b % m) →
∀ G ⊆ E, (∀ x ∈ G, ∀ y ∈ E, (x+y) % m = (a+b) % m → y ∈ G) →
  (∀ x ∈ G, ∀ y ∈ E, x % m = y % m → y ∈ G) →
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
∀ f t i g u j : ℝ, opt G f t i → opt (E \ G) g u j →
  opt E (f+g) (t+u) (i+j)) := by
  classical
  intro n P Q E hn hpq hd hp hc ht B a ha b hb m hm hP hQ G hG hga hgb M J opt f t i g u j h1 h2
  obtain ⟨hf,hf',ht1,ht2,hi,hi'⟩ := h1
  obtain ⟨hg,hg',hu1,hu2,hj,hj'⟩ := h2
  have hs := glSplit n P Q E hn hpq hd hp hc ht B a ha b hb m hm hP hQ G hG hga hgb
  obtain ⟨v1,v2⟩ := glValid M J G E B hG hs f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
  obtain ⟨l1,l2⟩ := glLegal M J G E B hG hs i j ⟨hi,hi'⟩ ⟨hj,hj'⟩
  refine ⟨v1,v2,glLower E G B J M hG t u ht1 hu1,?_,l1,l2⟩
  intro z hz
  have hs' : ∀ w : ℕ → ℝ, (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) →
      ∀ d ∈ J, ∑ x ∈ E \ G, M d x * w x = 0 := by
    intro w hw d hd
    have e := Finset.sum_sdiff hG (f := fun x => M d x * w x)
    have he : ∑ x ∈ G, M d x * w x = 0 := hs w hw d hd
    rwa [he,add_zero,hw d hd] at e
  have h := add_le_add (glProject E G B J M hG hs t ht2 z hz)
    (glProject E (E \ G) B J M Finset.sdiff_subset hs' u hu2 z hz)
  rw [← Finset.sum_add_distrib] at h
  apply le_trans _ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro W hW
  have hw : W ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
  have he : W ∩ B = (W ∩ G ∩ B) ∪ (W ∩ (E \ G) ∩ B) := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
    grind
  have hd' : Disjoint (W ∩ G ∩ B) (W ∩ (E \ G) ∩ B) := by
    simp only [Finset.disjoint_left, Finset.mem_inter,Finset.mem_sdiff]
    grind
  rw [he,Finset.card_union_of_disjoint hd',Nat.cast_add,mul_add]
