import Mathlib

-- Adapted from our GB03 Rules and Optimize with earlier credits retained.
-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Rules with its original credits.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace TileC


private theorem oneColumn (E X : Finset ℕ) (g : Fin 4 → ℕ → ℝ)
    (hn : ∀ i, ∀ x ∈ E, 0 ≤ g i x)
    (ha : ∀ j, ∃ x ∈ E, ∀ i, g i x = if i=j then 1 else 0)
    (hp : ∀ i j : Fin 3, i ≠ j → ∃ x ∈ E, g (Fin.castSucc i) x = 1 ∧ g (Fin.castSucc j) x = 1)
    (h3 : ∃ x ∈ E, g 3 x = 2)
    (hx : X.Nonempty) (he : X ⊆ E)
    (b : Fin 4 → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hw : ∀ x ∈ E, (if x ∈ X then (1:ℝ) else 0) = ∑ i, b i * g i x) :
    ∃ i : Fin 3, X = E.filter (fun x => g (Fin.castSucc i) x = 1) := by
  have bit (j : Fin 4) : b j = 0 ∨ b j = 1 := by
    obtain ⟨x,hx,hg⟩ := ha j
    have h := hw x hx
    simp [hg] at h
    split at h <;> simp [← h]
  have bound (x : ℕ) (h : x ∈ E) : ∑ i, b i * g i x ≤ 1 := by
    rw [← hw x h]
    split <;> norm_num
  have dbl (j : Fin 4) (hj : ∃ x ∈ E, g j x = 2) : b j = 0 := by
    obtain ⟨x,h,hx'⟩ := hj
    have hle := (single_le_sum (s:=univ) (f:=fun i => b i * g i x)
      (fun i _ => mul_nonneg (hb i) (hn i x h)) (mem_univ j)).trans (bound x h)
    rw [hx'] at hle
    exact (bit j).resolve_right (by linarith)
  have classify (j : Fin 4) : b j = 0 ∨ ∃ k : Fin 3, j = Fin.castSucc k := by
    by_cases h : j.val < 3
    · exact .inr ⟨⟨j.val,h⟩,rfl⟩
    have e : j = 3 := by omega
    exact .inl (e.symm ▸ dbl 3 h3)
  have hits : ∃ i : Fin 3, b (Fin.castSucc i) = 1 := by
    by_contra! H
    have hzero (i : Fin 4) : b i = 0 := by
      rcases classify i with hz|⟨k,rfl⟩
      · exact hz
      exact (bit (Fin.castSucc k)).resolve_right (H k)
    obtain ⟨x,hx'⟩ := hx
    simpa [hx',hzero] using hw x (he hx')
  obtain ⟨i,hi⟩ := hits
  have uniq (j : Fin 4) (hj : j ≠ (Fin.castSucc i)) : b j = 0 := by
    rcases classify j with hz|⟨k,rfl⟩
    · exact hz
    have hk := hj
    refine (bit (Fin.castSucc k)).resolve_right ?_
    intro h1
    obtain ⟨x,hx',hk',hi'⟩ := hp k i (fun e => hk (congrArg Fin.castSucc e))
    have hle := (sum_le_sum_of_subset_of_nonneg (f:=fun j => b j * g j x)
      (subset_univ ({(Fin.castSucc k),(Fin.castSucc i)} : Finset (Fin 4)))
      (fun j _ _ => mul_nonneg (hb j) (hn j x hx'))).trans (bound x hx')
    rw [sum_pair hk, h1, hk', hi, hi'] at hle
    norm_num at hle
  refine ⟨i,?_⟩
  ext x
  rw [mem_filter]
  by_cases h : x ∈ E
  · have hh := hw x h
    rw [sum_eq_single_of_mem (Fin.castSucc i) (mem_univ _) (fun j _ hj => by rw [uniq j hj,zero_mul]),
      hi,one_mul] at hh
    simp [h, ← hh]
  · simp [h,show x ∉ X from mt (@he x) h]

private theorem costRules (E J : Finset ℕ) (M : ℕ → ℕ → ℝ) (g : Fin 4 → ℕ → ℝ)
   (law : ∀ w : ℕ → ℝ, (∀ x ∈ E, 0 ≤ w x) →
     ((∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) ↔
      ∃ b : Fin 4 → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ x ∈ E, w x = ∑ i, b i * g i x))
   (hn : ∀ i, ∀ x ∈ E, 0 ≤ g i x)
   (hg : ∀ i : Fin 3, ∀ x ∈ E, g (Fin.castSucc i) x = 0 ∨ g (Fin.castSucc i) x = 1)
   (hs : ∀ x ∈ E, (∑ i : Fin 3, g (Fin.castSucc i) x) ≤ 2)
   (hu : ∀ x ∈ E, g 3 x ≤ 2)
   (ha : ∀ j, ∃ x ∈ E, ∀ i, g i x = if i=j then 1 else 0)
   (h3 : ∃ x ∈ E, g 3 x = 2)
   (hp : ∀ i j : Fin 3, i ≠ j → ∃ x ∈ E, g (Fin.castSucc i) x = 1 ∧ g (Fin.castSucc j) x = 1) :
   let W := fun i : Fin 3 => E.filter (fun x => g (Fin.castSucc i) x = 1)
   let w := fun x => (g 3 x)/2
   Function.Injective W ∧
   (∀ X : Finset ℕ, (X.Nonempty ∧ X ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ X, M d x = 0) ↔ ∃ i, X = W i) ∧
   (∀ i j, i ≠ j → ¬Disjoint (W i) (W j)) ∧
   (∀ x, ¬ (x ∈ W 0 ∧ x ∈ W 1 ∧ x ∈ W 2)) ∧
   ((∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)) := by
  intro W w
  have pos (x : ℕ) (hx : x ∈ E) : 0 ≤ w x :=
    div_nonneg (hn 3 x hx) (by norm_num)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j he
    obtain ⟨x,hx,h⟩ := ha (Fin.castSucc i)
    have hw : x ∈ W i := mem_filter.mpr ⟨hx,by simp [h]⟩
    rw [he] at hw
    have hh := (mem_filter.mp hw).2
    by_contra hij
    have hne : Fin.castSucc j ≠ Fin.castSucc i := fun e => hij (Fin.ext (congrArg (Fin.val (n := 4)) e.symm))
    simp [h,hne] at hh
  · intro X
    constructor
    · rintro ⟨hx,he,hM⟩
      obtain ⟨b,hb,hw⟩ := (law (fun x => if x ∈ X then 1 else 0)
        (by intro x _; split <;> norm_num)).mp (by
          intro d hd
          simp only [mul_ite,mul_one,mul_zero,← sum_filter]
          rw [show E.filter (fun x => x ∈ X) = X by ext; simp; exact fun h => he h]
          exact hM d hd)
      exact oneColumn E X g hn ha hp h3 hx he b hb hw
    · rintro ⟨i,rfl⟩
      obtain ⟨x,hx,h⟩ := ha (Fin.castSucc i)
      refine ⟨⟨x,mem_filter.mpr ⟨hx,by simp [h]⟩⟩,filter_subset _ _,?_⟩
      have hl := (law (g (Fin.castSucc i)) (hn _)).mpr
        ⟨fun j => if j = (Fin.castSucc i) then 1 else 0,
         by intro j; by_cases hj : j = (Fin.castSucc i) <;> simp [hj], by intro x _; simp⟩
      intro d hd
      unfold W
      rw [sum_filter]
      refine Eq.trans (sum_congr rfl ?_) (hl d hd)
      intro y hy
      rcases hg i y hy with h'|h' <;> simp [h']
  · intro i j hij h
    obtain ⟨x,hx,hi,hj⟩ := hp i j hij
    exact disjoint_left.mp h (mem_filter.mpr ⟨hx,hi⟩) (mem_filter.mpr ⟨hx,hj⟩)
  · rintro x ⟨h0,h1,h2⟩
    have h := hs x (mem_filter.mp h0).1
    have ha0 : g (Fin.castSucc 0) x = 1 := (mem_filter.mp h0).2
    have ha1 : g (Fin.castSucc 1) x = 1 := (mem_filter.mp h1).2
    have ha2 : g (Fin.castSucc 2) x = 1 := (mem_filter.mp h2).2
    rw [Fin.sum_univ_three,ha0,ha1,ha2] at h
    norm_num at h
  · intro x hx
    refine ⟨pos x hx,?_⟩
    unfold w
    linarith only [hu x hx]
  · apply (law w pos).mpr
    refine ⟨![0,0,0,1/2],?_,?_⟩
    · intro i
      fin_cases i <;> norm_num
    · intro x _
      simp [w, Fin.sum_univ_succ]
      ring


-- Adapted from our GQ03 optimization, GQ10 BProfit and Values, GQ05 and GL06.
theorem optimize (E B J : Finset ℕ) (M : ℕ → ℕ → ℝ) (g : Fin 4 → ℕ → ℝ)
   (law : ∀ w : ℕ → ℝ, (∀ x ∈ E, 0 ≤ w x) →
     ((∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) ↔
      ∃ b : Fin 4 → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ x ∈ E, w x = ∑ i, b i * g i x))
   (hn : ∀ i, ∀ x ∈ E, 0 ≤ g i x)
   (hg : ∀ i : Fin 3, ∀ x ∈ E, g i.castSucc x = 0 ∨ g i.castSucc x = 1)
   (hs : ∀ x ∈ E, (∑ i : Fin 3, g i.castSucc x) ≤ 2)
   (hu : ∀ x ∈ E, g 3 x ≤ 2)
   (ha : ∀ j, ∃ x ∈ E, ∀ i, g i x = if i=j then 1 else 0)
   (hp : ∀ t : Fin 3, ∃ x ∈ E, (∀ i : Fin 3, i ≠ t → g i.castSucc x = 1) ∧ (t ≠ 2 → g 3 x = 2))
   (p q : ℝ) (h1 : 0 < p) (h2 : 4*p < q)
   (hw : ∀ i : Fin 4, (∑ x ∈ E ∩ B, g i x) = if i=3 then q else p) :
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
let fam := E.powerset.filter fun W => W.Nonempty ∧ legal W
let w := fun x => g 3 x/2
opt E (q/2) (3*p/2) p ∧
  valid w ∧ val w = q/2 ∧
  (∀ u, valid u → val u = q/2 → ∀ x ∈ E, u x = w x) ∧
  fam.card = 3 ∧ (∀ X ∈ fam, ∃ i : Fin 3, ∀ x ∈ E, (if x ∈ X then (1:ℝ) else 0) = g i.castSucc x) ∧
  (∀ i : Fin 3, ∃ X ∈ fam, ∀ x, x ∈ X ↔ x ∈ E ∧ g i.castSucc x = 1) := by
  intro opt valid val legal₀ fam w
  let W := fun i : Fin 3 => E.filter (fun x => g i.castSucc x = 1)
  have pair (i j : Fin 3) (_hij : i ≠ j) :
      ∃ x ∈ E, g i.castSucc x = 1 ∧ g j.castSucc x = 1 := by
    obtain ⟨t,ht,ht'⟩ : ∃ t : Fin 3, i ≠ t ∧ j ≠ t := by
      by_cases h : i ≠ 0 ∧ j ≠ 0
      · exact ⟨0,h⟩
      by_cases h' : i ≠ 1 ∧ j ≠ 1
      · exact ⟨1,h'⟩
      exact ⟨2,by omega,by omega⟩
    obtain ⟨x,hx,h,_⟩ := hp t
    exact ⟨x,hx,h i ht,h j ht'⟩
  obtain ⟨a,ha',hga,h3a⟩ := hp 0
  obtain ⟨c,hc,hgc,h3c⟩ := hp 1
  have h3a' := h3a (by decide)
  have h3c' := h3c (by decide)
  obtain ⟨hW,hfam,hpair,ht,hvalid⟩ :=
    costRules E J M g law hn hg hs hu ha ⟨a,ha',h3a'⟩ pair
  have hwmax : val w = q/2 := by
    unfold val w
    rw [← sum_div, hw, ite_eq_left rfl]
  have hmax (u : ℕ → ℝ) (hv : valid u) :
      val u ≤ q/2 ∧ (val u = q/2 → ∀ x ∈ E, u x = w x) := by
    obtain ⟨b,hb,rep⟩ := (law u (fun x hx => (hv.1 x hx).1)).mp hv.2
    have valEq : val u = (b 0 + b 1 + b 2)*p + b 3*q := by
      unfold val
      rw [sum_congr rfl (fun x hx => rep x (mem_inter.mp hx).1),sum_comm]
      simp only [← mul_sum,hw,Fin.sum_univ_four]
      norm_num
      ring
    have hA := (hv.1 a ha').2
    have hC := (hv.1 c hc).2
    have ea1 : g 1 a = 1 := hga 1 (by decide)
    have ea2 : g 2 a = 1 := hga 2 (by decide)
    have ec0 : g 0 c = 1 := hgc 0 (by decide)
    have ec2 : g 2 c = 1 := hgc 2 (by decide)
    rw [rep a ha',Fin.sum_univ_four,ea1,ea2,h3a'] at hA
    rw [rep c hc,Fin.sum_univ_four,ec0,ec2,h3c'] at hC
    have bd : b 0 + b 1 + b 2 ≤ 2 - 4*b 3 := by
      linarith only [hA,hC,mul_nonneg (hb 0) (hn 0 a ha'),mul_nonneg (hb 1) (hn 1 c hc),hb 2]
    have lim : b 3 ≤ 1/2 := by linarith only [bd,hb 0,hb 1,hb 2]
    have cap := mul_le_mul_of_nonneg_right bd h1.le
    constructor
    · linarith only [valEq,cap,mul_nonneg (sub_nonneg.mpr lim) (sub_nonneg.mpr h2.le)]
    intro eq x hx
    have top : b 3 = 1/2 := by
      by_contra hne
      have gap := mul_pos (sub_pos.mpr (lt_of_le_of_ne lim hne)) (sub_pos.mpr h2)
      linarith only [eq,valEq,cap,gap]
    have z0 : b 0 = 0 := by linarith only [bd,top,hb 0,hb 1,hb 2]
    have z1 : b 1 = 0 := by linarith only [bd,top,hb 0,hb 1,hb 2]
    have z2 : b 2 = 0 := by linarith only [bd,top,hb 0,hb 1,hb 2]
    rw [rep x hx,Fin.sum_univ_four,z0,z1,z2,top]
    unfold w
    ring
  change Function.Injective W at hW
  change ∀ X : Finset ℕ, (X.Nonempty ∧ X ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ X, M d x = 0) ↔ ∃ i, X = W i at hfam
  change ∀ i j, i ≠ j → ¬Disjoint (W i) (W j) at hpair
  change ∀ x, ¬ (x ∈ W 0 ∧ x ∈ W 1 ∧ x ∈ W 2) at ht
  have score (i : Fin 3) : ((W i ∩ B).card:ℝ) = p := by
    have e : (∑ x ∈ E ∩ B, g i.castSucc x) =
        (((E.filter (fun x => g i.castSucc x = 1)) ∩ B).card:ℝ) := by
      calc
        _ = ∑ x ∈ E ∩ B, if g i.castSucc x = 1 then (1:ℝ) else 0 := by
          refine sum_congr rfl fun x hx => ?_
          rcases hg i x (mem_inter.mp hx).1 with h|h <;> simp [h]
        _ = _ := by
          rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
          congr 2
          ext x
          simp [and_assoc,and_comm,and_left_comm]
    unfold W
    rw [← e, hw]
    fin_cases i <;> norm_num

  let legal := fun X : Finset ℕ => X ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ X, M d x = 0
  let family := E.powerset.filter fun X => X.Nonempty ∧ legal X
  have hwit (i) := (hfam (W i)).mpr ⟨i,rfl⟩
  have he : family = univ.image W := by
    ext X
    simp only [family,mem_filter,mem_powerset,legal,mem_image,mem_univ,true_and]
    specialize hfam X
    constructor
    · intro h
      obtain ⟨i,hi⟩ := hfam.mp h.2
      exact ⟨i,hi.symm⟩
    · rintro ⟨i,hi⟩
      have h := hfam.mpr ⟨i,hi.symm⟩
      exact ⟨h.2.1,h⟩
  have hsum (g : Finset ℕ → ℝ) :
      (∑ X ∈ family, g X) = g (W 0)+(g (W 1)+(g (W 2)+0)) := by
    rw [he,sum_image hW.injOn]
    simp [Fin.sum_univ_succ]

  refine ⟨?_,hvalid,hwmax,fun u hv => (hmax u hv).2,?_,?_,?_⟩
  · refine ⟨⟨w,hvalid,hwmax⟩,fun u hv => (hmax u hv).1,⟨fun _ => 1/2,⟨fun _ _ => by norm_num,?_⟩,?_⟩,
      ?_,⟨W 1,(hwit 1).2,score 1⟩,?_⟩
    · intro x _
      rw [hsum]
      specialize ht x
      split_ifs <;> norm_num
      grind
    · change (∑ X ∈ family, 1/2 * ((X ∩ B).card:ℝ)) = 3*p/2
      rw [hsum, score, score, score]
      norm_num
      ring
    · intro z hz
      have hp (i j) (hij : i ≠ j) : z (W i) + z (W j) ≤ 1 := by
        obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (hpair i j hij)
        have e : {W i,W j} ⊆ family := by
          rw [he]
          exact insert_subset (mem_image_of_mem W (mem_univ _))
            (singleton_subset_iff.mpr (mem_image_of_mem W (mem_univ _)))
        have h := (sum_le_sum_of_subset_of_nonneg (f := fun X => if x ∈ X then z X else 0)
          e (by intro X hX _; split; exact hz.1 X hX; exact le_rfl)).trans (hz.2 x ((hwit i).2.1 hx))
        simpa [hW.ne hij,hx,hy] using h
      change (∑ X ∈ family, z X * ((X ∩ B).card:ℝ)) ≤ 3*p/2
      rw [hsum, score, score, score]
      have h : z (W 0) + z (W 1) + z (W 2) ≤ 3/2 := by
        linarith only [hp 0 1 (by decide),hp 0 2 (by decide),hp 1 2 (by decide)]
      linarith only [mul_le_mul_of_nonneg_right h h1.le]
    · intro X hX
      rcases eq_empty_or_nonempty X with h|h
      · simp only [h,empty_inter,card_empty,Nat.cast_zero]
        linarith
      obtain ⟨j,rfl⟩ := (hfam X).mp ⟨h,hX⟩
      exact (score j).le
  · change family.card = 3
    rw [he,card_image_of_injective _ hW]
    simp
  · intro X hx
    change X ∈ family at hx
    rw [he] at hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine ⟨i,?_⟩
    intro x hx
    rcases hg i x hx with h|h <;> simp [W,hx,h]

  · intro i
    refine ⟨W i,?_,fun _ => mem_filter⟩
    change W i ∈ family
    rw [he]
    exact mem_image_of_mem W (mem_univ _)

end TileC
