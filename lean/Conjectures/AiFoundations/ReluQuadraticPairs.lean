import Mathlib

/- Quadratic width in the pair-feature dictionary.

Context includes Goldbach ai-foundations L-ai-foundations-relu-pair-feature-barrier,
L-relu-max-width-pair-faces and Jakob Paul Zimmermann, Max_Caterpillar,
https://github.com/JayPiZimmermann/Max_Caterpillar/blob/f46e7c73ff56588649416d1edb09b60d10799fc4/research/sN/best5/PROOFS.md
Independent proof via signed probes, a deletion potential and random restrictions. -/

namespace StarBound

open Finset

noncomputable section

variable {ι : Type} [DecidableEq ι]

def price (C H : Finset ι) : ℝ := if H = ∅ then 1 else (#(H ∩ C) : ℝ) / #H

theorem price_empty (C : Finset ι) : price C ∅ = 1 := by simp [price]

theorem price_nonneg (C H : Finset ι) : 0 ≤ price C H := by
  unfold price
  split <;> positivity

theorem price_total (C H : Finset ι) :
    (#H : ℝ) * price C H = #(H ∩ C) := by
  by_cases h : H = ∅
  · simp [h]
  have hp : (0:ℝ) < #H := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  rw [price,ite_eq_right h,mul_div_cancel₀ _ hp.ne']

def delta (C H : Finset ι) (i : ι) : ℝ :=
  if i ∈ H then (price C H - if i ∈ C then 1 else 0) / ((#H:ℝ)-1) else 0

theorem delta_total (C : Finset ι) {U H : Finset ι} (hs : H ⊆ U) :
    (∑ i ∈ U, delta C H i) = 0 := by
  rw [← sum_subset hs (f := delta C H) (by intro i _ hi; simp [delta,hi])]
  have e : ∀ i ∈ H, delta C H i =
      (price C H - if i ∈ C then 1 else 0) / ((#H:ℝ)-1) :=
    fun i hi => ite_eq_left hi
  rw [sum_congr rfl e,← sum_div,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,price_total,sub_self,zero_div]

theorem price_step {C H : Finset ι} (i : ι) (p : Prop) [Decidable p]
    (kill : H = {i} → i ∉ C → ¬p) :
    (if p then price C (H.erase i) else 0) ≤ price C H + delta C H i := by
  have nz : (if p then price C (H.erase i) else 0) ≤ price C (H.erase i) :=
    by split;exact le_rfl;exact price_nonneg ..
  by_cases hi : i ∈ H
  · have h := card_pos.mpr (show H.Nonempty from ⟨i,hi⟩)
    by_cases ho : #H = 1
    · have he : H = {i} := by
        obtain ⟨j,hj⟩ := card_eq_one.mp ho
        have : i = j := mem_singleton.mp (hj ▸ hi)
        rwa [this]
      by_cases hc : i ∈ C
      · apply le_trans nz
        simp [he,price,delta,hc]
      · rw [ite_eq_right (kill he hc)]
        simp [he,price,delta,hc]
    have hn : 1 < #H := by omega
    have hne : H.erase i ≠ ∅ := by
      apply nonempty_iff_ne_empty.mp
      rw [← card_pos,card_erase_of_mem hi];omega
    have hd : (0:ℝ) < #H - 1 := by
      rw [sub_pos];exact_mod_cast hn
    have he : (#((H ∩ C).erase i) : ℝ) =
        (Finset.card (H ∩ C) : ℝ) - (if i ∈ C then (1:ℝ) else 0) := by
      by_cases hc : i ∈ C
      · have he := mem_inter.mpr ⟨hi,hc⟩
        have hp := card_pos.mpr (show (H ∩ C).Nonempty from ⟨i,he⟩)
        rw [card_erase_of_mem he,Nat.cast_sub hp,Nat.cast_one,ite_eq_left hc]
      · simp [hc]
    apply le_trans nz
    conv_lhs => unfold price
    rw [delta,ite_eq_left hi,ite_eq_right hne,erase_inter,he,
      card_erase_of_mem hi,Nat.cast_sub hn.le,Nat.cast_one]
    field_simp
    linarith [price_total C H]
  · exact le_trans nz (by simp [delta,hi])

theorem price_sum {C H U : Finset ι} (hs : H ⊆ U) (p : ι → Prop) [DecidablePred p]
    (kill : ∀ i ∈ U, H = {i} → i ∉ C → ¬p i) :
    (∑ i ∈ U, if p i then price C (H.erase i) else 0) ≤ (#U:ℝ) * price C H := by
  have h := sum_le_sum (s:=U) fun i hi => price_step i (p i) (kill i hi)
  rwa [sum_add_distrib,delta_total C hs,add_zero,sum_const,nsmul_eq_mul] at h

end

end StarBound

namespace StarBound

open Finset

noncomputable section

variable {ι : Type} [DecidableEq ι]

abbrev Table (ι : Type) := ι → Finset ι → ℝ

def score (F : Table ι) (T A : Finset ι) : ℝ := ∑ i ∈ T \ A, F i A

def marks (F : Table ι) (T : Finset ι) : ℝ := ∑ i ∈ T, F i (T.erase i)

def total (F : Table ι) (T : Finset ι) (l : ℕ) : ℝ :=
  ∑ A ∈ T.powersetCard l, score F T A

theorem add_mark (F : Table ι) (T : Finset ι) (l : ℕ) :
    total F T l = ∑ B ∈ T.powersetCard (l+1), marks F B := by
  unfold total score marks
  rw [sum_sigma',sum_sigma']
  exact sum_bij'
    (fun p _ => ⟨insert p.2 p.1,p.2⟩)
    (fun p _ => ⟨p.1.erase p.2,p.2⟩)
    (by
      rintro ⟨A,i⟩ hp
      obtain ⟨ha,hi⟩ := mem_sigma.mp hp
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
      obtain ⟨ht,hn⟩ := mem_sdiff.mp hi
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset ht hs, (card_insert_of_notMem hn).trans (by rw [hc])⟩,mem_insert_self ..⟩)
    (by
      rintro ⟨B,i⟩ hp
      obtain ⟨hb,hi⟩ := mem_sigma.mp hp
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hb
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr
        ⟨(erase_subset ..).trans hs,by rw [card_erase_of_mem hi,hc,Nat.add_sub_cancel]⟩,
         mem_sdiff.mpr ⟨hs hi,notMem_erase _ _⟩⟩)
    (by
      rintro ⟨A,i⟩ hp
      have h : i ∉ A := (mem_sdiff.mp (mem_sigma.mp hp).2).2
      simp only [erase_insert h])
    (by
      rintro ⟨B,i⟩ hp
      have h : i ∈ B := (mem_sigma.mp hp).2
      simp only [insert_erase h])
    (by
      rintro ⟨A,i⟩ hp
      have h : i ∉ A := (mem_sdiff.mp (mem_sigma.mp hp).2).2
      simp only [erase_insert h])

theorem upper_count {T A : Finset ι} (hs : A ⊆ T) {r : ℕ} (hr : #A ≤ r) :
    Finset.card ((T.powersetCard r).filter (A ⊆ ·)) = (#T - #A).choose (r - #A) := by
  rw [← card_sdiff_of_subset hs,← card_powersetCard]
  refine card_bij' (fun B _ => B \ A) (fun C _ => C ∪ A) ?_ ?_ ?_ ?_
  · intro B hb
    obtain ⟨ht,ha⟩ := mem_filter.mp hb
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff ht le_rfl,by rw [card_sdiff_of_subset ha,hc]⟩
  · intro C hc
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp hc
    have hd : Disjoint C A := disjoint_left.mpr (fun i hi => (mem_sdiff.mp (ht hi)).2)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset (ht.trans sdiff_subset) hs,by rw [card_union_of_disjoint hd,hc,Nat.sub_add_cancel hr]⟩,
      subset_union_right⟩
  · exact fun B hb => sdiff_union_of_subset (mem_filter.mp hb).2
  · intro C hc
    have hs' := (mem_powersetCard.mp hc).1
    ext i
    have h : i ∈ C → i ∉ A := fun hi => (mem_sdiff.mp (hs' hi)).2
    simp only [mem_sdiff,mem_union]
    tauto

theorem count_flags (f : Finset ι → ℝ) (T : Finset ι) {a r : ℕ} (har : a ≤ r) :
    (∑ B ∈ T.powersetCard r, ∑ A ∈ B.powersetCard a, f A) =
      ((#T - a).choose (r - a) : ℝ) * ∑ A ∈ T.powersetCard a, f A := by
  have eq : ∀ B ∈ T.powersetCard r,
      B.powersetCard a = (T.powersetCard a).filter (· ⊆ B) := by
    intro B hB
    have hs := (mem_powersetCard.mp hB).1
    ext A
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.1.trans hs,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  calc
    _ = ∑ B ∈ T.powersetCard r, ∑ A ∈ T.powersetCard a, if A ⊆ B then f A else 0 := by
      refine sum_congr rfl fun B hB => ?_
      rw [eq B hB,sum_filter]
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun A hA => ?_
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
      rw [← sum_filter,sum_const,nsmul_eq_mul,upper_count hs (hc ▸ har),hc]

theorem total_edge (F : Table ι) (T : Finset ι) {m : ℕ} (hm : 2 ≤ m) :
    (∑ B ∈ T.powersetCard m, total F B 1) =
      ((#T-2).choose (m-2) : ℝ) * total F T 1 := by
  simp_rw [add_mark]
  exact count_flags (marks F) T hm

theorem count_weights (u : ι → ℝ) (T : Finset ι) {m : ℕ} (hm : 1 ≤ m) :
    (∑ A ∈ T.powersetCard m, ∑ i ∈ A, u i) =
      ((#T-1).choose (m-1) : ℝ) * ∑ i ∈ T, u i := by
  simpa [powersetCard_one] using count_flags (fun A => ∑ i ∈ A, u i) T hm

theorem complement_sum (F : Table ι) (T : Finset ι) {m : ℕ} (hm : m ≤ #T) :
    (∑ A ∈ T.powersetCard m, score F T (T \ A)) = total F T (#T-m) := by
  unfold total
  exact sum_bij' (fun A _ => T \ A) (fun B _ => T \ B)
    (by
      intro A hA
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
      exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hs,hc]⟩)
    (by
      intro B hB
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
      exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hs,hc,Nat.sub_sub_self hm]⟩)
    (fun A hA => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hA).1)
    (fun B hB => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hB).1)
    (fun _ _ => rfl)

def Fits (F : Table ι) (T : Finset ι) : Prop :=
  ∃ u : ι → ℝ, (∑ i ∈ T, u i) = 2 ∧ ∀ A ⊆ T, A.Nonempty → #A < #T →
    1 = (∑ i ∈ A, u i) + (score F T A - score F T (T \ A))

variable {F : Table ι} {T : Finset ι}

theorem Fits.eqn (h : Fits F T) {m : ℕ} (hp : 1 ≤ m) (hs : m < #T) :
    total F T m - total F T (#T-m) =
      ((#T).choose m : ℝ) - ((#T-1).choose (m-1) : ℝ) * 2 := by
  obtain ⟨u,hu,he⟩ := h
  have e := sum_congr (s₁ := T.powersetCard m) (s₂ := T.powersetCard m) rfl
    (f := fun _ => (1:ℝ))
    (g := fun A => (∑ i ∈ A, u i) + (score F T A - score F T (T \ A)))
    (fun A hA => he A (mem_powersetCard.mp hA).1
      (card_pos.mp (by rw [(mem_powersetCard.mp hA).2]; exact hp))
      (by rw [(mem_powersetCard.mp hA).2]; exact hs))
  rw [sum_const,nsmul_eq_mul,mul_one,card_powersetCard,sum_add_distrib,
    count_weights u T hp,hu,sum_sub_distrib,complement_sum F T hs.le] at e
  change _ = _ + (total F T m - _) at e
  linarith

theorem Fits.singletons (h : Fits F T) (ht : 2 ≤ #T) :
    marks F T = total F T 1 - (#T : ℝ) + 2 := by
  have e := h.eqn (m:=1) le_rfl ht
  rw [add_mark F T (#T-1),Nat.sub_add_cancel (by omega),powersetCard_self,
    sum_singleton,Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right] at e
  push_cast at e
  linarith

theorem sum_singletons (ht : #T = 5) {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ B ∈ T.powersetCard (m+1), Fits F B) :
    total F T m = ((5-2 : ℕ).choose (m+1-2) : ℝ) * total F T 1 +
      ((5 : ℕ).choose (m+1) : ℝ) * (2 - ((m+1 : ℕ) : ℝ)) := by
  have e : ∀ B ∈ T.powersetCard (m+1),
      marks F B = total F B 1 + (2 - ((m+1 : ℕ) : ℝ)) := by
    intro B hB
    have hc := (mem_powersetCard.mp hB).2
    rw [(h B hB).singletons (by omega),hc]
    ring
  rw [add_mark F T m,sum_congr rfl e,sum_add_distrib,total_edge F T (by omega),
    sum_const,nsmul_eq_mul,card_powersetCard,ht]

theorem five_obstruction (ht : #T = 5)
    (h : ∀ B ⊆ T, 3 ≤ #B → Fits F B) : False := by
  have a := sum_singletons (F := F) ht (m := 2) (by decide)
    (fun B hb => h B (mem_powersetCard.mp hb).1 (mem_powersetCard.mp hb).2.ge)
  have b := sum_singletons (F := F) ht (m := 3) (by decide)
    (fun B hb => h B (mem_powersetCard.mp hb).1 (by rw [(mem_powersetCard.mp hb).2];decide))
  have c := (h T (Subset.refl _) (by omega)).eqn (m:=2) (by decide) (by omega)
  rw [ht] at c
  norm_num [Nat.choose] at a b c
  linarith

end

end StarBound

namespace StarBound

open Finset Filter

noncomputable section

structure Row (ι : Type) where
  a : ι → ℝ
  b : ι → ι → ℝ
  symm : ∀ i j, b i j = b j i
  diag : ∀ i, b i i = 0

variable {ι : Type}

namespace Row

variable (g : Row ι) (T : Finset ι)

def val (x : ι → ℝ) : ℝ :=
  ∑ i ∈ T, (g.a i * x i + ∑ j ∈ T, g.b i j * min (x i) (x j))

def mass : ℝ := ∑ i ∈ T, (g.a i + ∑ j ∈ T, g.b i j)

def inc (i : ι) : ℝ := g.a i + 2 * ∑ j ∈ T, g.b i j

theorem val_shift (x : ι → ℝ) (t : ℝ) :
    g.val T (fun i => x i + t) = g.val T x + t * g.mass T := by
  unfold val mass
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [min_add_add_right,mul_add,sum_add_distrib,mul_sum]
  rw [show (∑ j ∈ T, g.b i j * t) = ∑ j ∈ T, t * g.b i j from
    sum_congr rfl fun _ _ => mul_comm ..]
  ring

theorem val_zero : g.val T (fun _ => 0) = 0 := by simp [val]

theorem val_const (t : ℝ) : g.val T (fun _ => t) = t * g.mass T := by
  simpa only [zero_add,val_zero] using g.val_shift T (fun _ => 0) t

theorem insert_mass [DecidableEq ι] {i : ι} (hi : i ∉ T) :
    g.mass (insert i T) = g.mass T + g.inc T i := by
  simp only [mass,inc,sum_insert hi,diag,zero_add]
  simp_rw [show ∀ x, g.b x i = g.b i x from fun x => g.symm x i]
  have e : (∑ x ∈ T, (g.a x + (g.b i x + ∑ j ∈ T, g.b x j))) =
      ∑ x ∈ T, (g.b i x + (g.a x + ∑ j ∈ T, g.b x j)) :=
    sum_congr rfl fun _ _ => add_left_comm ..
  rw [e,sum_add_distrib (f := fun x => g.b i x)]
  ring

theorem odd (x : ι → ℝ) :
    g.val T x - g.val T (fun i => -x i) =
      ∑ i ∈ T, (2*g.a i+2*(∑ j ∈ T, g.b i j))*x i := by
  have aux : (∑ i ∈ T, ∑ j ∈ T, g.b i j*x j) =
      ∑ i ∈ T, ∑ j ∈ T, g.b i j*x i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [g.symm j i]
  have e : ∀ i j, g.b i j * min (x i) (x j) - g.b i j * min (-x i) (-x j) =
      g.b i j * x i + g.b i j * x j := by
    intro i j
    rcases le_total (x i) (x j) with h|h
    · rw [min_eq_left h,min_eq_right (neg_le_neg h)]
      ring
    · rw [min_eq_right h,min_eq_left (neg_le_neg h)]
      ring
  have e' : ∀ i, (g.a i*x i + ∑ j ∈ T, g.b i j*min (x i) (x j)) -
      (g.a i*(-x i) + ∑ j ∈ T, g.b i j*min (-x i) (-x j)) =
      2*g.a i*x i + ∑ j ∈ T, g.b i j*x i + ∑ j ∈ T, g.b i j*x j := by
    intro i
    rw [add_sub_add_comm,← sum_sub_distrib]
    simp_rw [e,sum_add_distrib]
    ring
  rw [val,val,← sum_sub_distrib]
  simp_rw [e',sum_add_distrib]
  rw [aux,add_assoc,← two_mul]
  simp only [add_mul,mul_assoc,sum_mul,mul_sum,sum_add_distrib]

def freeze [DecidableEq ι] (x : ι → ℝ) (t : ℝ) (i : ι) : ℝ := if i ∈ T then x i else -t

theorem support_val {S : Finset ι} (ht : T ⊆ S) (y : ι → ℝ)
    (h : ∀ i, 0 ≤ y i) (hz : ∀ i ∉ T, y i = 0) :
    g.val S y = g.val T y := by
  rw [val,val]
  refine Eq.trans (sum_subset ht ?_).symm (sum_congr rfl fun i hi => ?_)
  · intro i _ hi
    simp only [hz i hi,mul_zero,min_eq_left (h _),sum_const_zero,add_zero]
  · congr 1
    exact (sum_subset ht fun j _ hj => by rw [hz j hj,min_eq_right (h i),mul_zero]).symm

theorem val_freeze [DecidableEq ι] {S : Finset ι} (ht : T ⊆ S) (x : ι → ℝ) :
    ∀ᶠ t : ℝ in atTop, g.val S (freeze T x t) =
      t * (g.mass T - g.mass S) + g.val T x := by
  filter_upwards [(eventually_all_finset T).mpr (fun i _ => eventually_ge_atTop (-x i))]
    with t h
  let y := fun i => freeze T x t i + t
  have hz : ∀ i ∉ T, y i = 0 := fun i hi => by simp [y,freeze,hi]
  have hp : ∀ i, 0 ≤ y i := by
    intro i
    by_cases hi : i ∈ T
    · simp only [y,freeze,ite_eq_left hi]
      linarith [h i hi]
    · rw [hz i hi]
  have he : g.val T y = g.val T (fun i => x i + t) := by
    unfold val
    refine sum_congr rfl fun i hi => ?_
    simp only [y,freeze,ite_eq_left hi]
    congr 1
    exact sum_congr rfl fun j hj => by rw [ite_eq_left hj]
  have e := g.support_val T ht y hp hz
  rw [he,val_shift] at e
  rw [val_shift] at e
  linarith

def Flat : Prop := ∀ i ∈ T, ∀ j ∈ T, g.b i j = 0

def Hub (c : ι) : Prop :=
  (∀ i ∈ T, i ≠ c → ∀ j ∈ T, j ≠ c → g.b i j = 0) ∧
  (∀ i ∈ T, i ≠ c → g.a i + 2*g.b i c = 0)

def Small : Prop := g.Flat T ∨ ∃ c ∈ T, g.Hub T c

variable {g T} {S : Finset ι}

theorem Flat.val_eq (h : g.Flat S) (ht : T ⊆ S) (x : ι → ℝ) :
    g.val T x = ∑ i ∈ T, g.a i * x i := by
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_zero (fun j hj => by rw [h i (ht hi) j (ht hj),zero_mul]),add_zero]

theorem Hub.flat {c : ι} (h : g.Hub S c) (ht : T ⊆ S) (hc : c ∉ T) :
    g.Flat T := by
  intro i hi j hj
  exact h.1 i (ht hi) (ne_of_mem_of_not_mem hi hc) j (ht hj) (ne_of_mem_of_not_mem hj hc)

variable [DecidableEq ι] {c : ι}

theorem Hub.hinge (h : g.Hub S c) (ht : T ⊆ S) (hc : c ∈ T) (x : ι → ℝ) :
    g.val T x = g.a c*x c + ∑ i ∈ T, g.a i * max 0 (x i - x c) := by
  have e : (∑ i ∈ T, ∑ j ∈ T, g.b i j * min (x i) (x j)) =
      ∑ i ∈ T, 2*g.b i c*min (x i) (x c) := by
    calc
      _ = ∑ i ∈ T, ∑ j ∈ T,
          ((if j = c then g.b i c * min (x i) (x c) else 0) +
           (if i = c then g.b j c * min (x j) (x c) else 0)) := by
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        by_cases ei : i = c
        · subst i
          simp [g.symm c j, min_comm (x c) (x j),diag]
        by_cases ej : j = c
        · simp [ei,ej]
        simp [ei,ej,h.1 i (ht hi) ei j (ht hj) ej]
      _ = _ := by
        simp only [sum_add_distrib]
        rw [sum_comm (f := fun i j => if i = c then g.b j c * min (x j) (x c) else (0:ℝ))]
        simp only [sum_ite_eq',hc,ite_true,← two_mul,mul_sum,mul_assoc]
  rw [val,sum_add_distrib,e,← sum_add_distrib,
    ← sum_ite_eq' T c (fun i => g.a i * x i) |>.trans (ite_eq_left hc),← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  by_cases ei : i = c
  · simp [ei,diag]
  rw [ite_eq_right ei,zero_add,show 2*g.b i c = -g.a i from by linarith [h.2 i (ht hi) ei]]
  rcases le_total (x i) (x c) with a|a
  · rw [min_eq_left a,max_eq_left (sub_nonpos.mpr a)]
    ring
  · rw [min_eq_right a,max_eq_right (sub_nonneg.mpr a)]
    ring

theorem Hub.zero (h : g.Hub S c) (ht : T ⊆ S) (hc : c ∈ T) :
    g.mass T = g.a c := by
  have e := h.hinge ht hc (fun _ => 1)
  simpa [val_const] using e

end Row

end

end StarBound

namespace StarBound

open Finset

noncomputable section

variable {ι κ : Type} [DecidableEq ι]

def probe (A : Finset ι) (i : ι) : ℝ := if i ∈ A then 1 else 0

def Profile (T : Finset ι) (F : Table ι) (f : (ι → ℝ) → ℝ) : Prop :=
  (∀ i, F i ∅ = 0) ∧ ∃ u : ι → ℝ, ∀ A ⊆ T,
    f (probe A) - f (fun i => -probe A i) =
      (∑ i ∈ A, u i) + (score F T A - score F T (T \ A))

variable {T S : Finset ι} {f g : (ι → ℝ) → ℝ} {F G : Table ι}

theorem Profile.add (a : Profile T F f) (b : Profile T G g) :
    Profile T (fun i A => F i A + G i A) (fun x => f x + g x) := by
  obtain ⟨af,u,hu⟩ := a
  obtain ⟨bg,v,hv⟩ := b
  refine ⟨fun i => by simp [af,bg],fun i => u i + v i,fun A hA => ?_⟩
  simp only [add_sub_add_comm,hu A hA,hv A hA,score,sum_add_distrib]
  ring

theorem Profile.scale (a : Profile T F f) (v : ℝ) :
    Profile T (fun i A => v * F i A) (fun x => v * f x) := by
  obtain ⟨af,u,hu⟩ := a
  refine ⟨fun i => by simp [af],fun i => v * u i,fun A hA => ?_⟩
  rw [← mul_sub,hu A hA]
  simp only [score,← mul_sum]
  ring

theorem profile_sum (K : Finset κ) (R : κ → Table ι) (u : κ → (ι → ℝ) → ℝ)
    (h : ∀ k ∈ K, Profile T (R k) (u k)) :
    Profile T (fun i A => ∑ k ∈ K, R k i A) (fun x => ∑ k ∈ K, u k x) := by
  choose! v hv using fun k hk => (h k hk).2
  refine ⟨fun i => sum_eq_zero fun k hk => (h k hk).1 i,fun i => ∑ k ∈ K, v k i,fun A hA => ?_⟩
  rw [← sum_sub_distrib]
  rw [sum_congr rfl (fun k hk => hv k hk A hA)]
  simp only [sum_add_distrib,sum_sub_distrib,score]
  rw [sum_comm (s := A),sum_comm (s := T \ A),sum_comm (s := T \ (T \ A))]

def IsTop (T : Finset ι) (x : ι → ℝ) (r : ℝ) : Prop :=
  ∃ i ∈ T, (∀ j ∈ T, x j ≤ x i) ∧ r = x i

omit [DecidableEq ι] in

theorem IsTop.unique {x : ι → ℝ} {r s : ℝ} (a : IsTop T x r) (b : IsTop T x s) : r = s := by
  obtain ⟨i,hi,h,eq⟩ := a
  obtain ⟨j,hj,k,eq'⟩ := b
  rw [eq,eq']
  exact le_antisymm (k i hi) (h j hj)

theorem Profile.fits (a : Profile T F f) (ht : T.Nonempty)
    (h : ∀ x, IsTop T x (f x)) : Fits F T := by
  obtain ⟨af,u,hu⟩ := a
  have up : ∀ A ⊆ T, A.Nonempty → f (probe A) = 1 := by
    rintro A hs ⟨i,hi⟩
    exact (h _).unique ⟨i,hs hi,fun j _ => by simp [probe,hi];split <;> norm_num,
      by simp [probe,hi]⟩
  refine ⟨u,?_,fun A hs hp hc => ?_⟩
  · obtain ⟨i,hi⟩ := ht
    have lo : f (fun j => -probe T j) = -1 :=
      (h _).unique ⟨i,hi,fun j hj => by simp [probe,hj,hi],by simp [probe,hi]⟩
    have e := hu T (Subset.refl _)
    rw [up T (Subset.refl _) ⟨i,hi⟩,lo] at e
    simp [score,af] at e
    linarith
  · obtain ⟨i,hi,hni⟩ := exists_mem_notMem_of_card_lt_card hc
    have lo : f (fun j => -probe A j) = 0 :=
      (h _).unique ⟨i,hi,fun j _ => by simp [probe,hni];split <;> norm_num,
        by simp [probe,hni]⟩
    simpa only [up A hs hp,lo,sub_zero] using hu A hs

theorem sum_probe (u : ι → ℝ) {A : Finset ι} (h : A ⊆ T) :
    (∑ i ∈ T, u i * probe A i) = ∑ i ∈ A, u i := by
  rw [← sum_subset h (f := fun i => u i * probe A i) (by
    intro i _ hi
    simp [probe,hi])]
  exact sum_congr rfl fun i hi => by simp [probe,hi]

namespace Row

variable (d : Row ι)

theorem raw_profile (T : Finset ι) : Profile T (fun _ _ => 0) (d.val T) := by
  refine ⟨fun _ => rfl,fun i => 2*d.a i + 2*(∑ j ∈ T, d.b i j),fun A hA => ?_⟩
  rw [d.odd,sum_probe _ hA]
  simp [score]

def gate (T : Finset ι) (x : ι → ℝ) : ℝ :=
  if d.mass T = 0 then max 0 (d.val T x) else 0

def leaves (c : ι) (i : ι) (A : Finset ι) : ℝ :=
  if i = c then max 0 (∑ j ∈ A, d.a j) else 0

theorem leaves_empty (c i : ι) : d.leaves c i ∅ = 0 := by simp [leaves]

theorem leaves_score (T A : Finset ι) (c : ι) :
    score (d.leaves c) T A = if c ∈ T \ A then max 0 (∑ j ∈ A, d.a j) else 0 := by
  simp [score,leaves]

variable {d} {c : ι}

theorem Flat.profile (h : d.Flat T) {F : Table ι} (he : ∀ i, F i ∅ = 0)
    (hz : ∀ A, score F T A = 0) : Profile T F (d.gate T) := by
  refine ⟨he,fun i => if d.mass T = 0 then d.a i else 0,fun A hA => ?_⟩
  by_cases hd : d.mass T = 0
  · simp only [gate,hd,ite_true,h.val_eq (Subset.refl _),mul_neg,sum_neg_distrib,hz,sub_self,
      sum_probe d.a hA,add_zero]
    rcases le_total (0:ℝ) (∑ i ∈ A, d.a i) with hu|hu
    · rw [max_eq_right hu,max_eq_left (neg_nonpos.mpr hu),sub_zero]
    · rw [max_eq_left hu,max_eq_right (neg_nonneg.mpr hu)]
      ring
  · simp [gate,hd,hz]

theorem Hub.profile (h : d.Hub S c) (hc : c ∈ S) (hd : d.mass S = 0)
    (ht : T ⊆ S) : Profile T (d.leaves c) (d.gate T) := by
  by_cases hm : c ∈ T
  · have h0 : d.a c = 0 := (h.zero (Subset.refl _) hc).symm.trans hd
    have hf : d.mass T = 0 := (h.zero ht hm).trans h0
    have eq : ∀ x, d.gate T x =
        max 0 (∑ i ∈ T, d.a i * max 0 (x i - x c)) := fun x => by
      simp [gate,hf,h.hinge ht hm,h0]
    refine ⟨d.leaves_empty c,fun _ => 0,fun A hA => ?_⟩
    rw [eq,eq,leaves_score,leaves_score,Finset.sdiff_sdiff_eq_self hA]
    by_cases ha : c ∈ A
    · have e : ∀ i ∈ T, max 0 (probe A i - probe A c) = 0 ∧
          max 0 (-probe A i - -probe A c) = probe (T \ A) i := by
        intro i hi
        by_cases hai : i ∈ A <;> norm_num [probe,ha,hi,hai]
      rw [sum_congr rfl (fun i hi => congrArg (d.a i * ·) (e i hi).1),
        sum_congr rfl (fun i hi => congrArg (d.a i * ·) (e i hi).2),
        sum_probe _ sdiff_subset]
      simp [ha]
    · have e : ∀ i ∈ T, max 0 (probe A i - probe A c) = probe A i ∧
          max 0 (-probe A i - -probe A c) = 0 := by
        intro i _
        by_cases hai : i ∈ A <;> norm_num [probe,ha,hai]
      rw [sum_congr rfl (fun i hi => congrArg (d.a i * ·) (e i hi).1),
        sum_congr rfl (fun i hi => congrArg (d.a i * ·) (e i hi).2),sum_probe _ hA]
      simp [hm,ha]
  · exact (h.flat ht hm).profile (d.leaves_empty c) fun A => by simp [leaves_score,hm]

theorem Small.profile (hs : d.Small S) (hd : d.mass S = 0) :
    ∃ F : Table ι, ∀ T ⊆ S, Profile T F (d.gate T) := by
  rcases hs with h|⟨c,hc,h⟩
  · refine ⟨fun _ _ => 0,fun T ht => ?_⟩
    have he : d.Flat T := fun i hi j hj => h i (ht hi) j (ht hj)
    exact he.profile (fun _ => rfl) (fun _ => by simp [score])
  · exact ⟨d.leaves c,fun _ ht => h.profile hc hd ht⟩

end Row

variable [Fintype κ]

def Mix (p : κ → Row ι) (a v : κ → ℝ) (T : Finset ι) (K : Finset κ) (x : ι → ℝ) :=
  (∑ k, a k * (p k).val T x) + ∑ k ∈ K, v k * max 0 ((p k).val T x)

def Reps (p : κ → Row ι) (v : κ → ℝ) (S : Finset ι) (K : Finset κ) : Prop :=
  (∀ k ∈ K, (p k).mass S = 0) ∧
  ∃ a : κ → ℝ, ∀ x, IsTop S x (Mix p a v S K x)

def keep (p : κ → Row ι) (K : Finset κ) (T : Finset ι) :=
  K.filter fun k => (p k).mass T = 0

omit [DecidableEq ι] [Fintype κ] in

theorem keep_mem {p : κ → Row ι} {K : Finset κ} {T : Finset ι} {k : κ} :
    k ∈ keep p K T ↔ k ∈ K ∧ (p k).mass T = 0 := mem_filter

theorem profile_barrier {p : κ → Row ι} {v : κ → ℝ} {K : Finset κ} (hn : #S = 5)
    (hd : ∀ k ∈ K, (p k).mass S = 0)
    (h : ∀ T ⊆ S, 3 ≤ #T → Reps p v T (keep p K T))
    (hs : ∀ k ∈ K, (p k).Small S) : False := by
  classical
  have he : ∀ k, ∃ W : Table ι, k ∈ K → ∀ T ⊆ S, Profile T W ((p k).gate T) := by
    intro k
    by_cases hk : k ∈ K
    · obtain ⟨W,hW⟩ := (hs k hk).profile (hd k hk)
      exact ⟨W,fun _ => hW⟩
    exact ⟨fun _ _ => 0,fun e => False.elim (hk e)⟩
  choose W hw using he
  refine five_obstruction (F := fun i A => ∑ k ∈ K, v k * W k i A)
    hn (fun T ht hn => ?_)
  obtain ⟨_,a,ha⟩ := h T ht hn
  have hr := profile_sum (T:=T) univ (fun k i A => a k * 0)
    (fun k x => a k * (p k).val T x) (fun k _ => ((p k).raw_profile T).scale (a k))
  have hab := profile_sum (T:=T) K (fun k i A => v k * W k i A)
    (fun k x => v k * (p k).gate T x) (fun k hk => (hw k hk T ht).scale (v k))
  have b := hr.add hab
  simp only [mul_zero,sum_const_zero,zero_add] at b ⊢
  apply b.fits (card_pos.mp (by omega))
  intro x
  simpa only [Mix,keep,sum_filter,Row.gate,mul_ite,mul_zero] using ha x

end

end StarBound

namespace StarBound

open Finset Filter

noncomputable section

theorem clip_line (x y : ℝ) (hx : 0 < x) :
    ∀ᶠ t : ℝ in atTop, 0 ≤ t * x + y := by
  filter_upwards [eventually_ge_atTop (-y/x)] with t ht
  linarith [(div_le_iff₀ hx).mp ht]

theorem scalar_offset(x y : ℝ) :
    ∀ᶠ t : ℝ in atTop, max 0 (t*x+y) = t * max 0 x +
      ((if 0 < x then y else 0) + if x = 0 then max 0 y else 0) := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · filter_upwards [clip_line _ (-y) (neg_pos.mpr hx)] with t ht
    rw [max_eq_left (by linarith : t*x+y ≤ 0),max_eq_left hx.le,
      ite_eq_right hx.not_gt,ite_eq_right hx.ne]
    ring
  · simp [hx]
  · filter_upwards [clip_line _ y hx] with t ht
    rw [max_eq_right ht,max_eq_right hx.le,ite_eq_left hx,ite_eq_right hx.ne']
    ring

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {S T : Finset ι} {K : Finset κ} {p : κ → Row ι} {a v : κ → ℝ}

def move (a v s : κ → ℝ) (K : Finset κ) (k : κ) :=
  a k + if k ∈ K ∧ 0 < s k then v k else 0

theorem mix_limit (p : κ → Row ι) (S T : Finset ι) (a v s : κ → ℝ) (K : Finset κ)
    (x : ι → ℝ) (y : ℝ → ι → ℝ)
    (e : ∀ k, ∀ᶠ t : ℝ in atTop,
       (p k).val S (y t) = t * s k + (p k).val T x) :
    ∀ᶠ t : ℝ in atTop, Mix p a v S K (y t) =
      t * ((∑ k, a k * s k) + ∑ k ∈ K, v k * max 0 (s k)) +
        Mix p (move a v s K) v T (K.filter (fun k => s k = 0)) x := by
  filter_upwards [eventually_all.mpr e,
    eventually_all.mpr (fun k => scalar_offset (s k) ((p k).val T x))] with t ht he
  have q : (∑ k, move a v s K k * (p k).val T x) =
      (∑ k, a k * (p k).val T x) +
       ∑ k ∈ K, v k * (if 0 < s k then (p k).val T x else 0) := by
    simp only [move,add_mul,sum_add_distrib]
    congr 1
    rw [← sum_filter_of_ne (s:=univ) (p:=fun k => k ∈ K) (by
      intro k _ hn
      by_contra h
      simp [h] at hn)]
    simp only [filter_mem_eq_inter,univ_inter]
    exact sum_congr rfl fun k hk => by simp [hk,ite_mul,mul_ite]
  unfold Mix
  rw [q,mul_add, mul_sum, mul_sum,sum_filter]
  have e₁ : (∑ k, a k * (p k).val S (y t)) =
      (∑ k, t * (a k * s k)) + ∑ k, a k * (p k).val T x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [ht];ring
  have e₂ : (∑ k ∈ K, v k * max 0 ((p k).val S (y t))) =
      (∑ k ∈ K, t * (v k * max 0 (s k))) +
      (∑ k ∈ K, v k * (if 0 < s k then (p k).val T x else 0)) +
      ∑ k ∈ K, if s k = 0 then v k * max 0 ((p k).val T x) else 0 := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [ht,he,mul_add,mul_add]
    simp only [mul_ite,mul_zero]
    ring
  rw [e₁,e₂]
  ring

theorem descend {s : κ → ℝ} {c : ℝ}
    (hs : ∀ k ∈ K, s k = 0 ↔ (p k).mass T = 0)
    (h : ∀ x : ι → ℝ, ∃ r : ℝ, IsTop T x r ∧ ∃ y : ℝ → ι → ℝ,
      (∀ᶠ t : ℝ in atTop, Mix p a v S K (y t) = t*c+r) ∧
      ∀ k, ∀ᶠ t : ℝ in atTop, (p k).val S (y t) = t*s k + (p k).val T x) :
    Reps p v T (keep p K T) := by
  refine ⟨fun _ hk => (keep_mem.mp hk).2,move a v s K,fun x => ?_⟩
  obtain ⟨r,hr,y,hy,he⟩ := h x
  have hm := mix_limit p S T a v s K x y he
  have e : K.filter (fun k => s k = 0) = keep p K T := filter_congr hs
  rw [e] at hm
  obtain ⟨t,ht⟩ := eventually_atTop.1 (hy.and hm)
  have e₁ := (ht t le_rfl).1.symm.trans (ht t le_rfl).2
  have hp : t ≤ t+1 := by linarith
  have e₂ := (ht (t+1) hp).1.symm.trans (ht (t+1) hp).2
  have hv : Mix p (move a v s K) v T (keep p K T) x = r := by
    linear_combination -(t+1)*e₁ + t*e₂
  rwa [hv]

theorem initial (hp : S.Nonempty) (h : ∀ x, IsTop S x (Mix p a v S K x)) :
    Reps p v S (keep p K S) := by
  apply descend (a:=a) (S:=S) (s:=fun k => (p k).mass S) (c:=1) (fun _ _ => Iff.rfl)
  intro x
  obtain ⟨i,hi,he⟩ := exists_max_image S x hp
  refine ⟨x i,⟨i,hi,he,rfl⟩,fun t j => x j+t,Eventually.of_forall (fun t => ?_),fun k =>
    Eventually.of_forall (fun t => ?_)⟩
  · exact (h _).unique ⟨i,hi,fun j hj => add_le_add_left (he j hj) _,by ring⟩
  · rw [Row.val_shift,add_comm]

variable [DecidableEq ι]

theorem Reps.restrict (h : Reps p v S K) (ht : T ⊆ S) (hp : T.Nonempty) :
    Reps p v T (keep p K T) := by
  obtain ⟨hz,a,ha⟩ := h
  apply descend (a:=a) (S:=S) (s:=fun k => (p k).mass T - (p k).mass S)
    (c:=0) (fun k hk => by rw [hz k hk,sub_zero])
  intro x
  obtain ⟨i,hi,he⟩ := exists_max_image T x hp
  refine ⟨x i,⟨i,hi,he,rfl⟩,Row.freeze T x,?_,fun k => (p k).val_freeze T ht x⟩
  filter_upwards [eventually_ge_atTop (-x i)] with t hti
  apply (ha _).unique
  refine ⟨i,ht hi,fun j _ => ?_,by simp [Row.freeze,hi]⟩
  by_cases hj : j ∈ T
  · simpa [Row.freeze,hj,hi] using he j hj
  · simp only [Row.freeze,ite_eq_left hi,ite_eq_right hj]
    linarith

theorem Reps.large (h : Reps p v S K) (hn : #S = 5) :
    ∃ k ∈ K, ¬(p k).Small S := by
  by_contra! hs
  exact profile_barrier (v:=v) hn h.1 (fun _ ht hb =>
    h.restrict ht (card_pos.mp (by omega))) hs

end

end StarBound

namespace StarBound

open Finset

noncomputable section

variable {ι : Type} [DecidableEq ι]

def fee (C D : Finset ι) (c : ι) (T U : Finset ι) : ℝ :=
  if c ∈ T ∧ (T ∩ D).Nonempty then
    (if (T ∩ C.erase c).Nonempty then 1 else price C (U ∩ D))
  else 0

theorem fee_nonneg (C D : Finset ι) (c : ι) (T U : Finset ι) : 0 ≤ fee C D c T U := by
  unfold fee
  split_ifs <;> first | exact price_nonneg .. | norm_num

def pairBill (c : ι) (B T : Finset ι) : ℝ :=
  ∑ i ∈ B, if ({c,i} : Finset ι) ⊆ T then (1:ℝ) else 0

theorem bill_nonneg (c : ι) (B T : Finset ι) : 0 ≤ pairBill c B T := by
  exact sum_nonneg fun _ _ => by split <;> norm_num

variable {c : ι} {R C D T U : Finset ι}

theorem bill_one (hc : c ∈ T) (hit : (T ∩ D).Nonempty) :
    1 ≤ pairBill c D T := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨ht,hd⟩ := mem_inter.mp hi
  have h := single_le_sum (s:=D)
    (f:=fun j => if ({c,j}:Finset ι) ⊆ T then (1:ℝ) else 0)
    (fun _ _ => by split <;> norm_num) hd
  rwa [ite_eq_left (show ({c,i}:Finset ι) ⊆ T from insert_subset hc (singleton_subset_iff.mpr ht))] at h

def count5 (R : Finset ι) : ℝ := ((#R-2).choose 3 : ℝ)

omit [DecidableEq ι] in

theorem count5_nonneg (R : Finset ι) : 0 ≤ count5 R := by unfold count5;positivity

theorem bill_sum (hc : c ∉ D) (R : Finset ι) :
    (∑ T ∈ R.powersetCard 5, pairBill c D T) ≤ (#D : ℝ) * count5 R := by
  unfold pairBill
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  have hn : c ≠ i := by rintro rfl;contradiction
  by_cases hs : ({c,i} : Finset ι) ⊆ R
  · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,
      upper_count hs (by rw [card_pair hn];decide),card_pair hn]
    exact le_rfl
  · rw [sum_eq_zero]
    · exact count5_nonneg R
    · intro T ht
      exact ite_eq_right fun h => hs (h.trans (mem_powersetCard.mp ht).1)

theorem price_bound (C : Finset ι) (hd : D ⊆ R) (ht : #T = 5) (hp : D.Nonempty) :
    price C ((R \ T) ∩ D) ≤ 6 * ((#C:ℝ) + 1) / #D := by
  have eq : (R \ T) ∩ D = D \ T := by
    ext i
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hd h.1,h.2⟩,h.1⟩⟩
  have hd' : (0:ℝ) < #D := by exact_mod_cast card_pos.mpr hp
  have le : (#D:ℝ) ≤ #(D \ T) + (5:ℝ) := by
    have e := card_sdiff_add_card_inter D T
    have hl : #(D ∩ T) ≤ 5 := ht ▸ card_le_card inter_subset_right
    exact_mod_cast (show #D ≤ #(D \ T) + 5 from by omega)
  rw [eq,price,le_div_iff₀ hd']
  split
  next he =>
    rw [he,card_empty,Nat.cast_zero] at le
    linarith [Nat.cast_nonneg (α:=ℝ) #C]
  next he =>
    have ho : (1:ℝ) ≤ #(D \ T) := by
      exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr he) : 1 ≤ _)
    have hc : (#((D \ T) ∩ C):ℝ) ≤ #C := by exact_mod_cast card_le_card inter_subset_right
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ)< #(D \ T))]
    calc
      _ ≤ (#C:ℝ) * (6 * #(D \ T)) :=
        mul_le_mul hc (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith

theorem fee_sum (C : Finset ι) (hc : c ∉ D) (hd : D ⊆ R) :
    (∑ T ∈ R.powersetCard 5, fee C D c T (R \ T)) ≤
      7 * ((#C:ℝ)+1) * count5 R := by
  let b := 6 * ((#C:ℝ)+1) / (#D:ℝ)
  have hb : 0 ≤ b := by unfold b;positivity
  have hp : b * (#D:ℝ) ≤ 6 * ((#C:ℝ)+1) := by
    by_cases he : D = ∅
    · simp [he];positivity
    · exact le_of_eq (div_mul_cancel₀ _ (by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he) : (#D:ℝ) ≠ 0))
  calc
    _ ≤ ∑ T ∈ R.powersetCard 5, (pairBill c (C.erase c) T + b * pairBill c D T) := by
      refine sum_le_sum fun T hT => ?_
      unfold fee
      split
      next hh =>
        split
        next hi =>
          exact le_add_of_le_of_nonneg (bill_one hh.1 hi)
            (mul_nonneg hb (bill_nonneg ..))
        next _ =>
          obtain ⟨i,hi⟩ := hh.2
          have hu : D.Nonempty := ⟨i,(mem_inter.mp hi).2⟩
          exact le_add_of_nonneg_of_le (bill_nonneg ..)
            (le_trans (price_bound C hd (mem_powersetCard.mp hT).2 hu)
              (le_mul_of_one_le_right hb (bill_one hh.1 hh.2)))
      next _ =>
        exact add_nonneg (bill_nonneg ..) (mul_nonneg hb (bill_nonneg ..))
    _ ≤ (#(C.erase c):ℝ) * count5 R + b * ((#D:ℝ) * count5 R) := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add (bill_sum (notMem_erase _ _) R) (mul_le_mul_of_nonneg_left (bill_sum hc R) hb)
    _ ≤ _ := by
      rw [← mul_assoc b,← add_mul]
      apply mul_le_mul_of_nonneg_right _ (count5_nonneg R)
      have e : (#(C.erase c):ℝ) ≤ #C := by exact_mod_cast card_le_card (erase_subset c C)
      linarith

namespace Row

def Covers (g : Row ι) (C R : Finset ι) := ∀ i ∈ R, i ∉ C → ∀ j ∈ R, j ∉ C → g.b i j = 0

def danger (g : Row ι) (C R : Finset ι) (c : ι) : Finset ι :=
  R.filter fun i => i ≠ c ∧ (i ∈ C ∨ g.a i + 2*g.b i c ≠ 0)

def cost (g : Row ι) (C R T U : Finset ι) : ℝ :=
  ∑ c ∈ C, fee C (g.danger C R c) c T U

variable (g : Row ι)

theorem cost_nonneg (C R T U : Finset ι) : 0 ≤ g.cost C R T U :=
  sum_nonneg fun _ _ => fee_nonneg ..

theorem cost_total (C R : Finset ι) :
    (∑ T ∈ R.powersetCard 5, g.cost C R T (R \ T)) ≤
      7 * ((#C:ℝ)+1) * #C * count5 R := by
  unfold cost
  rw [sum_comm,mul_right_comm _ (#C:ℝ),mul_comm _ (#C:ℝ),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun c _ => fee_sum C (by simp [danger]) (filter_subset _ _)

variable {g}

theorem not_small (h : g.Covers C R) (ht : T ⊆ R) (hs : ¬g.Small T) :
    1 ≤ g.cost C R T ∅ := by
  have hn : ∃ c ∈ C, c ∈ T := by
    by_contra! he
    exact hs (.inl fun i hi j hj => h i (ht hi) (fun e => he i e hi) j (ht hj) (fun e => he j e hj))
  obtain ⟨c,hc,hm⟩ := hn
  have hd : (T ∩ g.danger C R c).Nonempty := by
    by_contra hh
    have hu : ∀ i ∈ T, i ≠ c → i ∉ C ∧ g.a i + 2*g.b i c = 0 := by
      intro i hi hi'
      by_contra! he
      exact hh ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨ht hi,hi',or_iff_not_imp_left.mpr he⟩⟩⟩
    exact hs (.inr ⟨c,hm,fun i hi ei j hj ej =>
      h i (ht hi) (hu i hi ei).1 j (ht hj) (hu j hj ej).1,fun i hi ei => (hu i hi ei).2⟩)
  have he : fee C (g.danger C R c) c T ∅ = 1 := by
    simp [fee,hm,hd,price_empty]
  exact he.symm.le.trans (single_le_sum (f:=fun c => fee C (g.danger C R c) c T ∅)
    (fun _ _ => fee_nonneg ..) hc)

theorem last_leaf (h : g.Covers C R) (htR : T ⊆ R) (hu : U ⊆ R) (hd : Disjoint T U)
    (hz : g.mass (T ∪ U) = 0) {c : ι} (hc : c ∈ T)
    (he : ¬(T ∩ C.erase c).Nonempty)
    (i : ι) (hi : i ∈ U) (heq : U ∩ g.danger C R c = {i}) (hn : i ∉ C) :
    g.mass (T ∪ U.erase i) ≠ 0 := by
  have ht : i ∉ T := disjoint_right.mp hd hi
  have hh : i ∈ g.danger C R c :=
    (mem_inter.mp (show i ∈ U ∩ g.danger C R c by rw [heq];simp)).2
  have hnz := (mem_filter.mp hh).2.2.resolve_left hn
  have eq : (∑ j ∈ T ∪ U.erase i, g.b i j) = g.b i c := by
    refine sum_eq_single_of_mem c (mem_union_left _ hc) ?_
    intro j hj ej
    apply h i (hu hi) hn j ((union_subset htR ((erase_subset i U).trans hu)) hj)
    intro hm
    rcases mem_union.mp hj with ht|hj
    · exact he ⟨j,mem_inter.mpr ⟨ht,mem_erase.mpr ⟨ej,hm⟩⟩⟩
    obtain ⟨hji,hju⟩ := mem_erase.mp hj
    have hmem : j ∈ U ∩ g.danger C R c :=
      mem_inter.mpr ⟨hju,mem_filter.mpr ⟨hu hju,ej,Or.inl hm⟩⟩
    rw [heq] at hmem
    exact hji (mem_singleton.mp hmem)
  have hii : i ∉ T ∪ U.erase i := by simp [ht]
  have hu' : T ∪ U = insert i (T ∪ U.erase i) := by
    rw [← union_insert,insert_erase hi]
  rw [hu',g.insert_mass _ hii,inc,eq] at hz
  intro hb
  exact hnz (by linarith)

theorem cost_step (h : g.Covers C R) (htR : T ⊆ R) (hu : U ⊆ R) (hd : Disjoint T U)
    (hz : g.mass (T ∪ U) = 0) :
    (∑ i ∈ U, if g.mass (T ∪ U.erase i) = 0 then g.cost C R T (U.erase i) else 0) ≤
      (#U : ℝ) * g.cost C R T U := by
  unfold cost
  rw [← sum_filter,sum_comm,mul_sum]
  refine sum_le_sum fun c _ => ?_
  by_cases h₁ : c ∈ T ∧ (T ∩ g.danger C R c).Nonempty
  · by_cases h₂ : (T ∩ C.erase c).Nonempty
    · simp only [fee,ite_eq_left h₁,ite_eq_left h₂,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_le_card (filter_subset _ _)
    · simp only [fee,ite_eq_left h₁,ite_eq_right h₂,erase_inter]
      rw [sum_filter]
      exact price_sum inter_subset_left _ (last_leaf h htR hu hd hz h₁.1 h₂)
  · simp [fee,h₁]

end Row

end

end StarBound

namespace StarBound

open Finset

noncomputable section

variable {ι κ : Type} [DecidableEq ι] [Fintype κ]

variable {p : κ → Row ι} {v : κ → ℝ} {K : Finset κ}

variable {R T U S : Finset ι} {C : κ → Finset ι}

omit [DecidableEq ι] in

theorem Row.Small.mono {g : Row ι} (h : g.Small R) (ht : T ⊆ R) : g.Small T := by
  rcases h with he|⟨c,_,h⟩
  · exact .inl fun i hi j hj => he i (ht hi) j (ht hj)
  by_cases hc : c ∈ T
  · exact .inr ⟨c,hc,fun i hi ei j hj ej => h.1 i (ht hi) ei j (ht hj) ej,
      fun i hi ei => h.2 i (ht hi) ei⟩
  exact .inl (h.flat ht hc)

def paid (p : κ → Row ι) (R : Finset ι) (K : Finset κ) := by
  classical
  exact K.filter fun k => ¬(p k).Small R

omit [DecidableEq ι] [Fintype κ] in

theorem paid_mem {k : κ} :
    k ∈ paid p R K ↔ k ∈ K ∧ ¬(p k).Small R := by
  classical
  exact mem_filter

omit [DecidableEq ι] [Fintype κ] in

theorem paid_keep (p : κ → Row ι) (R T : Finset ι) (K : Finset κ) :
    paid p R (keep p K T) = keep p (paid p R K) T := by
  classical
  ext k
  simp only [paid_mem,keep_mem]
  tauto

def budget (p : κ → Row ι) (K : Finset κ) (C : κ → Finset ι) (R T U : Finset ι) : ℝ :=
  ∑ k ∈ paid p R K, (p k).cost (C k) R T U

theorem budget_step (rep : Reps p v (T ∪ U) K)
    (cov : ∀ k ∈ K, (p k).Covers (C k) R) (ht : T ⊆ R) (hu : U ⊆ R) (hd : Disjoint T U) :
    (∑ i ∈ U, budget p (keep p K (T ∪ U.erase i)) C R T (U.erase i)) ≤
      (#U:ℝ) * budget p K C R T U := by
  unfold budget
  simp_rw [paid_keep]
  unfold keep
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun k hk => Row.cost_step (cov k (paid_mem.mp hk).1) ht hu hd (rep.1 k (paid_mem.mp hk).1)

variable [DecidableEq κ]

theorem budget_lower (ht : T ⊆ R) (hn : #T = 5) (hu : U ⊆ R) (hd : Disjoint T U)
    (rep : Reps p v (T ∪ U) K) (cov : ∀ k ∈ K, (p k).Covers (C k) R) :
    1 ≤ budget p K C R T U := by
  induction U using Finset.strongInductionOn generalizing K with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with he | he
    · subst U
      rw [union_empty] at rep
      obtain ⟨k,hk,hb⟩ := rep.large hn
      exact (Row.not_small (cov k hk) ht hb).trans
        (single_le_sum (f:=fun k => (p k).cost (C k) R T ∅)
          (fun k _ => Row.cost_nonneg ..) (paid_mem.mpr ⟨hk,fun e => hb (e.mono ht)⟩))
    · have h : (∑ _ ∈ U, (1:ℝ)) ≤
          ∑ i ∈ U, budget p (keep p K (T ∪ U.erase i)) C R T (U.erase i) := by
        refine sum_le_sum fun i hi => ih _ (erase_ssubset hi) ((erase_subset i U).trans hu)
          (Disjoint.mono_right (erase_subset i U) hd) ?_ ?_
        · exact rep.restrict (union_subset_union (Subset.refl _) (erase_subset i U))
            (Nonempty.mono subset_union_left (card_pos.mp (by omega)))
        · exact fun k hk => cov k (keep_mem.mp hk).1
      have h' := h.trans (budget_step rep cov ht hu hd)
      rw [sum_const,nsmul_eq_mul] at h'
      exact le_of_mul_le_mul_left h' (by exact_mod_cast card_pos.mpr he)

theorem budget_all (rep : Reps p v R K) (cov : ∀ k ∈ K, (p k).Covers (C k) R) :
    ((#R).choose 5 : ℝ) ≤
      (∑ k ∈ paid p R K, 7 * ((#(C k):ℝ)+1) * #(C k)) * count5 R := by
  calc
    _ = ∑ _ ∈ R.powersetCard 5, (1:ℝ) := by simp
    _ ≤ ∑ T ∈ R.powersetCard 5, budget p K C R T (R \ T) := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨hs,hn⟩ := mem_powersetCard.mp hT
      exact budget_lower hs hn sdiff_subset disjoint_sdiff_self_right
        (by rwa [union_sdiff_of_subset hs]) cov
    _ ≤ _ := by
      unfold budget
      rw [sum_comm,sum_mul]
      exact sum_le_sum fun k _ => (p k).cost_total (C k) R

namespace Row

variable (g : Row ι) (S : Finset ι)

def rank : ℕ := sInf {m : ℕ | ∃ C : Finset ι, g.Covers C S ∧ #C = m}

omit [DecidableEq ι] in

theorem least_cover : ∃ C : Finset ι, g.Covers C S ∧ #C = g.rank S := by
  have e : {m : ℕ | ∃ C : Finset ι, g.Covers C S ∧ #C = m}.Nonempty :=
    ⟨#S,S,fun _ hi hn => False.elim (hn hi),rfl⟩
  exact Nat.sInf_mem e

variable {g S}

omit [DecidableEq ι] in

theorem rank_le {C : Finset ι} (h : g.Covers C S) : g.rank S ≤ #C :=
  Nat.sInf_le (s:={m : ℕ | ∃ B : Finset ι, g.Covers B S ∧ #B = m}) ⟨C,h,rfl⟩

omit [DecidableEq ι] in

theorem rank_mono (g : Row ι) (hs : T ⊆ S) : g.rank T ≤ g.rank S := by
  obtain ⟨C,hc,e⟩ := g.least_cover S
  rw [← e]
  exact rank_le (fun i hi ai j hj aj => hc i (hs hi) ai j (hs hj) aj)

omit [DecidableEq ι] in

theorem rank_edge (h : 0 < g.rank S) : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ g.b i j ≠ 0 := by
  by_contra! he
  have e : g.Covers ∅ S := by
    intro i hi _ j hj _
    by_cases hi' : i = j
    · rw [hi',diag]
    exact he i hi j hj hi'
  exact h.not_ge (rank_le e)

theorem rank_pair (g : Row ι) (i j : ι) (S : Finset ι) :
    g.rank S ≤ g.rank ((S.erase i).erase j) + 2 := by
  obtain ⟨C,hc,h⟩ := g.least_cover ((S.erase i).erase j)
  have sub (k : ι) (hk : k ∈ S) (hn : k ∉ insert i (insert j C)) :
      k ∈ (S.erase i).erase j ∧ k ∉ C := by
    simp only [mem_erase,mem_insert] at *
    tauto
  have cov : g.Covers (insert i (insert j C)) S := by
    intro a ha na b hb nb
    exact hc a (sub a ha na).1 (sub a ha na).2 b (sub b hb nb).1 (sub b hb nb).2
  have h₁ := card_insert_le i (insert j C)
  have h₂ := card_insert_le j C
  have h₃ := rank_le cov
  omega

end Row

def energy (p : κ → Row ι) (S : Finset ι) (K : Finset κ) : ℝ :=
  ∑ k ∈ paid p S K, ((p k).rank S : ℝ)^2

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in

theorem energy_nonneg (p : κ → Row ι) (S : Finset ι) (K : Finset κ) :
    0 ≤ energy p S K := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in

theorem choose_five (R : Finset ι) (h : 5 ≤ #R) :
    20 * ((#R).choose 5 : ℝ) = (#R:ℝ) * (#R-1 : ℝ) * count5 R := by
  have h₀ := Nat.add_one_mul_choose_eq (#R-2) 3
  have h₁ := Nat.add_one_mul_choose_eq (#R-1) 4
  rw [show #R-2+1 = #R-1 by omega] at h₀
  rw [show #R-1+1 = #R by omega] at h₁
  have e : ((#R-1:ℕ):ℝ)=(#R:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [← e]
  unfold count5
  exact_mod_cast (show 20 * (#R).choose 5 = #R * (#R-1) * (#R-2).choose 3 by
    rw [mul_assoc,h₀,← mul_assoc,h₁]
    ring)

theorem Reps.energy_bound (rep : Reps p v R K) (hn : 5 ≤ #R) :
    (#R:ℝ)^2 ≤ 350 * energy p R K := by
  choose C hc he using fun k => (p k).least_cover R
  have a := budget_all rep (C:=C) (fun k _ => hc k)
  have b : (∑ k ∈ paid p R K, 7 * ((#(C k):ℝ)+1) * #(C k)) ≤ 14 * energy p R K := by
    rw [energy,mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [he]
    rcases Nat.eq_zero_or_pos ((p k).rank R) with h|h
    · simp [h]
    have hl : (1:ℝ) ≤ (p k).rank R := by exact_mod_cast h
    nlinarith
  have hc' : 0 < count5 R := by
    unfold count5
    exact_mod_cast Nat.choose_pos (show 3 ≤ #R-2 by omega)
  have e : (#R:ℝ)*(#R-1:ℝ) ≤ 280 * energy p R K := by
    apply le_of_mul_le_mul_right _ hc'
    rw [← choose_five R hn]
    have m := a.trans (mul_le_mul_of_nonneg_right b hc'.le)
    linarith
  have hn' : (5:ℝ) ≤ #R := by exact_mod_cast hn
  nlinarith

end

end StarBound

namespace StarBound

open Finset Function

open scoped BigOperators

noncomputable section

variable {ι α : Type} [DecidableEq ι] [Fintype ι] [Fintype α] [Nonempty α]

theorem resample (f : (ι → α) → ℝ) (i : ι) :
    (𝔼 ω, f ω) = 𝔼 ω, 𝔼 x, f (update ω i x) := by
  let s := fun p : (ι → α) × α => (update p.1 i p.2,p.1 i)
  have hs : Involutive s := fun p => by simp [s]
  let e : ((ι → α) × α) ≃ ((ι → α) × α) := ⟨s,s,hs,hs⟩
  have he : (𝔼 p : (ι → α) × α, f p.1) =
      𝔼 p : (ι → α) × α, f (update p.1 i p.2) :=
    expect_equiv e (fun _ => by simp) (fun p _ => congrArg f (congrArg Prod.fst (hs p)).symm)
  rw [← univ_product_univ,expect_product' _ _ (fun p _ => f p),
    expect_product' _ _ (fun p x => f (update p i x))] at he
  simpa only [Fintype.expect_const] using he

theorem resample_pair (f : (ι → α) → ℝ) (i j : ι) :
    (𝔼 ω, f ω) = 𝔼 ω, 𝔼 x, 𝔼 y, f (update (update ω i x) j y) := by
  rw [resample f j]
  exact resample _ i

variable {d : ℕ} [NeZero d]

def red (S : Finset ι) (ω : ι → Fin d) := S.filter fun i => ω i = 0

def rest (S : Finset ι) (ω : ι → Fin d) := S.filter fun i => ω i ≠ 0

theorem zero_color (i : ι) :
    (𝔼 ω : ι → Fin d, if ω i = 0 then (1:ℝ) else 0) = 1 / d := by
  rw [resample _ i]
  have h : (𝔼 x : Fin d, if x = 0 then (1:ℝ) else 0) = 1/d := by
    rw [Fintype.expect_eq_sum_div_card]; simp
  simp only [update_self,h,Fintype.expect_const]

theorem rest_mean (S : Finset ι) :
    (𝔼 ω : ι → Fin d, (#(rest S ω):ℝ)) = (#S:ℝ) * (1 - 1 / d) := by
  have e : ∀ ω : ι → Fin d, (#(rest S ω):ℝ) =
      ∑ i ∈ S, ((1:ℝ) - if ω i = 0 then 1 else 0) := by
    intro ω
    simp only [rest,ne_eq,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [eq_sub_iff_add_eq,← Nat.cast_add,add_comm,card_filter_add_card_filter_not]
  simp_rw [e]
  rw [expect_sum_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun i _ => by rw [expect_sub_distrib,zero_color,Fintype.expect_const]

theorem expose (i j : ι) (hij : i ≠ j) (f : (ι → Fin d) → ℝ)
    (hf : ∀ ω x y, f (update (update ω i x) j y) = f ω) :
    (𝔼 ω : ι → Fin d, if ω i = 0 ∧ ω j = 0 then f ω else 0) =
      (𝔼 ω, f ω) / (d : ℝ)^2 := by
  rw [resample_pair _ i j,expect_div]
  apply expect_congr rfl
  intro ω _
  simp only [update_of_ne hij,update_self,hf]
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [Fintype.expect_eq_sum_div_card]
  simp [ite_and,sq]
  rw [← sum_div,div_div]
  simp

namespace Row

open scoped Classical

def miss (g : Row ι) (S : Finset ι) (ω : ι → Fin d) : ℝ :=
  if g.Flat (red S ω) then 1 else 0

variable {S : Finset ι} {g : Row ι}

theorem avoid_edge {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (hb : g.b i j ≠ 0) :
    (𝔼 ω : ι → Fin d, g.miss S ω) ≤
      (1 - 1 / (d:ℝ)^2) * (𝔼 ω : ι → Fin d, g.miss ((S.erase i).erase j) ω) := by
  let T := (S.erase i).erase j
  have he : ∀ (ω : ι → Fin d) x y,
      g.miss T (update (update ω i x) j y) = g.miss T ω := by
    intro ω x y
    have h : red T (update (update ω i x) j y) = red T ω := by
      unfold red
      apply filter_congr
      intro k hk
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hk
      rw [update_of_ne h₁,update_of_ne (mem_erase.mp h₂).1]
    rw [miss,h,miss]
  calc
    _ ≤ 𝔼 ω : ι → Fin d, (g.miss T ω -
        if ω i = 0 ∧ ω j = 0 then g.miss T ω else 0) := by
      refine expect_le_expect fun ω _ => ?_
      by_cases ha : ω i = 0 ∧ ω j = 0
      · have hn : ¬g.Flat (red S ω) :=
          fun h => hb (h i (mem_filter.mpr ⟨hi,ha.1⟩) j (mem_filter.mpr ⟨hj,ha.2⟩))
        simp [ha,miss,hn]
      rw [ite_eq_right ha,sub_zero]
      have hs : red T ω ⊆ red S ω := filter_subset_filter _
        ((erase_subset j _).trans (erase_subset i _))
      have hh : g.Flat (red S ω) → g.Flat (red T ω) :=
        fun h a h₁ b h₂ => h a (hs h₁) b (hs h₂)
      unfold miss
      split_ifs <;> norm_num
      tauto
    _ = _ := by
      rw [expect_sub_distrib,expose i j hij _ he]
      unfold T
      ring

theorem miss_rate (g : Row ι) (S : Finset ι) (r : ℕ) (h : 2*r ≤ g.rank S) :
    (𝔼 ω : ι → Fin d, g.miss S ω) * ((d:ℝ)^2 + r) ≤ (d:ℝ)^2 := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  have hp : (1:ℝ) ≤ (d:ℝ)^2 := by nlinarith
  induction r generalizing S with
  | zero =>
    have hz : (𝔼 ω : ι → Fin d, g.miss S ω) ≤ 1 :=
      expect_le (univ_nonempty) fun ω _ => by unfold miss; split <;> norm_num
    simpa using mul_le_mul_of_nonneg_right hz (sq_nonneg (d:ℝ))
  | succ r ih =>
    obtain ⟨i,hi,j,hj,hij,hb⟩ := rank_edge (show 0 < g.rank S by omega)
    have h₁ := g.rank_pair i j S
    have h₂ := ih _ (by omega : 2*r ≤ g.rank ((S.erase i).erase j))
    have h₃ := avoid_edge (d:=d) hi hj hij hb
    have h₄ : 0 ≤ (𝔼 ω : ι → Fin d, g.miss ((S.erase i).erase j) ω) :=
      expect_nonneg fun ω _ => by unfold miss; split <;> norm_num
    refine le_trans (mul_le_mul_of_nonneg_right h₃ (by positivity)) ?_
    rw [mul_comm (1 - _), mul_assoc]
    apply le_trans _ h₂
    refine mul_le_mul_of_nonneg_left ?_ h₄
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) r]

theorem miss_half (g : Row ι) (S : Finset ι) (h : 2*d^2 ≤ g.rank S) :
    (𝔼 ω : ι → Fin d, g.miss S ω) ≤ 1/2 := by
  have e := miss_rate (d:=d) g S _ h
  push_cast at e
  have hp : (0:ℝ) < d := by exact_mod_cast (NeZero.pos d)
  apply le_of_mul_le_mul_right _ (show 0 < (d:ℝ)^2 by positivity)
  linarith

end Row

def middle (S : Finset ι) (ω : ι → Fin d) (β : ι → Bool) :=
  S.filter fun i => ω i ≠ 0 ∨ β i = true

omit [Fintype ι] [DecidableEq ι] in

theorem rest_mid (S : Finset ι) (ω : ι → Fin d) (β : ι → Bool) :
    rest S ω ⊆ middle S ω β :=
  fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, Or.inl (mem_filter.mp hi).2⟩

omit [Fintype ι] in

theorem middle_insert {S : Finset ι} {ω : ι → Fin d} {i : ι} (hi : i ∈ red S ω)
    (β : ι → Bool) :
    middle S ω (update β i true) = insert i (middle S ω (update β i false)) := by
  obtain ⟨hs,hz⟩ := mem_filter.mp hi
  ext j
  by_cases hj : j = i
  · simp [middle,hj,hs]
  simp [middle,hj]

omit [Fintype ι] in

theorem mass_square (g : Row ι) (A : Finset ι) (i j : ι)
    (hi : i ∉ A) (hj : j ∉ A) (hne : i ≠ j) :
    g.mass (insert i (insert j A)) - g.mass (insert j A) -
      g.mass (insert i A) + g.mass A = 2 * g.b i j := by
  rw [g.insert_mass _ (show i ∉ insert j A by simp [hi,hne]),g.insert_mass A hi,
    Row.inc,Row.inc,sum_insert hj]
  ring

omit [Fintype ι] in

theorem mid_four (g : Row ι) {S : Finset ι} {ω : ι → Fin d} {i j : ι}
    (hi : i ∈ red S ω) (hj : j ∈ red S ω) (hn : i ≠ j) (hb : g.b i j ≠ 0)
    (β : ι → Bool) :
    (𝔼 x, 𝔼 y, if g.mass (middle S ω (update (update β i x) j y)) = 0
        then (1:ℝ) else 0) ≤ 3/4 := by
  let A := middle S ω (update (update β i false) j false)
  have hi' : i ∉ A := by simp [A,middle,hn,(mem_filter.mp hi).2]
  have hj' : j ∉ A := by simp [A,middle,(mem_filter.mp hj).2]
  have he : middle S ω (update (update β i true) j false) = insert i A := by
    rw [update_comm hn,middle_insert hi,update_comm (Ne.symm hn)]
  have hsq := mass_square g A i j hi' hj' hn
  have hk : g.mass (insert j (insert i A)) ≠ 0 ∨ g.mass (insert j A) ≠ 0 ∨
      g.mass (insert i A) ≠ 0 ∨ g.mass A ≠ 0 := by
    rw [insert_comm]
    by_contra! h
    apply hb
    linarith [h.1,h.2.1,h.2.2.1,h.2.2.2]
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool,
    middle_insert hj,he]
  change (((if g.mass (insert j (insert i A)) = 0 then (1:ℝ) else 0) +
    (if g.mass (insert i A) = 0 then 1 else 0)) / ↑(2:ℕ) +
    ((if g.mass (insert j A) = 0 then 1 else 0) +
    (if g.mass A = 0 then 1 else 0)) / ↑(2:ℕ)) / ↑(2:ℕ) ≤ _
  split_ifs <;> norm_num
  tauto

namespace Row

open scoped Classical

def checkMid (g : Row ι) (S : Finset ι) (ω : ι → Fin d) (β : ι → Bool) : ℝ :=
  if g.mass (middle S ω β) = 0 then 1 else 0

theorem mid_rate (g : Row ι) (S : Finset ι) (ω : ι → Fin d) :
    (𝔼 β, g.checkMid S ω β) ≤ 3/4 + g.miss S ω * (1/4) := by
  by_cases h : g.Flat (red S ω)
  · rw [miss,ite_eq_left h]
    exact expect_le univ_nonempty (fun β _ => by unfold checkMid;split <;> norm_num)
  rw [miss,ite_eq_right h,zero_mul,add_zero]
  unfold Flat at h
  push Not at h
  obtain ⟨i,hi,j,hj,hb⟩ := h
  have hn : i ≠ j := fun e => hb (by rw [e,g.diag])
  rw [resample_pair _ i j]
  exact expect_le univ_nonempty fun β _ => mid_four g hi hj hn hb β

theorem mid_large (g : Row ι) (S : Finset ι) (hr : 2*d^2 ≤ g.rank S) :
    (𝔼 ω : ι → Fin d, 𝔼 β, g.checkMid S ω β) ≤ 7/8 := by
  have h := expect_le_expect (s := univ) fun ω _ => g.mid_rate S (d:=d) ω
  rw [expect_add_distrib, Fintype.expect_const,← expect_mul] at h
  linarith [miss_half g S hr]

theorem rank_loss (g : Row ι) (S : Finset ι) :
    (𝔼 ω : ι → Fin d, 𝔼 β, g.checkMid S ω β * (g.rank S : ℝ)^2) ≤
      7/8 * (g.rank S : ℝ)^2 + (d:ℝ)^4 / 2 := by
  simp_rw [← expect_mul]
  by_cases hr : 2*d^2 ≤ g.rank S
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (mid_large g S hr) (sq_nonneg _)) (by positivity)
  have hr' : (g.rank S:ℝ) ≤ 2 * (d:ℝ)^2 := by exact_mod_cast le_of_not_ge hr
  have he : (𝔼 ω : ι → Fin d, 𝔼 β, g.checkMid S ω β) ≤ 1 :=
    expect_le univ_nonempty fun ω _ =>
      expect_le univ_nonempty fun β _ => by unfold checkMid;split <;>norm_num
  apply le_trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  have hq := pow_le_pow_left₀ (by positivity) hr' 2
  linarith

end Row

end

end StarBound

namespace StarBound

open Finset

open scoped BigOperators

noncomputable section

variable {ι κ : Type}

variable {p : κ → Row ι} {K L : Finset κ} {T S : Finset ι}

theorem paid_mono (p : κ → Row ι) (hs : T ⊆ S) (hk : L ⊆ K) :
    paid p T L ⊆ paid p S K := by
  intro k he
  obtain ⟨hl,hp⟩ := paid_mem.mp he
  exact paid_mem.mpr ⟨hk hl,fun e => hp (e.mono hs)⟩

variable [DecidableEq ι] [Fintype ι]

variable {d : ℕ} [NeZero d]

def nextRows (p : κ → Row ι) (S : Finset ι) (K : Finset κ)
    (ω : ι → Fin d) (β : ι → Bool) :=
  keep p (keep p K (middle S ω β)) (rest S ω)

omit [DecidableEq ι] [Fintype ι] in

theorem next_subset (p : κ → Row ι) (S : Finset ι) (K : Finset κ)
    (ω : ι → Fin d) (β : ι → Bool) :
    nextRows p S K ω β ⊆ K := (filter_subset _ _).trans (filter_subset _ _)

omit [DecidableEq ι] [Fintype ι] in

theorem energy_next (p : κ → Row ι) (S : Finset ι) (K : Finset κ)
    (ω : ι → Fin d) (β : ι → Bool) :
    energy p (rest S ω) (nextRows p S K ω β) ≤
      ∑ k ∈ paid p S K, (p k).checkMid S ω β * ((p k).rank S:ℝ)^2 := by
  have hs : rest S ω ⊆ S := filter_subset _ _
  have hk := next_subset p S K ω β
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (paid_mono p hs hk) (fun k _ _ => ?_))
  · refine sum_le_sum fun k h => ?_
    have he := (keep_mem.mp (keep_mem.mp (paid_mem.mp h).1).1).2
    rw [Row.checkMid,ite_eq_left he,one_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (p k).rank_mono hs) _
  · unfold Row.checkMid
    split <;> positivity

theorem energy_mean (p : κ → Row ι) (S : Finset ι) (K : Finset κ) :
    (𝔼 ω : ι → Fin d, 𝔼 β, energy p (rest S ω) (nextRows p S K ω β)) ≤
      7/8 * energy p S K + #(paid p S K) * ((d:ℝ)^4 / 2) := by
  have h := expect_le_expect (s:=univ) (fun ω _ =>
    expect_le_expect (s:=univ) (fun β _ => energy_next p S K (d:=d) ω β))
  simp_rw [expect_sum_comm] at h
  refine le_trans h ?_
  unfold energy
  rw [mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_le_sum fun k _ => Row.rank_loss (p k) S

theorem size_mean (S : Finset ι) :
    (1 - 2 / (d:ℝ)) * (#S:ℝ)^2 ≤
      𝔼 ω : ι → Fin d, (#(rest S ω):ℝ)^2 := by
  have h := expect_le_expect (s:=univ) (fun ω _ =>
    show 2*(#S:ℝ)*(#(rest S (ω : ι → Fin d)):ℝ) - (#S:ℝ)^2 ≤ (#(rest S ω):ℝ)^2 from
      by nlinarith [sq_nonneg ((#S:ℝ)-#(rest S ω))])
  rw [expect_sub_distrib,← mul_expect,rest_mean,Fintype.expect_const] at h
  convert h using 1
  ring

variable [Fintype κ] [DecidableEq κ] {v : κ → ℝ}

def Bound (p : κ → Row ι) (v : κ → ℝ) (a b : ℝ) : Prop :=
  ∀ (S : Finset ι) (K : Finset κ) (q : ℝ), 1 ≤ q → (#(paid p S K) : ℝ) ≤ q →
    Reps p v S K → (#S:ℝ)^2 ≤ a * energy p S K + b*q

omit [Fintype ι] in

theorem basic (p : κ → Row ι) (v : κ → ℝ) : Bound p v 350 16 := by
  intro S K q hq _ rep
  by_cases hs : 5 ≤ #S
  · linarith [rep.energy_bound hs]
  have h : (#S:ℝ) ≤ 4 := by exact_mod_cast (by omega : #S ≤ 4)
  nlinarith [energy_nonneg p S K,Nat.cast_nonneg (α:=ℝ) #S]

omit [Fintype ι] in

theorem Bound.restrict {a b : ℝ} (h : Bound p v a b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (rep : Reps p v S K) {q : ℝ} (hq : 1 ≤ q) (hk : (#(paid p S K):ℝ) ≤ q)
    (ω : ι → Fin d) (β : ι → Bool) :
    (#(rest S ω) : ℝ)^2 ≤ a * energy p (rest S ω) (nextRows p S K ω β) + b*q := by
  rcases (rest S ω).eq_empty_or_nonempty with ht|ht
  · rw [ht,card_empty,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
    exact add_nonneg (mul_nonneg ha (energy_nonneg ..)) (mul_nonneg hb (by linarith))
  have hs := rest_mid S ω β
  have h' := (rep.restrict (filter_subset _ _) (ht.mono hs)).restrict hs ht
  refine h _ _ _ hq ?_ h'
  refine le_trans ?_ hk
  exact_mod_cast card_le_card (paid_mono p (show rest S ω ⊆ S from filter_subset _ _)
    (next_subset p S K ω β))

theorem Bound.damp {a b : ℝ} (h : Bound p v a b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (rep : Reps p v S K) {q : ℝ} (hq : 1 ≤ q) (hk : (#(paid p S K):ℝ) ≤ q)
    (d : ℕ) [NeZero d] :
    (1 - 2/(d:ℝ)) * (#S:ℝ)^2 ≤
      (7/8*a)*energy p S K + (b + a*(d:ℝ)^4/2)*q := by
  have e := expect_le_expect (s:=univ) (fun ω _ =>
    expect_le_expect (s:=univ) (fun β _ => h.restrict ha hb rep hq hk (ω : ι → Fin d) β))
  simp_rw [expect_add_distrib,Fintype.expect_const,← mul_expect] at e
  have he := energy_mean p S K (d:=d)
  have he' := he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (by positivity)))
  have hh := (size_mean (d:=d) S).trans e
  apply le_trans (hh.trans (add_le_add (mul_le_mul_of_nonneg_left he' ha) le_rfl))
  exact le_of_eq (by ring)

theorem Bound.improve {a b u w : ℝ} (h : Bound p v a b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (d : ℕ) [NeZero d] (hd : 0 < 1 - 2/(d:ℝ))
    (hu : 7/8*a ≤ (1 - 2/(d:ℝ))*u)
    (hw : b + a*(d:ℝ)^4/2 ≤ (1 - 2/(d:ℝ))*w) :
    Bound p v u w := by
  intro S K q hq hk rep
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add,← mul_assoc,← mul_assoc]
  exact (h.damp ha hb rep hq hk d).trans
    (add_le_add (mul_le_mul_of_nonneg_right hu (energy_nonneg ..))
       (mul_le_mul_of_nonneg_right hw (by linarith)))

end

end StarBound

namespace StarBound

open Finset Filter

noncomputable section

def residual (t : ℝ) : ℝ := 350*t^5

def factor (t : ℝ) : ℝ := 10000000000000*(1-99/100*t)

theorem parameters {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    ∃ d : ℕ, 0 < d ∧ 120 ≤ d*t ∧ (d:ℝ)*t ≤ 121 := by
  let d := ⌈120/t⌉₊
  have hlo : 120 ≤ (d:ℝ)*t := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hhi : (d:ℝ)*t < 120+t := by
    have e : (d:ℝ) < 120/t + 1 := Nat.ceil_lt_add_one (by positivity)
    have a := mul_lt_mul_of_pos_right e ht
    rwa [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at a
  have hd : 0 < d := by
    by_contra! hn
    have he : d = 0 := by omega
    norm_num [he] at hlo
  exact ⟨d,hd,hlo,by linarith⟩

theorem residual_step {d t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hd : 0 < d) (hl : 120 ≤ d*t) :
    7/8 * residual t ≤ (1-2/d) * residual (t*(489/500)) := by
  have e : 120 ≤ d := hl.trans (mul_le_of_le_one_right hd.le hu)
  have h : 1-2/120 ≤ 1-2/d := sub_le_sub_left (by gcongr) _
  have a : 0 ≤ residual (t*(489/500)) := by unfold residual; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h a)
  unfold residual
  rw [mul_pow t]
  linarith [show 0 < t^5 by positivity]

theorem factor_step {d t : ℝ} (ht : 0 < t) (hd : 0 < d) (hl : 120 ≤ d*t)
    (hh : d*t ≤ 121) :
    factor t + residual t*d^4/2 ≤ (1-2/d) * factor (t*(489/500)) := by
  have a : residual t*d^4/2 ≤ 175 * 121^4 * t := by
    have eq : residual t*d^4/2 = 175 * (d*t)^4 * t := by unfold residual;ring
    rw [eq]
    gcongr
  have e : 2/d ≤ t/60 := (div_le_iff₀ hd).mpr (by linarith)
  have b : 2/d * factor (t*(489/500)) ≤ t/60 * 10000000000000 :=
    (mul_le_mul_of_nonneg_left (show factor (t*(489/500)) ≤ 10000000000000 by
      unfold factor;linarith) (by positivity : 0 ≤ 2/d)).trans
      (mul_le_mul_of_nonneg_right e (by norm_num))
  rw [sub_mul,one_mul]
  unfold factor at *
  linarith

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem scales (p : κ → Row ι) (v : κ → ℝ) (m : ℕ) :
    Bound p v (residual ((489/500)^m)) (factor ((489/500)^m)) := by
  induction m with
  | zero =>
    intro S K q hq he hr
    have b := basic p v S K q hq he hr
    norm_num [residual,factor]
    linarith
  | succ m ih =>
    let t : ℝ := (489/500)^m
    have ht : 0 < t := by unfold t;positivity
    have hu : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨d,d0,dl,du⟩ := parameters ht hu
    have : NeZero d := ⟨d0.ne'⟩
    have hp : (0:ℝ) < d := by exact_mod_cast d0
    have hd : 120 ≤ (d:ℝ) := dl.trans (mul_le_of_le_one_right hp.le hu)
    have ha : 0 ≤ residual t := by unfold residual;positivity
    have hb : 0 ≤ factor t := by unfold factor;linarith
    rw [pow_succ]
    exact ih.improve ha hb d (by rw [sub_pos,div_lt_iff₀ hp];linarith)
      (residual_step ht hu hp dl) (factor_step ht hp dl du)

variable {p : κ → Row ι} {v : κ → ℝ} {S : Finset ι} {K : Finset κ}

omit [Fintype ι] in

theorem Reps.charged (h : Reps p v S K) (hn : 5 ≤ #S) : (paid p S K).Nonempty := by
  by_contra he
  have ha := h.energy_bound hn
  rw [energy,not_nonempty_iff_eq_empty.mp he,sum_empty] at ha
  have h' : (5:ℝ) ≤ #S := by exact_mod_cast hn
  nlinarith

theorem Reps.quadratic (h : Reps p v S K) (hn : 5 ≤ #S) :
    (#S:ℝ)^2 ≤ 10000000000000 * (#(paid p S K) : ℝ) := by
  let q : ℝ := #(paid p S K)
  have hq : 1 ≤ q := by unfold q;exact_mod_cast (card_pos.mpr (h.charged hn) : 1 ≤ _)
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 489/500)
    (by norm_num)
  have hl : Tendsto (fun m : ℕ => residual ((489/500)^m)*energy p S K +
      factor ((489/500)^m)*q) atTop (nhds (10000000000000*q)) := by
    have hc : Continuous (fun t : ℝ => residual t * energy p S K + factor t * q) := by
      unfold residual factor
      fun_prop
    simpa [Function.comp_def,residual,factor] using (hc.tendsto 0).comp hz
  exact ge_of_tendsto' hl fun m => scales p v m S K q hq le_rfl h

end

end StarBound

namespace StarBound

open Finset

noncomputable section

variable {ι : Type} [DecidableEq ι] [Fintype ι]

abbrev MatrixRow (ι : Type) := ι → ι → ℝ

def pair (U : MatrixRow ι) (x : ι → ℝ) := ∑ i, ∑ j, U i j * max (x i) (x j)

def fromPair (U : MatrixRow ι) : Row ι where
  a i := ∑ j, if i = j then U i j else U i j + U j i
  b i j := if i = j then 0 else -(U i j + U j i)/2
  symm i j := by simp [eq_comm (a:=i) (b:=j),add_comm (U i j)]
  diag i := by simp

theorem pair_value (U : MatrixRow ι) (x : ι → ℝ) :
    (fromPair U).val univ x = pair U x := by
  let f := fun i j => U i j * (x i - min (x i) (x j) / 2)
  let h := fun i j => U j i * (x i - min (x i) (x j) / 2)
  calc
    _ = ∑ i, ((∑ j, f i j) + ∑ j, h i j) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [fromPair,sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold f h
      by_cases e : i = j
      · subst j
        simp
        ring
      · rw [ite_eq_right e,ite_eq_right e]
        ring
    _ = _ := by
      rw [sum_add_distrib,sum_comm (f:=h),← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold f h
      rw [min_comm (x j),show max (x i) (x j) = x i + x j - min (x i) (x j) from
        by linarith [min_add_max (x i) (x j)]]
      ring

theorem pair_slope (U : MatrixRow ι) :
    (fromPair U).mass univ = ∑ i, ∑ j, U i j := by
  have h := pair_value U (fun _ => 1)
  simpa [Row.val_const,pair] using h

namespace Row

theorem binary_value (g : Row ι) (A : Finset ι) :
    g.val univ (probe A) = g.mass A := by
  have ht := g.support_val A (subset_univ _) (probe A)
    (fun i => by unfold probe;split <;>norm_num)
    (fun i hi => by simp [probe,hi])
  rw [ht,val,mass]
  refine sum_congr rfl fun i hi => ?_
  simp only [probe,ite_eq_left hi,mul_one]
  congr 1
  exact sum_congr rfl fun j hj => by simp [hj]

theorem point (g : Row ι) (i : ι) : g.val univ (probe {i}) = g.a i := by
  simp [binary_value,mass,g.diag]

theorem edge (g : Row ι) {i j : ι} (h : i ≠ j) :
    g.val univ (probe {i,j}) = g.a i + g.a j + 2*g.b i j := by
  simp [binary_value,mass,h,g.diag,g.symm j i]
  ring

theorem linear_small (g : Row ι) (w : ι → ℝ)
    (h : ∀ x, g.val univ x = ∑ i, w i * x i) : g.Small univ := by
  have e (A : Finset ι) : g.val univ (probe A) = ∑ i ∈ A, w i := by
    rw [h,sum_probe _ (subset_univ _)]
  have eq (i : ι) : g.a i = w i := by simpa [g.point] using e {i}
  refine .inl fun i _ j _ => ?_
  by_cases hij : i = j
  · rw [hij,g.diag]
  have a := e {i,j}
  rw [g.edge hij,eq,eq,sum_pair hij] at a
  linarith

theorem star_small (g : Row ι) (c : ι) (w : ι → ℝ)
    (h : ∀ x, g.val univ x = ∑ i, w i * max 0 (x i - x c)) : g.Small univ := by
  have e (A : Finset ι) (hc : c ∉ A) : g.val univ (probe A) = ∑ i ∈ A, w i := by
    rw [h,← sum_probe w (subset_univ A)]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A <;> norm_num [probe,hc,hi]
  have z (A : Finset ι) (hc : c ∈ A) : g.val univ (probe A) = 0 := by
    rw [h]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ A <;> norm_num [probe,hc,hi]
  have eq (i : ι) (hi : i ≠ c) : g.a i = w i := by
    simpa [g.point] using e {i} (by simp [hi.symm])
  refine .inr ⟨c,mem_univ _,fun i _ hi j _ hj => ?_,fun i _ hi => ?_⟩
  · by_cases hij : i = j
    · rw [hij,g.diag]
    have a := e {i,j} (by simp [hi.symm,hj.symm])
    rw [g.edge hij,eq i hi,eq j hj,sum_pair hij] at a
    linarith
  · have a := z {i,c} (by simp)
    have b := z {c} (by simp)
    rw [g.edge hi] at a
    rw [g.point] at b
    linarith

end Row

def useful (U : MatrixRow ι) : Prop :=
  (∑ i, ∑ j, U i j) = 0 ∧
  (¬ ∃ a : ι → ℝ, ∀ x, pair U x = ∑ i, a i * x i) ∧
  (¬ ∃ c : ι, ∃ w : ι → ℝ, ∀ x, pair U x = ∑ i, w i * max 0 (x i - x c))

theorem not_small_useful (U : MatrixRow ι)
    (hm : (fromPair U).mass univ = 0) (hn : ¬(fromPair U).Small univ) : useful U := by
  rw [pair_slope] at hm
  refine ⟨hm,?_,?_⟩
  · rintro ⟨a,ha⟩
    exact hn (Row.linear_small _ a (fun x => by rw [pair_value,ha]))
  · rintro ⟨c,w,hw⟩
    exact hn (Row.star_small _ c w (fun x => by rw [pair_value,hw]))

end

end StarBound

namespace StarBound

open Finset

noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open scoped Classical in

theorem quantitative (hn : 5 ≤ Fintype.card ι)
    (R : MatrixRow ι) (U : κ → MatrixRow ι) (v : κ → ℝ)
    (h : ∀ x, ∃ i, (∀ j, x j ≤ x i) ∧
        pair R x + (∑ k, v k * max 0 (pair (U k) x)) = x i) :
    (Fintype.card ι)^2 ≤ 10000000000000 *
      (univ.filter (fun k => v k ≠ 0 ∧ useful (U k))).card := by
  let P : Option κ → Row ι
    | none => fromPair R
    | some k => fromPair (U k)
  let a : Option κ → ℝ
    | none => 1
    | some _ => 0
  let b : Option κ → ℝ
    | none => 0
    | some k => v k
  let K := (univ.filter (fun k => v k ≠ 0)).map Function.Embedding.some
  have hn' : 5 ≤ #(univ : Finset ι) := by simpa using hn
  have eq : ∀ x, IsTop univ x (Mix P a b univ K x) := by
    intro x
    obtain ⟨i,hi,hx⟩ := h x
    refine ⟨i,mem_univ _,fun j _ => hi j,?_⟩
    unfold Mix K
    rw [Fintype.sum_option,sum_map]
    simp only [P,a,b,one_mul,zero_mul,sum_const_zero,add_zero,pair_value,
      Function.Embedding.some_apply]
    refine Eq.trans ?_ hx
    congr 1
    refine sum_subset (filter_subset _ _) fun k hk hn => ?_
    have hz : v k = 0 := by simpa [hk] using hn
    rw [hz,zero_mul]
  have hr := initial (card_pos.mp (by omega : 0 < #(univ : Finset ι))) eq
  let B := univ.filter (fun k => v k ≠ 0 ∧ useful (U k))
  have hsub : paid P univ (keep P K univ) ⊆ B.map Function.Embedding.some := by
    intro o ho
    obtain ⟨hl,hs⟩ := paid_mem.mp ho
    obtain ⟨hk,hm⟩ := keep_mem.mp hl
    obtain ⟨k,hkk,rfl⟩ := mem_map.mp hk
    exact mem_map.mpr ⟨k,mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hkk).2,not_small_useful _ hm hs⟩,rfl⟩
  have hc := card_le_card hsub
  rw [card_map] at hc
  have hb := hr.quadratic hn'
  rw [card_univ] at hb
  apply le_trans _ (Nat.mul_le_mul_left 10000000000000 hc)
  exact_mod_cast hb

end

end StarBound

theorem StarBound.pair_quadratic : (by
  classical
  exact
    ∀ (n q : ℕ), 5 ≤ n →
    ∀ (R : Fin n → Fin n → ℝ) (U : Fin q → Fin n → Fin n → ℝ) (v : Fin q → ℝ),
      let P := fun (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) =>
        ∑ i, ∑ j, W i j * max (x i) (x j)
      let Free := fun W : Fin n → Fin n → ℝ =>
        (∃ a : Fin n → ℝ, ∀ x, P W x = ∑ i, a i * x i) ∨
        (∃ c : Fin n, ∃ w : Fin n → ℝ, ∀ x, P W x = ∑ i, w i * max 0 (x i - x c))
      (∀ x : Fin n → ℝ, ∃ i, (∀ j, x j ≤ x i) ∧
        P R x + (∑ k, v k * max 0 (P (U k) x)) = x i) →
      n^2 ≤ 10000000000000 *
        (Finset.univ.filter (fun k => v k ≠ 0 ∧ (∑ i, ∑ j, U k i j) = 0 ∧ ¬Free (U k))).card) := by
  classical
  intro n q hn R U v
  dsimp only
  intro h
  have hi : 5 ≤ Fintype.card (Fin n) := by simpa using hn
  have e := StarBound.quantitative hi R U v h
  rw [Fintype.card_fin] at e
  refine e.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro k hk
  obtain ⟨hm,hv,hs,hl,hc⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hm,hv,hs,fun e => e.elim hl hc⟩

theorem Conjectures.AiFoundations.ReluQuadraticPairs : (by
  classical
  exact
    ∀ (n q : ℕ), 5 ≤ n →
    ∀ (R : Fin n → Fin n → ℝ) (U : Fin q → Fin n → Fin n → ℝ) (v : Fin q → ℝ),
      let P := fun (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) =>
        ∑ i, ∑ j, W i j * max (x i) (x j)
      let Free := fun W : Fin n → Fin n → ℝ =>
        (∃ a : Fin n → ℝ, ∀ x, P W x = ∑ i, a i * x i) ∨
        (∃ c : Fin n, ∃ w : Fin n → ℝ, ∀ x, P W x = ∑ i, w i * max 0 (x i - x c))
      (∀ x : Fin n → ℝ, ∃ i, (∀ j, x j ≤ x i) ∧
        P R x + (∑ k, v k * max 0 (P (U k) x)) = x i) →
      n^2 ≤ 10000000000000 *
        (Finset.univ.filter (fun k => v k ≠ 0 ∧ (∑ i, ∑ j, U k i j) = 0 ∧ ¬Free (U k))).card) := by
  exact StarBound.pair_quadratic
