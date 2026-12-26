import Mathlib
import Conjectures.Collatz.EscapeFloorCode
import Conjectures.Collatz.EscapeSuffixCode
import Conjectures.Collatz.EscapeParityCode

namespace FloorCensus
open Finset EscapeSuffix

open scoped Classical

def passes (P : ℕ → ℕ → Prop) (n : ℕ) (s : Finset ℕ) :=
  ∀ j : ℕ, 0 < j → j ≤ n → P j (s ∩ range j).card

private lemma passes_succ {P : ℕ → ℕ → Prop} {n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ range (n+1)) :
    passes P (n+1) s ↔ passes P n s ∧ P (n+1) s.card := by
  constructor
  · intro h
    exact ⟨fun j hj hle => h j hj (by omega),by
      simpa only [inter_eq_left.mpr hs] using h (n+1) (by omega) le_rfl⟩
  · rintro ⟨h,h'⟩ j hj hle
    rcases Nat.eq_or_lt_of_le hle with rfl|hl
    · rwa [inter_eq_left.mpr hs]
    exact h j hj (by omega)

private lemma older (P : ℕ → ℕ → Prop) (n : ℕ) (s : Finset ℕ) :
    passes P n (insert n s) ↔ passes P n s := by
  have he (j : ℕ) (hj : j ≤ n) : insert n s ∩ range j = s ∩ range j := by
    ext i
    simp only [mem_inter,mem_insert,mem_range]
    by_cases hi : i = n <;> simp [hi,Nat.not_lt.mpr hj]
  exact ⟨fun h j hp hj => by rw [← he j hj]; exact h j hp hj,
    fun h j hp hj => by rw [he j hj]; exact h j hp hj⟩

private theorem table (P : ℕ → ℕ → Prop) [DecidableRel P] (A : ℕ → ℕ → ℕ)
    (hz : ∀ k, A 0 k = if k = 0 then 1 else 0)
    (hs : ∀ j k, A (j+1) k =
      if P (j+1) k then A j k + (if k = 0 then 0 else A j (k-1)) else 0)
    (n k : ℕ) :
    (∑ s ∈ (range n).powerset, if passes P n s ∧ s.card = k then 1 else 0) = A n k := by
  induction n generalizing k with
  | zero =>
    have h : passes P 0 ∅ := fun j hp hj => by omega
    rw [range_zero,powerset_empty,sum_singleton,hz]
    simp [h,eq_comm]
  | succ n ih =>
    rw [hs]
    split
    next hp =>
      rw [range_add_one,sum_powerset_insert (by simp)]
      congr 1
      · rw [← ih]
        apply sum_congr rfl
        intro s h
        have hsub : s ⊆ range (n+1) :=
          (mem_powerset.mp h).trans (range_mono (by omega))
        rw [passes_succ hsub]
        by_cases he : s.card = k <;> simp [he,hp]
      · have hlt (s : Finset ℕ) (h : s ∈ (range n).powerset) : n ∉ s :=
          fun hn => notMem_range_self (mem_powerset.mp h hn)
        by_cases hk : k = 0
        · rw [ite_eq_left hk]
          exact sum_eq_zero fun s h => by simp [hk,card_insert_of_notMem (hlt s h)]
        rw [ite_eq_right hk,← ih]
        apply sum_congr rfl
        intro s h
        have hsub : insert n s ⊆ range (n+1) := by
          rw [range_add_one]
          exact insert_subset_insert n (mem_powerset.mp h)
        rw [passes_succ hsub,older,card_insert_of_notMem (hlt s h)]
        by_cases he : s.card+1 = k
        · rw [he]
          simp [hp,show s.card = k-1 by omega]
        · simp [he,show s.card ≠ k-1 by omega]
    next hp =>
      apply sum_eq_zero
      intro s h
      apply ite_eq_right
      rintro ⟨h',he⟩
      exact hp (he ▸ ((passes_succ (mem_powerset.mp h)).mp h').2)

private theorem census (P : ℕ → ℕ → Prop) [DecidableRel P]
    (Q : ℕ → Prop) [DecidablePred Q] (A : ℕ → ℕ → ℕ)
    (hz : ∀ k, A 0 k = if k = 0 then 1 else 0)
    (hs : ∀ j k, A (j+1) k =
      if P (j+1) k then A j k + (if k = 0 then 0 else A j (k-1)) else 0)
    (n b : ℕ) (code : ℕ → Finset ℕ)
    (hsu : ∀ x, code x ⊆ range n)
    (hin : Set.InjOn code (↑(Ico b (b+2^n)) : Set ℕ)) :
    ((Ico b (b+2^n)).filter fun x => passes P n (code x) ∧ Q (code x).card).card =
      ∑ k ∈ range (n+1), if Q k then A n k else 0 := by
  have him : (Ico b (b+2^n)).image code = (range n).powerset := by
    apply eq_of_subset_of_card_le
    · intro s h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact mem_powerset.mpr (hsu x)
    rw [card_image_of_injOn hin,card_powerset,card_range,Nat.card_Ico]
    omega
  let f : Finset ℕ → ℕ := fun s => if passes P n s ∧ Q s.card then 1 else 0
  have hsum : (∑ s ∈ (range n).powerset, f s) = ∑ x ∈ Ico b (b+2^n), f (code x) := by
    rw [←him,sum_image hin]
  have hm : ∀ s ∈ (range n).powerset, s.card ∈ range (n+1) := fun s h =>
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card (mem_powerset.mp h)).trans (card_range _).le))
  rw [card_filter,← hsum,← sum_fiberwise_of_maps_to hm f]
  apply sum_congr rfl
  intro k _
  rw [sum_filter]
  by_cases hq : Q k
  · rw [ite_eq_left hq,← table P A hz hs n k]
    apply sum_congr rfl
    intro s _
    by_cases he : s.card = k <;> simp [f,he,hq]
  · rw [ite_eq_right hq]
    apply sum_eq_zero
    intro s _
    by_cases he : s.card = k <;> simp [f,he,hq]

def fw (n x : ℕ) := (range n).filter (fun i => T^[i] x % 2 = 1)
def bw (n x : ℕ) := (range n).filter (fun i => T^[n-1-i] x % 2 = 1)

private lemma inj_fw (n b : ℕ) :
    Set.InjOn (fw n) (↑(Ico b (b+2^n)) : Set ℕ) := by
  have hp := Conjectures.Collatz.EscapeParityCode n b
  let it (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
  have he (k x : ℕ) : it k x = T^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',← ih]
  change Set.InjOn (fun x => (range n).filter (fun i => it i x % 2 = 1))
    (Set.Ico b (b+2^n)) at hp
  simp only [he] at hp
  rw [coe_Ico]
  exact hp

private lemma inj_bw (n b : ℕ) :
    Set.InjOn (bw n) (↑(Ico b (b+2^n)) : Set ℕ) := by
  intro x hx y hy he
  apply inj_fw n b hx hy
  ext i
  by_cases hi : i < n
  · have h := Finset.ext_iff.mp he (n-1-i)
    simpa only [fw,bw,mem_filter,mem_range,hi,show n-1-i < n by omega,
      show n-1-(n-1-i) = i by omega] using h
  simp [fw,hi]

private lemma fw_count (n x j : ℕ) (hj : j ≤ n) :
    (fw n x ∩ range j).card = W x j := by
  unfold W
  congr 1
  ext i
  simp only [fw,mem_inter,mem_filter,mem_range]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans_le hj,h.2⟩,h.1⟩⟩

private lemma bw_count (n x j : ℕ) (hj : j ≤ n) :
    (bw n x ∩ range j).card = W (T^[n-j] x) j := by
  unfold W
  apply card_bij (fun i _ => j-1-i)
  · intro i hi
    simp only [bw,mem_inter,mem_filter,mem_range] at hi ⊢
    refine ⟨by omega,?_⟩
    rw [← Function.iterate_add_apply, show j-1-i+(n-j) = n-1-i by omega]
    exact hi.1.2
  · intro i hi k hk he
    have hi' := mem_range.mp (mem_inter.mp hi).2
    have hk' := mem_range.mp (mem_inter.mp hk).2
    omega
  · intro i hi
    simp only [bw,mem_inter,mem_filter,mem_range] at hi ⊢
    refine ⟨j-1-i,⟨⟨by omega,?_⟩,by omega⟩,by omega⟩
    rw [← Function.iterate_add_apply, show i+(n-j) = n-1-(j-1-i) by omega] at hi
    exact hi.2

private lemma bw_total (n x : ℕ) : (bw n x).card = W x n := by
  have h := bw_count n x n le_rfl
  rwa [inter_eq_left.mpr (show bw n x ⊆ range n from filter_subset _ _),Nat.sub_self,Function.iterate_zero_apply] at h


def front (n x : ℕ) := passes (fun j k => 2^j < 3^k) n (fw n x) ∧
  3^(fw n x).card < 4*2^n

def back (n x : ℕ) := passes (fun j k => 3^k < 2^j) n (bw n x) ∧
  2^n ≤ 4*3^(bw n x).card

def simple (x n : ℕ) := ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x

private lemma front_iff (n x : ℕ) (hn : 0 < n) (hx : 8*n*2^n ≤ x) :
    front n x ↔ simple x n ∧ (∀ i : ℕ, i ≤ n → x ≤ T^[i] x) ∧ T^[n] x ≤ 4*x := by
  have hp := Conjectures.Collatz.EscapeFloorCode n x hn
    ((Nat.mul_le_mul_right (2^n) (Nat.mul_le_mul_right n (by decide : 2 ≤ 8))).trans hx)
  refine Iff.trans ?_ hp.symm
  change front n x ↔ (∀ j, 0 < j → j ≤ n → 2^j < 3^W x j) ∧ 3^W x n < 4*2^n
  apply and_congr_left'
  exact ⟨fun h j hj hle => by rw [←fw_count n x j hle]; exact h j hj hle,
    fun h j hj hle => by rw [fw_count n x j hle]; exact h j hj hle⟩

private lemma back_iff (n x : ℕ) (hn : 0 < n) (hx : 8*n*2^n ≤ x) :
    back n x ↔ simple x n ∧ (∀ i : ℕ, i ≤ n → T^[n] x ≤ T^[i] x) ∧ x ≤ 4*T^[n] x := by
  have hp := Conjectures.Collatz.EscapeSuffixCode n x hn hx
  refine Iff.trans ?_ hp.symm
  change back n x ↔ (∀ j, 0 < j → j ≤ n → 3^W (T^[n-j] x) j < 2^j) ∧ 2^n ≤ 4*3^W x n
  rw [back,bw_total]
  apply and_congr_left'
  exact ⟨fun h j hj hle => by rw [←bw_count n x j hle]; exact h j hj hle,
    fun h j hj hle => by rw [bw_count n x j hle]; exact h j hj hle⟩

private lemma either (n x : ℕ) (hn : 0 < n) (hx : 8*n*2^n ≤ x) :
    (simple x n ∧ max x (T^[n] x) ≤ 4*min x (T^[n] x) ∧
      (∀ i, i ≤ n → min x (T^[n] x) ≤ T^[i] x)) ↔ front n x ∨ back n x := by
  rw [front_iff n x hn hx,back_iff n x hn hx]
  constructor
  · rintro ⟨h,h4,hm⟩
    rcases le_total x (T^[n] x) with he|he
    · rw [min_eq_left he,max_eq_right he] at h4
      rw [min_eq_left he] at hm
      exact Or.inl ⟨h,hm,h4⟩
    · rw [min_eq_right he,max_eq_left he] at h4
      rw [min_eq_right he] at hm
      exact Or.inr ⟨h,hm,h4⟩
  · rintro (⟨h,hm,h4⟩|⟨h,hm,h4⟩)
    · have he := hm n le_rfl
      rw [min_eq_left he,max_eq_right he]
      exact ⟨h,h4,hm⟩
    · have he : T^[n] x ≤ x := hm 0 (Nat.zero_le _)
      rw [min_eq_right he,max_eq_left he]
      exact ⟨h,h4,hm⟩

end FloorCensus
open FloorCensus Finset

theorem Conjectures.Collatz.EscapeFloorCensus : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let R : ℕ → ℕ → Prop := fun x n => S x n ∧ max x (T^[n] x) ≤ 4 * min x (T^[n] x) ∧ (∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x); let B : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ := fun F j k => F j k + (if k = 0 then 0 else F j (k - 1)); ∀ U V : ℕ → ℕ → ℕ, (∀ k : ℕ, U 0 k = (if k = 0 then 1 else 0)) → (∀ k : ℕ, V 0 k = (if k = 0 then 1 else 0)) → (∀ j k : ℕ, U (j + 1) k = (if 2 ^ (j + 1) < 3 ^ k then B U j k else 0)) → (∀ j k : ℕ, V (j + 1) k = (if 3 ^ k < 2 ^ (j + 1) then B V j k else 0)) → ∀ n b : ℕ, 0 < n → 8 * n * 2 ^ n ≤ b → ((Finset.Ico b (b + 2 ^ n)).filter (fun x => R x n)).card = ∑ k ∈ Finset.range (n + 1), ((if 3 ^ k < 4 * 2 ^ n then U n k else 0) + (if 2 ^ n ≤ 4 * 3 ^ k then V n k else 0)))) := by
  classical
  intro T S R B U V hu hv hU hV n b hn hb
  have cU := census (fun j k => 2^j < 3^k) (fun k => 3^k < 4*2^n)
    U hu hU n b (fw n) (fun _ => filter_subset _ _) (inj_fw n b)
  have cV := census (fun j k => 3^k < 2^j) (fun k => 2^n ≤ 4*3^k)
    V hv hV n b (bw n) (fun _ => filter_subset _ _) (inj_bw n b)
  rw [sum_add_distrib,← cU,← cV]
  let I := Ico b (b+2^n)
  have he : I.filter (fun x => R x n) = I.filter (front n) ∪ I.filter (back n) := by
    rw [← filter_or]
    apply filter_congr
    intro x hx
    exact either n x hn (hb.trans (mem_Ico.mp hx).1)
  have hd : Disjoint (I.filter (front n)) (I.filter (back n)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have he' := hb.trans (mem_Ico.mp (mem_filter.mp hx).1).1
    obtain ⟨hs,hf,_⟩ := (front_iff n x hn he').mp (mem_filter.mp hx).2
    obtain ⟨_,hg,_⟩ := (back_iff n x hn he').mp (mem_filter.mp hy).2
    exact hs 0 n hn le_rfl ((hf n le_rfl).antisymm (hg 0 (Nat.zero_le _)))
  refine (congrArg Finset.card he).trans ((card_union_of_disjoint hd).trans ?_)
  congr 1
  · apply congrArg Finset.card
    ext x
    simp [I,front]
  · apply congrArg Finset.card
    ext x
    simp [I,back]
