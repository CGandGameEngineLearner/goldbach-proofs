import Mathlib

open Finset
noncomputable section
namespace SunLow

/-- Effective cycles on a locally finite collection of finite orbits. -/
structure OrbitData (α : Type) [DecidableEq α] where
  orbit : α → Finset α
  self : ∀ x, x ∈ orbit x
  same : ∀ x y, y ∈ orbit x → orbit y = orbit x
  divisors : ℕ → Finset (Multiset α)
  memD : ∀ n D, D ∈ divisors n ↔ D.card = n ∧
    ∀ x y, y ∈ orbit x → D.count x = D.count y
  points : ℕ → Finset α
  memP : ∀ n, 0 < n → ∀ x, x ∈ points n ↔ (orbit x).card ∣ n

namespace OrbitData

variable {α : Type} [DecidableEq α] (U : OrbitData α)

def block (x : α) (k : ℕ) := k • (U.orbit x).val

lemma period_pos (x : α) : 0 < (U.orbit x).card := card_pos.mpr ⟨x,U.self x⟩

lemma block_card (x : α) (k : ℕ) : (U.block x k).card = (U.orbit x).card * k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    unfold block at *
    rw [succ_nsmul,Multiset.card_add,ih,Nat.mul_succ]
    rfl

lemma block_count (x y : α) (k : ℕ) :
    (U.block x k).count y = if y ∈ U.orbit x then k else 0 := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    unfold block at *
    rw [succ_nsmul,Multiset.count_add,ih]
    by_cases hy : y ∈ U.orbit x
    · rw [ite_eq_left hy,ite_eq_left hy,Multiset.count_eq_one_of_mem
        (U.orbit x).nodup hy]
    · simp [hy]

lemma block_flat (x : α) (k : ℕ) (y z : α) (hz : z ∈ U.orbit y) :
    (U.block x k).count y = (U.block x k).count z := by
  have he : y ∈ U.orbit x ↔ z ∈ U.orbit x := by
    constructor
    · intro h
      rw [← U.same x y h];exact hz
    · intro h
      have he := (U.same y z hz).symm.trans (U.same x z h)
      rw [← he];exact U.self y
  simp only [block_count,he]

lemma block_le {n : ℕ} {D : Multiset α} (hd : D ∈ U.divisors n)
    (x : α) {k : ℕ} (hk : k ≤ D.count x) : U.block x k ≤ D := by
  refine Multiset.le_iff_count.mpr fun y => ?_
  rw [block_count]
  split
  next hy => exact hk.trans_eq (((U.memD n D).mp hd).2 x y hy)
  next => exact Nat.zero_le _

def weight (w : α → ℂ) (D : Multiset α) := (D.map w).prod

def coeff (w : α → ℂ) (n : ℕ) := ∑ D ∈ U.divisors n, weight w D

def moment (w : α → ℂ) (n : ℕ) :=
  ∑ x ∈ U.points n, weight w (U.block x (n/(U.orbit x).card))

lemma coeff_zero (w : α → ℂ) : U.coeff w 0 = 1 := by
  have h : U.divisors 0 = {0} := by
    ext D
    rw [U.memD,mem_singleton,Multiset.card_eq_zero]
    exact ⟨fun h => h.1,by rintro rfl;simp⟩
  simp [coeff,h,weight]

abbrev LeftMark (α : Type) := Σ _ : Multiset α, Σ _ : α, ℕ
abbrev RightMark (α : Type) := Σ _ : ℕ, Σ _ : α, Multiset α

def left (n : ℕ) : Finset (LeftMark α) :=
  (U.divisors (n+1)).sigma (fun D => D.toFinset.sigma (fun x => range (D.count x)))

def right (n : ℕ) : Finset (RightMark α) :=
  (range (n+1)).sigma (fun i => (U.points (i+1)).sigma (fun _ => U.divisors (n-i)))

def mark (a : LeftMark α) : RightMark α :=
  ⟨(U.orbit a.2.1).card * (a.2.2+1) - 1, a.2.1, a.1 - U.block a.2.1 (a.2.2+1)⟩

def unmark (b : RightMark α) : LeftMark α :=
  let k := (b.1+1)/(U.orbit b.2.1).card
  ⟨b.2.2 + U.block b.2.1 k, b.2.1, k-1⟩

lemma mark_data {n : ℕ} {a : LeftMark α} (ha : a ∈ U.left n) :
    U.mark a ∈ U.right n ∧ U.unmark (U.mark a) = a ∧
    (U.mark a).2.2 + U.block (U.mark a).2.1 (((U.mark a).1+1)/(U.orbit (U.mark a).2.1).card) = a.1 := by
  rcases a with ⟨D,x,k⟩
  obtain ⟨hd,hx⟩ := mem_sigma.mp ha
  have hk := mem_range.mp (mem_sigma.mp hx).2
  have hb := U.block_le hd x (k:=k+1) hk
  obtain ⟨hdn,he⟩ := (U.memD _ _).mp hd
  have hp := U.period_pos x
  have hh := Multiset.card_le_card hb
  rw [block_card,hdn] at hh
  have hpos : 0 < (U.orbit x).card * (k+1) := Nat.mul_pos hp (Nat.succ_pos k)
  have hc : ((U.orbit x).card*(k+1)-1+1)/(U.orbit x).card = k+1 := by
    rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel_left _ hp]
  dsimp only [mark,unmark]
  rw [hc,tsub_add_cancel_of_le hb,Nat.add_sub_cancel]
  refine ⟨mem_sigma.mpr ⟨mem_range.mpr (by dsimp only;omega),mem_sigma.mpr ⟨?_,?_⟩⟩,rfl,rfl⟩
  · rw [U.memP _ (by omega),Nat.sub_add_cancel hpos]
    exact dvd_mul_right _ _
  · rw [U.memD]
    refine ⟨?_,fun y z hz => ?_⟩
    · rw [Multiset.card_sub hb,block_card,hdn];dsimp only;omega
    · rw [Multiset.count_sub,Multiset.count_sub,he y z hz,U.block_flat _ _ _ _ hz]

lemma unmark_data {n : ℕ} {b : RightMark α} (hb : b ∈ U.right n) :
    U.unmark b ∈ U.left n ∧ U.mark (U.unmark b) = b := by
  rcases b with ⟨i,x,D⟩
  obtain ⟨hi,hx⟩ := mem_sigma.mp hb
  obtain ⟨hp,hd⟩ := mem_sigma.mp hx
  have hi' : i < n+1 := mem_range.mp hi
  have hp' := (U.memP _ (Nat.succ_pos i) x).mp hp
  let k := (i+1)/(U.orbit x).card
  have he : (U.orbit x).card * k = i+1 := Nat.mul_div_cancel' hp'
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at he;omega
  obtain ⟨hdn,heq⟩ := (U.memD _ _).mp hd
  change D.card = n-i at hdn
  have hm : k ≤ (D+U.block x k).count x := by
    rw [Multiset.count_add,block_count,ite_eq_left (U.self x)]
    omega
  change (⟨D+U.block x k,x,k-1⟩ : LeftMark α) ∈ U.left n ∧
    U.mark ⟨D+U.block x k,x,k-1⟩ = ⟨i,x,D⟩
  constructor
  · refine mem_sigma.mpr ⟨(U.memD _ _).mpr ⟨?_,?_⟩,mem_sigma.mpr ⟨?_,mem_range.mpr (by dsimp only;omega)⟩⟩
    · rw [Multiset.card_add,hdn,block_card,he];omega
    · intro y z hz
      rw [Multiset.count_add,Multiset.count_add,heq y z hz,U.block_flat _ _ _ _ hz]
    · exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hk.trans_le hm))
  · dsimp only [mark]
    rw [Nat.sub_add_cancel hk,he,Nat.add_sub_cancel,add_tsub_cancel_right]

theorem newton_relation (w : α → ℂ) (n : ℕ) :
    (n+1:ℕ) * U.coeff w (n+1) =
      ∑ i ∈ range (n+1), U.moment w (i+1) * U.coeff w (n-i) := by
  let f := fun a : LeftMark α => weight w a.1
  let g := fun b : RightMark α =>
    weight w (U.block b.2.1 ((b.1+1)/(U.orbit b.2.1).card)) * weight w b.2.2
  calc
    _ = ∑ a ∈ U.left n, f a := by
      rw [coeff,mul_sum,left,sum_sigma]
      refine sum_congr rfl fun D hd => ?_
      rw [sum_sigma]
      simp only [f,sum_const,card_range,nsmul_eq_mul,← sum_mul,← Nat.cast_sum]
      rw [Multiset.toFinset_sum_count_eq, ((U.memD _ _).mp hd).1]
    _ = ∑ b ∈ U.right n, g b := by
      refine sum_nbij' U.mark U.unmark (fun a ha => (U.mark_data ha).1)
        (fun b hb => (U.unmark_data hb).1) (fun a ha => (U.mark_data ha).2.1)
        (fun b hb => (U.unmark_data hb).2) ?_
      intro a ha
      unfold f g
      conv_lhs => rw [← (U.mark_data ha).2.2]
      rw [weight,Multiset.map_add,Multiset.prod_add,mul_comm]
      rfl
    _ = _ := by
      rw [right,sum_sigma]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_sigma,moment,coeff,sum_mul_sum]

end OrbitData
end SunLow
