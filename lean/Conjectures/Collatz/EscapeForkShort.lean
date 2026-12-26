import Mathlib

namespace ShortFork
open Finset

private def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
private def S (x n : ℕ) := ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x
private def W (x n : ℕ) := ((range n).filter fun i => T^[i] x % 2 = 1).card
private def F (x y i j : ℕ) := 0 < i ∧ 0 < j ∧ S x i ∧ S y j ∧
    T^[i] x = T^[j] y ∧ T^[i-1] x ≠ T^[j-1] y
private def diff (x y i j : ℕ) := (W x i - W y j) + (W y j - W x i)
private def Rule (D : ℕ) := ∀ x y i : ℕ, 0 < x → 0 < y → F x y i 1 →
    diff x y i 1 ^ 20 ≤ D * max x y

private lemma step (x : ℕ) (hx : 0 < x) : 0 < T x ∧ T x ≤ 2*x ∧ T x ≠ x := by
  unfold T
  split <;> omega

private lemma positive (x : ℕ) (hx : 0 < x) (i : ℕ) : 0 < T^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (step _ ih).1

private lemma simple_one (x : ℕ) (hx : 0 < x) : S x 1 := by
  intro i j hij hj
  rw [show i = 0 by omega,show j = 1 by omega]
  exact (step _ hx).2.2.symm

private lemma first (x w : ℕ) (h : ∃ m, T^[m] x = w) : ∃ i, S x i ∧ T^[i] x = w := by
  classical
  let i := Nat.find h
  have hi : T^[i] x = w := Nat.find_spec h
  refine ⟨i,?_,hi⟩
  intro a b hab hb he
  have ht : T^[i-b+a] x = w := by
    rw [Function.iterate_add_apply,he,← Function.iterate_add_apply,Nat.sub_add_cancel hb,hi]
  have hn : i ≤ i-b+a := Nat.find_min' h ht
  omega

private lemma meet (z : ℕ) (hz : 0 < z) :
    ∃ a v : ℕ, T^[a] z = v ∧ 0 < v ∧ v ≤ z ∧ v % 2 = 1 := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    by_cases he : z % 2 = 1
    · exact ⟨0,z,rfl,hz,le_rfl,he⟩
    have ht : T z < z := by unfold T; split <;> omega
    obtain ⟨a,v,hv,hp,hl,ho⟩ := ih (T z) ht (step _ hz).1
    exact ⟨a+1,v,by rw [Function.iterate_succ_apply,hv],hp,hl.trans ht.le,ho⟩

private lemma duration (x i : ℕ) (hx : 0 < x) :
    2^i ≤ 2^(2 * W x i) * x := by
  suffices h : 2^i * T^[i] x ≤ 2^(2 * W x i) * x from
    (Nat.le_mul_of_pos_right _ (positive x hx i)).trans h
  induction i with
  | zero => simp [W]
  | succ i ih =>
    have hn : i ∉ (range i).filter (fun j => T^[j] x % 2 = 1) := by simp
    have hd : W x (i+1) = W x i + T^[i] x % 2 := by
      unfold W
      rw [range_add_one, filter_insert]
      rcases Nat.mod_two_eq_zero_or_one (T^[i] x) with h|h
      · simp [h]
      · simp [h,hn]
    have he (u : ℕ) (hu : 0 < u) : 2 * T u ≤ 2^(2 * (u % 2)) * u := by
      rcases Nat.mod_two_eq_zero_or_one u with h|h <;> simp [T,h] <;> omega
    rw [hd,Nat.mul_add,pow_succ (2:ℕ) i,pow_add,Function.iterate_succ_apply']
    linarith only [Nat.mul_le_mul_right (2^(2 * (T^[i] x % 2))) ih,
      Nat.mul_le_mul_left (2^i) (he _ (positive x hx i))]

private lemma slack (x i : ℕ) (hx : 0 < x) :
    ∃ a : ℕ, a ^ 20 ≤ x ∧ i ≤ 2*W x i + 20*a + 20 := by
  let a := (i - 2*W x i) / 20
  refine ⟨a,?_,by unfold a; omega⟩
  by_cases hi : i ≤ 2*W x i
  · simp [a,Nat.sub_eq_zero_of_le hi]
  have he : 2*W x i + a*20 ≤ i := by unfold a; omega
  have h := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans (duration x i hx)
  rw [pow_add,pow_mul _ a] at h
  exact (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := a)).le 20).trans
    (Nat.le_of_mul_le_mul_left h (by positivity))

private lemma bound_max {a b L : ℕ} (ha : a^20 ≤ L) (hb : b^20 ≤ L) :
    (max a b)^20 ≤ L := by
  rcases le_total a b with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private lemma wle (x i : ℕ) : W x i ≤ i :=
  (card_filter_le (range i) _).trans (card_range _).le

private lemma to_meeting {D H v x i : ℕ} (hD : Rule D)
    (hv : 0 < v) (hodd : v % 2 = 1) (hvH : v ≤ H)
    (hx : 0 < x) (hxH : x ≤ 4*H) (hs : S x i) (he : T^[i] x = T v) :
    ∃ a : ℕ, 1 ≤ a ∧ a^20 ≤ (D+1)*(4*H) ∧ i ≤ 44*a := by
  have hH : 1 ≤ H := hv.trans_le hvH
  have hb : 4*H ≤ (D+1)*(4*H) := Nat.le_mul_of_pos_left _ (by omega)
  have hb1 : 1^20 ≤ (D+1)*(4*H) := by rw [one_pow]; omega
  by_cases hi : i = 0
  · exact ⟨1,le_rfl,hb1,by omega⟩
  have halt : ∃ y, 0 < y ∧ y ≤ 4*H ∧ T y = T v ∧ T^[i-1] x ≠ y := by
    by_cases ht : T^[i-1] x = v
    · have he' := step v hv
      refine ⟨2*T v,by omega,by omega,?_,?_⟩
      · generalize T v = w
        simp [T]
      · omega
    exact ⟨v,hv,by omega,rfl,ht⟩
  obtain ⟨y,hy,hyH,hyt,hneq⟩ := halt
  have hf : F x y i 1 := ⟨by omega,by decide,hs,simple_one _ hy,he.trans hyt.symm,hneq⟩
  have hd : diff x y i 1 ^ 20 ≤ (D+1)*(4*H) :=
    (hD x y i hx hy hf).trans (Nat.mul_le_mul (by omega) (max_le hxH hyH))
  obtain ⟨b,hb',hi'⟩ := slack x i hx
  refine ⟨max 1 (max b (diff x y i 1)),le_max_left _ _,
    bound_max hb1 (bound_max (hb'.trans (hxH.trans hb)) hd),?_⟩
  have hy' := wle y 1
  unfold diff
  omega

/-- After halving to an odd input v the next point T v has two small
predecessors. The first hit and the first return suffice even in a cycle. -/
private lemma from_rule {D : ℕ} (hD : Rule D) (x n : ℕ) (hx : 0 < x) (hs : S x n) :
    n ^ 20 ≤ 89^20 * (D+1) * 4 * max x (T^[n] x) := by
  let H := max x (T^[n] x)
  obtain ⟨m,v,hm,hv,hve,ho⟩ := meet _ (positive _ hx n)
  have hvH : v ≤ H := hve.trans (le_max_right _ _)
  have hvm : T^[m+n+1] x = T v := by
    rw [Function.iterate_succ_apply',Function.iterate_add_apply,hm]
  obtain ⟨r,hrs,hr⟩ := first x (T v) ⟨_,hvm⟩
  have hxH : x ≤ H := le_max_left _ _
  obtain ⟨a,hap,ha,ha'⟩ := to_meeting hD hv ho hvH hx (by omega) hrs hr
  suffices ht : ∃ p, p^20 ≤ (D+1)*(4*H) ∧ n ≤ 89*p by
    obtain ⟨p,hp,hpn⟩ := ht
    refine (Nat.pow_le_pow_left hpn _).trans ?_
    rw [mul_pow]
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (89^20) hp
  by_cases hn : n ≤ r
  · exact ⟨a,ha,by omega⟩
  have htw : T^[r+1] x = T (T v) := by rw [Function.iterate_succ_apply',hr]
  have hrm : T^[m+n+1-(r+1)] (T (T v)) = T v := by
    rw [← htw,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega),hvm]
  obtain ⟨s,hss,hse⟩ := first _ _ ⟨_,hrm⟩
  have htv := step _ hv
  have htt := step _ htv.1
  obtain ⟨b,_,hb,hb'⟩ := to_meeting hD hv ho hvH htt.1 (by omega) hss hse
  have hlen : n < s+(r+1) := by
    by_contra! hle
    apply hs r (s+(r+1)) (by omega) hle
    rw [hr,Function.iterate_add_apply,htw,hse]
  exact ⟨max a b,bound_max ha hb,by omega⟩

end ShortFork
open ShortFork

theorem Conjectures.Collatz.EscapeForkShort : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; let F : ℕ → ℕ → ℕ → ℕ → Prop := fun x y i j => 0 < i ∧ 0 < j ∧ S x i ∧ S y j ∧ T^[i] x = T^[j] y ∧ T^[i - 1] x ≠ T^[j - 1] y; let d : ℕ → ℕ → ℕ → ℕ → ℕ := fun x y i j => (W x i - W y j) + (W y j - W x i); ((∃ D : ℕ, ∀ x y i : ℕ, 0 < x → 0 < y → F x y i 1 → d x y i 1 ^ 20 ≤ D * max x y) ↔ (∃ C : ℕ, ∀ x n : ℕ, 0 < x → S x n → n ^ 20 ≤ C * max x (T^[n] x))))) := by
  classical
  intro T S W F d
  constructor
  · rintro ⟨D,hD⟩
    exact ⟨89^20*(D+1)*4,from_rule hD⟩
  · rintro ⟨C,hC⟩
    refine ⟨2*C,?_⟩
    intro x y i hx hy hf
    obtain ⟨hi,_,hs,_,he,_⟩ := hf
    have hx' : W x i ≤ i := ShortFork.wle x i
    have hy' : W y 1 ≤ 1 := ShortFork.wle y 1
    have hd : d x y i 1 ≤ i := by unfold d; omega
    have ht : T^[i] x ≤ 2*y := he.le.trans (ShortFork.step y hy).2.1
    have hm : max x (T^[i] x) ≤ 2 * max x y := by omega
    refine (Nat.pow_le_pow_left hd _).trans ((hC x i hx hs).trans ?_)
    rw [show 2*C*max x y = C * (2 * max x y) by ring]
    exact Nat.mul_le_mul_left _ hm
