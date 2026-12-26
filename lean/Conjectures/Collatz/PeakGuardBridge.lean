import Mathlib
import Conjectures.Collatz.PeakTail
import Conjectures.Collatz.PeakArc
import Conjectures.Collatz.PeakTwoLows

/- Use the PeakPoints dyadic decomposition on indices of a simple path.
   Points whose next h steps do not fit in the path cost at most h.
   See the PeakTwoLows and PeakSmallPower arguments and the peak guide. -/
namespace OpenPath
open Finset Function

def T (x : ℕ) := if x % 2 = 0 then x/2 else (3*x+1)/2
def X (i x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i
def W (t x : ℕ) := ((range t).filter fun i => X i x % 2 = 1).card
def P (t x : ℕ) := (range (t+1)).sup fun i => X i x
def Simple (t x : ℕ) := Set.InjOn (fun i => X i x) (Set.Iic t)
def visits (t x h : ℕ) := (range (t+1)).filter fun i => X i x ≤ 2^h
def bad (h : ℕ) := (Finset.Icc 1 (2^h)).filter (fun x => 2^h < 4*3^W h x)

@[simp] lemma zero (x : ℕ) : X 0 x = x := rfl
lemma succ (i x : ℕ) : X (i+1) x = T (X i x) := rfl
lemma it (i x : ℕ) : X i x = T^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [succ,ih,iterate_succ_apply']

lemma add (i j x : ℕ) : X (i+j) x = X j (X i x) := by
  simp only [it,← iterate_add_apply,add_comm i]

lemma pos {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < X i x := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [succ,T]; split <;> omega

lemma shrink {h y : ℕ} (hy : 0 < y) (hb : y ≤ 2^(h+1))
    (hg : 4*3^W (h+1) y ≤ 2^(h+1)) : X (h+1) y ≤ 2^h := by
  have hp : 2^(h+1) * X (h+1) y ≤ 3^W (h+1) y * (y+2^(h+1)-1) :=
    (Conjectures.Collatz.PeakArc y (h+1) hy).1
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(h+1) by positivity)
  calc
    _ ≤ _ := hp
    _ ≤ 3^W (h+1) y * (4*2^h) := Nat.mul_le_mul_left _ (by rw [pow_succ] at hb ⊢;omega)
    _ = 4*3^W (h+1) y*2^h := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hg

lemma stepCount {t x : ℕ} (hx : 0 < x) (hs : Simple t x) (h : ℕ) :
    (visits t x (h+1)).card ≤ (bad (h+1)).card + (h+1) + (visits t x h).card := by
  let S := visits t x (h+1)
  let b := fun i => 2^(h+1) < 4*3^W (h+1) (X i x)
  let G := S.filter fun i => ¬b i
  let e := fun i : ℕ => t < i+(h+1)
  have info (i : ℕ) (hi : i ∈ S) : i ≤ t ∧ X i x ≤ 2^(h+1) := by
    simpa only [S,visits,mem_filter,mem_range,Nat.lt_succ_iff] using hi
  have hb : (S.filter b).card ≤ (bad (h+1)).card := by
    apply card_le_card_of_injOn (fun i => X i x)
    · intro i hi
      obtain ⟨hi',hb'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos hx _,(info i hi').2⟩,hb'⟩
    · exact Set.InjOn.mono (fun i hi => (info i (mem_filter.mp hi).1).1) hs
  have he : (G.filter e).card ≤ h+1 := by
    apply le_trans _ (card_range (h+1)).le
    apply card_le_card_of_injOn (fun i => t-i)
    · intro i hi
      apply mem_range.mpr
      have : t < i+(h+1) := (mem_filter.mp hi).2
      dsimp only; omega
    · intro i hi j hj eq
      have h1 := (info i (mem_filter.mp (mem_filter.mp hi).1).1).1
      have h2 := (info j (mem_filter.mp (mem_filter.mp hj).1).1).1
      dsimp only at eq; omega
  have hg : (G.filter fun i => ¬ e i).card ≤ (visits t x h).card := by
    apply card_le_card_of_injOn (fun i => i+(h+1))
    · intro i hi
      obtain ⟨hi',he'⟩ := mem_filter.mp hi
      obtain ⟨hS,hb'⟩ := mem_filter.mp hi'
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt he')),?_⟩
      rw [add]
      exact shrink (pos hx _) (info i hS).2 (le_of_not_gt hb')
    · intro i _ j _ hij; exact Nat.add_right_cancel hij
  have h1 : (S.filter b).card + G.card = S.card := card_filter_add_card_filter_not b
  have h2 := card_filter_add_card_filter_not (s:=G) e
  change S.card ≤ _
  omega

lemma dyadic :
    ∃ r c : ℝ, 1 < r ∧ r^20 < 2^19 ∧ 0 < c ∧
      ∀ t x, 0 < x → Simple t x → ∀ h, ((visits t x h).card:ℝ) ≤ c * r^h := by
  obtain ⟨r,hr,hq,ht⟩ : ∃ r : ℝ, 1 < r ∧ r^20 < 2^19 ∧
      ∀ h, ((bad h).card:ℝ) ≤ 4*r^h := Conjectures.Collatz.PeakTail
  have hr' : 0 < r := by linarith
  have hd : 0 < r-1 := by linarith
  let A := 4+1/(r-1)
  have hA : 1 ≤ A := by unfold A; linarith [show 0 < 1/(r-1) by positivity]
  let c := A*r/(r-1)
  have hc : 1 ≤ c := by
    unfold c
    rw [le_div_iff₀ hd]
    nlinarith
  have heq : A*r+c = c*r := by unfold c; field_simp; ring
  have hh (h : ℕ) : (h:ℝ) ≤ 1/(r-1)*r^h := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hd]
    linarith [one_add_mul_sub_le_pow (show -1 ≤ r by linarith) h]
  refine ⟨r,c,hr,hq,by linarith,?_⟩
  intro t x hx hs h
  induction h with
  | zero =>
    have h : (visits t x 0).card ≤ 1 := by
      apply le_trans _ (card_singleton (1:ℕ)).le
      apply card_le_card_of_injOn (fun i => X i x)
      · intro i hi
        have ha := (mem_filter.mp hi).2
        rw [pow_zero] at ha
        exact mem_singleton.mpr (le_antisymm ha (pos hx i))
      · exact Set.InjOn.mono (fun i hi =>
          Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)) hs
    rw [pow_zero,mul_one]
    exact (show ((visits t x 0).card:ℝ) ≤ 1 by exact_mod_cast h).trans hc
  | succ h ih =>
    have hu : ((visits t x (h+1)).card:ℝ) ≤ (bad (h+1)).card + ((h+1:ℕ):ℝ) +
        (visits t x h).card := by exact_mod_cast stepCount hx hs h
    calc
      _ ≤ _ := hu
      _ ≤ (4*r^(h+1)+1/(r-1)*r^(h+1)) + c*r^h :=
        by linarith only [ht (h+1),hh (h+1),ih]
      _ = (A*r+c)*r^h := by unfold A; ring
      _ = _ := by rw [heq,pow_succ'];ring

lemma peakLe {t x : ℕ} (j : ℕ) (hj : j ≤ t) : X j x ≤ P t x :=
  le_sup (f:=fun i => X i x) (mem_range.mpr (Nat.lt_succ_of_le hj))

lemma lengths {t x : ℕ} (hx : 0 < x) (hs : Simple t x) : t+1 ≤ P t x := by
  rw [←card_range (t+1)]
  apply le_trans _ (show (Icc 1 (P t x)).card ≤ P t x by simp)
  apply card_le_card_of_injOn (fun i => X i x)
  · intro i hi
    exact mem_Icc.mpr ⟨pos hx i, peakLe _ (Nat.le_of_lt_succ (mem_range.mp hi))⟩
  · exact Set.InjOn.mono (fun i hi => Nat.le_of_lt_succ (mem_range.mp hi)) hs

theorem boundSimple (b : ℕ) :
    ∃ B : ℕ, ∀ x t, 0 < x → Simple t x → P t x ^ 19 ≤ b * W t x ^ 20 →
      t ≤ B ∧ P t x ≤ B := by
  obtain ⟨r,c,hr,h20,hc,hd⟩ := dyadic
  have hp : 0 < r := by linarith
  have hh : 1 < (2:ℝ)^19/r^20 := (one_lt_div (by positivity)).mpr h20
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((2:ℝ)^19*b*c^20) hh
  refine ⟨2^k,?_⟩
  intro x t hx hs hb
  have hl := lengths hx hs
  let h := Nat.log 2 (P t x) + 1
  have hhigh : P t x ≤ 2^h := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hlow : 2^h ≤ 2 * P t x := by
    unfold h
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hw : W t x ≤ (visits t x h).card := by
    apply card_le_card
    intro i hi
    have ht := (mem_range.mp (mem_filter.mp hi).1).le
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(peakLe _ ht).trans hhigh⟩
  have hwr : (W t x:ℝ) ≤ c*r^h := (Nat.cast_le.mpr hw).trans (hd t x hx hs h)
  have hlow' : (2:ℝ)^h ≤ 2 * P t x := by exact_mod_cast hlow
  have hb' : (P t x:ℝ)^19 ≤ b * (W t x:ℝ)^20 := by exact_mod_cast hb
  have hrat : ((2:ℝ)^19/r^20)^h ≤ 2^19*b*c^20 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    calc
      _ = ((2:ℝ)^h)^19 := by rw [←pow_mul,mul_comm,pow_mul]
      _ ≤ (2 * (P t x:ℝ))^19 := pow_le_pow_left₀ (by positivity) hlow' _
      _ = 2^19*(P t x:ℝ)^19 := by ring
      _ ≤ 2^19*(b*(W t x:ℝ)^20) := mul_le_mul_of_nonneg_left hb' (by positivity)
      _ ≤ 2^19*(b*(c*r^h)^20) := by gcongr
      _ = _ := by rw [mul_pow,←pow_mul r,←pow_mul r,mul_comm h]; ring
  have hk' : h ≤ k := (pow_le_pow_iff_right₀ hh).mp (hrat.trans hk.le)
  have hP := hhigh.trans (Nat.pow_le_pow_right (by decide) hk')
  exact ⟨by omega,hP⟩


def G (t x : ℕ) := 0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧
    x % 2 = 1 ∧ X t x % 2 = 1 ∧ x % 3 ≠ 0 ∧ X t x % 3 ≠ 0 ∧
    2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧
      (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x)
def R (m a b : ℕ) := 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b
def D (t x : ℕ) := G t x ∧ (∃ a b : ℕ, R (min x (X t x)) a b ∧ b ≤ 2 * W t x)
def Short (B : ℕ) := ∀ x t, D t x → t ≤ B ∧ P t x ≤ B

lemma simple {t x : ℕ} (hg : G t x) : Simple t x := by
  obtain ⟨_,_,_,hne,_,_,_,_,_,hi⟩ := hg
  have no (i : ℕ) (h : i < t) : X i x ≠ X t x := by
    by_cases h0 : i = 0
    · simpa [h0] using hne
    exact ((le_max_right _ _).trans_lt (hi i (by omega) h)).ne'
  have dist (i j : ℕ) (h : i < j) (hj : j ≤ t) (e : X i x = X j x) : False := by
    apply no (i+(t-j)) (by omega)
    rw [add,e,←add,Nat.add_sub_of_le hj]
  intro i hi' j hj' he
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact dist i j h hj' he
  · exact dist j i h hi' he.symm

lemma boundD (hb : ∃ c : ℕ, 0 < c ∧ ∀ x t, D t x → P t x ^ 19 ≤ c*W t x ^ 20) :
    ∃ B, Short B := by
  obtain ⟨c,_,hc⟩ := hb
  obtain ⟨B,hB⟩ := boundSimple c
  refine ⟨B,fun x t h => hB x t (lt_trans (by decide) h.1.2.1) (simple h.1) (hc x t h)⟩

lemma sizeFromR {m a b : ℕ} (hm : 0 < m) (hr : R m a b) : a ≤ 2*b := by
  apply (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m^b by positivity)
  apply hr.2.2.trans
  rw [pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (by norm_num;omega) _

lemma lowPoint {m A B : ℕ} (hb : Short B) (hm : 1 < m) (ha : 0 < A)
    (he : X A m = m) (hmin : ∀ i, 0 < i → i < A → m < X i m) :
    m ≤ B ∧ A ≤ 4*B := by
  obtain ⟨j,hj,hjA,_,hg1,hg2,hr,hs⟩ := Conjectures.Collatz.PeakTwoLows m A hm ha he hmin
  change G j m at hg1
  change G (A-j) (X j m) at hg2
  change R m A (W A m) at hr
  change W j m < W A m ∧ W A m ≤ 2*W j m ∨
    W (A-j) (X j m) < W A m ∧ W A m ≤ 2*W (A-j) (X j m) at hs
  have hlow := hmin j hj hjA
  have hlen := sizeFromR (by omega) hr
  have transfer (x t : ℕ) (g : G t x) (hl : min x (X t x) = m)
      (hw : W A m ≤ 2*W t x) : m ≤ B ∧ A ≤ 4*B := by
    have hd : D t x := ⟨g,A,W A m,by rwa [hl], hw⟩
    obtain ⟨ht,hp⟩ := hb _ _ hd
    have hx : x ≤ P t x := peakLe 0 (by omega)
    have hw' : W t x ≤ t := (card_filter_le _ _).trans_eq (card_range _)
    exact ⟨hl.symm.trans_le ((min_le_left _ _).trans (hx.trans hp)),by omega⟩
  rcases hs with hs|hs
  · exact transfer _ _ hg1 (min_eq_left hlow.le) hs.2
  · apply transfer _ _ hg2 _ hs.2
    rw [←add,Nat.add_sub_of_le hjA.le,he,min_eq_right hlow.le]

lemma double (x i : ℕ) : X i x ≤ 2^i*x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [succ,pow_succ',mul_assoc,T]
    split <;> omega

lemma one (i : ℕ) : X i 1 ≤ 2 := by
  induction i with
  | zero => simp
  | succ i ih => rw [succ,T]; split <;> omega


lemma allCycles {B : ℕ} (hb : Short B) :
    ∃ N : ℕ, ∀ x k, 0 < x → 0 < k → X k x = x → x ≤ N := by
  refine ⟨max 2 (2^(4*B)*B),?_⟩
  intro x k hx hk he
  rw [it] at he
  have hper : IsPeriodicPt T k x := he
  have hpx : x ∈ periodicPts T := ⟨k,hk,hper⟩
  let A := minimalPeriod T x
  have ha : 0 < A := hper.minimalPeriod_pos hk
  obtain ⟨i,hi,hmin⟩ := exists_min_image (range A) (fun i => X i x)
    (nonempty_range_iff.mpr ha.ne')
  let m := X i x
  have hm : 0 < m := pos hx i
  have hpa : minimalPeriod T m = A := by
    unfold m A
    rw [it,minimalPeriod_apply_iterate hpx]
  have hcyc : X A m = m := by rw [it,←hpa,iterate_minimalPeriod]
  have hret : X (A-i) m = x := by
    unfold m
    rw [←add,Nat.add_sub_of_le (mem_range.mp hi).le,it]
    exact iterate_minimalPeriod
  have hbottom (j : ℕ) (hj : 0 < j) (hl : j < A) : m < X j m := by
    have hh : m ≤ X j m := by
      have h : m ≤ X ((i+j) % A) x := hmin _ (mem_range.mpr (Nat.mod_lt _ ha))
      rw [it,iterate_mod_minimalPeriod_eq,←it,add] at h
      exact h
    apply lt_of_le_of_ne hh
    intro heq
    have hpj : IsPeriodicPt T j m := (it j m).symm.trans heq.symm
    exact hl.not_ge (hpa.symm.trans_le (hpj.minimalPeriod_le hj))
  by_cases hm1 : m = 1
  · apply le_trans _ (le_max_left _ _)
    rw [←hret,hm1]
    exact one _
  obtain ⟨hmB,hAB⟩ := lowPoint hb (by omega) ha hcyc hbottom
  exact hret.symm.trans_le ((double _ _).trans ((Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (show A-i ≤ 4*B by omega)) hmB).trans
    (le_max_right _ _)))

end OpenPath

theorem Conjectures.Collatz.PeakGuardBridge : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ := fun t x => (Finset.range (t + 1)).sup (fun i => X i x); let G : ℕ → ℕ → Prop := fun t x => 0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧ x % 2 = 1 ∧ X t x % 2 = 1 ∧ x % 3 ≠ 0 ∧ X t x % 3 ≠ 0 ∧ 2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧ (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x); let R : ℕ → ℕ → ℕ → Prop := fun m a b => 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b; let D : ℕ → ℕ → Prop := fun t x => G t x ∧ (∃ a b : ℕ, R (min x (X t x)) a b ∧ b ≤ 2 * W t x); (∃ c : ℕ, 0 < c ∧ ∀ x t : ℕ, D t x → (P t x) ^ 19 ≤ c * (W t x) ^ 20) → ((∃ B : ℕ, ∀ x t : ℕ, D t x → t ≤ B ∧ P t x ≤ B) ∧ (∃ N : ℕ, ∀ x k : ℕ, 0 < x → 0 < k → X k x = x → x ≤ N)))) := by
  dsimp only
  intro h
  obtain ⟨B,hB⟩ := OpenPath.boundD h
  exact ⟨⟨B,hB⟩,OpenPath.allCycles hB⟩
