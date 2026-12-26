import Conjectures.Oeis.A153330Goal3.Strata.Live
import Conjectures.Oeis.A153330Goal3.Strata.TauSound

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Drift
open Strata.Grid Strata.Term Finset

variable {s k n x r i j : ℕ} {z ze zo y : ℚ}

def AP : Prop := ∀ s : ℕ, 5 ≤ s → s ≤ 70 → portion s caps = true

theorem grid_max (hi : i < N) : G i < Z := by
  have hh : (level i:ℚ) < 21474836480 := by exact_mod_cast (get_all hi).2.2.2.2.1
  unfold G Z
  rw [show H = 320 by rfl]
  push_cast
  linarith

theorem grid_start : G 0 = 2 := by norm_num [G,level,H]

theorem grid_active (hr : UnitR r) (hi : i < N) :
    initial r ≤ i ↔ C r < G i := by
  rw [valid_iff hr hi,C,G,div_lt_div_iff₀ (by norm_num)
    (by exact_mod_cast h_pos : (0:ℚ) < H),mul_comm _ (H:ℚ),mul_comm _ 100]
  norm_cast

theorem grid_even (hi : i < N) : G i / 2 ≤ G (i-H) := by
  rcases (get_all hi).2.2.2.2.2 with h|h
  · rw [Nat.sub_eq_zero_of_le h.le,grid_start]
    have hh := level_mono (show i ≤ H from h.le) (by decide : H < N)
    have ht : (level i:ℚ) ≤ 1280 := by exact_mod_cast hh
    unfold G
    rw [show H = 320 by rfl]
    push_cast
    linarith
  · have ht : (level i:ℚ) ≤ 2*level (i-H) := by exact_mod_cast h
    unfold G
    rw [show H = 320 by rfl] at ht ⊢
    push_cast
    linarith

def edge := Z * (123/100)^2
def across (i : ℕ) := if next i < N then G (next i) else edge

theorem grid_odd (hi : i < N) (hn : next i < N) : 3*(G i + 1)/2 ≤ G (next i) := by
  have hh : (3:ℚ)*(level i + H) ≤ 2*level (next i) := by
    exact_mod_cast ((index_ok hi).2.2.resolve_left hn.ne)
  unfold G
  rw [show H = 320 by rfl] at hh ⊢
  push_cast at hh ⊢
  linarith

theorem grid_push (hi : i < N) : Transfer (G i) (G (i-H)) (across i) := by
  intro x hx
  split
  next he =>
    rw [push_even hx he]
    exact grid_even hi
  next he =>
    have hu := grid_max hi
    unfold Z at hu
    apply le_trans (push_odd hx (by omega) (by linarith))
    unfold across
    split
    next hn => exact grid_odd hi hn
    next => unfold edge Z; linarith

theorem P_paths (hr : UnitR r) (hi : i < N) (hs : 4 ≤ s) (hx : x % 81=r) (k : ℕ) :
    P k k s x (G i) ≤ (paths k r i:ℚ)/2^k := by
  induction k generalizing i s r x with
  | zero =>
    rw [paths,active]
    split
    · simpa using P_le 0 0 s x (G i)
    next ht =>
      rw [P_zero hs hx (not_lt.mp (mt (grid_active hr hi).mpr ht))]
      simp
  | succ k ih =>
    rw [paths,active]
    split
    next ht =>
      have he : P k k s (E s x) (G (i-H)) ≤
          (left (paths k (e r)) i:ℚ)/2^k := by
        have hh := ih (e_good hr) (by omega : i-H < N) hs ((E_mod hs x).trans (by rw [hx]))
        unfold left
        split
        next hl =>
          rw [Nat.sub_eq_zero_of_le hl.le,grid_start,
            P_zero hs ((E_mod hs x).trans (show e (x % 81)=e r by rw [hx]))
              (show 2 ≤ C (e r) by linarith [(weight_bounds (e_good hr)).1])]
          simp
        next => exact hh
      have ho : P k k (s+1) (O s x) (across i) ≤
          (right (paths k (o r)) (2^k) i:ℚ)/2^k := by
        unfold across right
        split
        next hn =>
          exact ih (o_good r) hn (by omega) ((O_mod hs x).trans (by rw [hx]))
        next =>
          rw [Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]
          apply P_le
      apply (P_split (grid_push hi) _ _ _ _).trans
      rw [branch,Nat.cast_add,pow_succ,← div_div,add_div (_:ℚ) (_:ℚ) ((2:ℚ)^k)]
      exact div_le_div_of_nonneg_right (add_le_add he ho) (by norm_num : (0:ℚ)≤2)
    next ht =>
      rw [P_zero hs hx (not_lt.mp (mt (grid_active hr hi).mpr ht))]
      simp

theorem cap_size : caps.all (fun p => decide (p.1 ≤ 131072)) = true := by decide +kernel

theorem P_cap (ap : AP) (hi : i < N) (hs : 5 ≤ s) (hu : s ≤ 70) (x : ℕ) :
    P 24 10 s x (G i) ≤ (B i:ℚ)/1024 := by
  classical
  rcases cap_ok hi with h|⟨⟨w,c⟩,hp,hc,hw⟩
  · rw [h]
    norm_num
    apply P_le
  change c = B i at hc
  change 16 * level i ≤ w*H at hw
  have hh : w ≤ 131072 := of_decide_eq_true (List.all_eq_true.mp cap_size _ hp)
  have hn : (16:ℚ)*G i ≤ w := by
    rw [G,← mul_div_assoc,div_le_iff₀ (by exact_mod_cast h_pos : (0:ℚ)<H)]
    exact_mod_cast hw
  let v := fun j : ℕ => if Alive 24 (x+3^s*j) (G i) then (1:ℕ) else 0
  have ht : ∑ j ∈ range 1024, v j ≤ c := by
    apply bounded_count (x := x) (ap s hs hu) hp
    · intro j _; unfold v; split <;> omega
    · intro j _ hj
      by_cases h : Alive 24 (x+3^s*j) (G i)
      · exact h.passed hn hh
      · simp [v,h] at hj
  have he : ∀ j, win 24 (x+3^s*j) (G i) = (v j:ℚ) := by
    intro j
    simp [win,v]
  rw [← hc,P,show 2^10=1024 by rfl,show (2:ℚ)^10=1024 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [he,← Nat.cast_sum]
  exact_mod_cast ht

theorem P_Q (ap : AP) (hr : UnitR r) (hi : i < N)
    (hs : 5 ≤ s) (hu : s ≤ 70) (hx : x % 81 = r) :
    P 24 10 s x (G i) ≤ (Q r i:ℚ)/1024 := by
  unfold Q
  rcases min_choice (paths 10 r i) (B i) with h|h
  · rw [h]
    have he := P_paths hr hi (by omega : 4 ≤ s) hx 10
    rw [show (2:ℚ)^10 = 1024 by norm_num] at he
    exact (P_mono (by decide : 10≤24) le_rfl).trans he
  · rw [h]
    exact P_cap ap hi hs hu x

end Strata.Drift

/-!
A single bound must work for arbitrary choices of progression start
at each length. Only the common ternary residue is fixed.
-/
namespace Strata.Drift
open Strata.Grid Strata.Term Finset

variable {n k s L x r i : ℕ} {z ze zo y t : ℚ} {a : ℕ → ℕ}

def Fits (a : ℕ → ℕ) (r : ℕ) : Prop := ∀ j, a j % 81 = r

def east (s : ℕ) (a : ℕ → ℕ) := fun j => E s (a j)
def west (s : ℕ) (a : ℕ → ℕ) := fun j => O s (a j)
def rest (a : ℕ → ℕ) := fun j => a (j+1)

theorem Fits.east (ha : Fits a r) (hs : 4 ≤ s) : Fits (Drift.east s a) (e r) :=
  fun j => (E_mod hs _).trans (congrArg e (ha j))

theorem Fits.west (ha : Fits a r) (hs : 4 ≤ s) : Fits (Drift.west s a) (o r) :=
  fun j => (O_mod hs _).trans (congrArg o (ha j))

theorem Fits.rest (ha : Fits a r) : Fits (Drift.rest a) r := fun _ => ha _

noncomputable def Plain (n L s : ℕ) (a : ℕ → ℕ) (z : ℚ) :=
  ∑ j ∈ range L, P (n+j) (n+j) s (a j) z

theorem plain_zero (hs : 4 ≤ s) (ha : Fits a r) (hz : z ≤ C r) :
    Plain n L s a z = 0 := sum_eq_zero fun j _ => P_zero hs (ha j) hz

theorem plain_mono (hy : z ≤ y) : Plain n L s a z ≤ Plain n L s a y :=
  sum_le_sum (fun _ _ => P_mono le_rfl hy)

theorem plain_split (ht : Transfer z ze zo) (n L s : ℕ) (a : ℕ → ℕ) :
    Plain (n+1) L s a z ≤ (Plain n L s (east s a) ze + Plain n L (s+1) (west s a) zo)/2 := by
  rw [Plain,Plain,Plain,← sum_add_distrib,Finset.sum_div]
  apply sum_le_sum
  intro j _
  rw [show n+1+j=n+j+1 by omega]
  exact P_split ht _ _ _ _

theorem plain_reduce (ht : Transfer z ze zo) (L s : ℕ) (a : ℕ → ℕ) :
    Plain 0 (L+1) s a z ≤ 1 +
      (Plain 0 L s (east s (rest a)) ze + Plain 0 L (s+1) (west s (rest a)) zo)/2 := by
  have he : Plain 0 (L+1) s a z = P 0 0 s (a 0) z + Plain 1 L s (rest a) z := by
    rw [Plain, sum_range_succ',add_comm,Plain]
    simp only [Nat.zero_add,rest,add_comm 1]
  rw [he]
  exact add_le_add (P_le _ _ _ _ _) (plain_split ht 0 L s _)

theorem plain_pad (n L s : ℕ) (a : ℕ → ℕ) (z : ℚ) :
    Plain n L s a z ≤ Plain 0 (n+L) s (fun i => a (i-n)) z := by
  rw [Plain,Plain,sum_range_add]
  simp only [zero_add,Nat.add_sub_cancel_left]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => P_nonneg ..)

theorem push_big (ht : 1 ≤ t) :
    Transfer (Z*t^2) (Z*t^2/2) (Z*(123/100*t)^2) := by
  intro x hx
  split
  next he => rw [push_even hx he]
  next he =>
    have ho : x % 2=1 := by omega
    have hn : (86973087744 : ℚ) < x := by exact_mod_cast hx
    have hc : 2*(shortcutStep x:ℚ) = 3*x+1 := by
      exact_mod_cast (show 2*shortcutStep x=3*x+1 by rw [step_odd ho]; omega)
    have hh : (shortcutStep x:ℚ)/x ≤ 151/100 := by
      rw [div_le_iff₀ (by linarith : (0:ℚ)<x)]
      linarith
    rw [push,ite_eq_left ho]
    unfold Z
    apply (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℚ)≤67108864*t^2+1000/1001)).trans
    nlinarith [sq_nonneg (t-1)]

theorem bridge_exists (ht : 1 ≤ t) (hl : 71/100*t < 1) :
    ∃ i, i < N ∧ Z*t^2/2 ≤ G i := by
  refine ⟨7999,by decide,?_⟩
  have h : t^2 < (100/71:ℚ)^2 := by
    apply pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  norm_num [G,Z,level,H]
  linarith

theorem bridge_low (ht : 1 ≤ t) (hy : Z*t^2/2 ≤ G i) : 24*H ≤ i := by
  by_contra h
  have hh : H = 320 := rfl
  have hv := level_mono (by omega : i ≤ 7679) (by decide : 7679 < N)
  have hv' : (level i:ℚ) ≤ 10720641024 := by exact_mod_cast hv
  norm_num [G,H,Z] at hy
  nlinarith [sq_nonneg (t-1)]

private theorem bridge_calc (u v : ℕ) (ht : 1 ≤ t) (ho : (v:ℚ)/H < Z*t^2/2)
    (hn : u*u*height ≤ 32000^2*v) : (u:ℚ)/64 ≤ 500*(71/100*t) := by
  have hu : (u:ℚ)*u*height ≤ 32000^2 * (v:ℚ) := by exact_mod_cast hn
  rw [show height = 21474836480 from rfl] at hu
  rw [show H = 320 from rfl, Z] at ho
  push_cast at ho hu
  have hp : (u:ℚ)^2 ≤ (22720*t)^2 := by linarith only [ho,hu,sq_nonneg t]
  have hq : (u:ℚ) ≤ 22720*t := le_of_sq_le_sq hp (by linarith)
  linarith

theorem bridge_upper (ht : 1 ≤ t) (hi : i < N) (hm : 24*H ≤ i)
    (ho : G (i-1) < Z*t^2/2) : (U i:ℚ)/64 ≤ 500*(71/100*t) :=
  bridge_calc _ _ ht ho ((upper_ok hi).2.1.resolve_left (not_lt.mpr hm))

theorem grid_bridge (ht : 1 ≤ t) (hl : 71/100*t < 1) :
    ∃ i, i < N ∧ Z*t^2/2 ≤ G i ∧ (U i:ℚ)/64 ≤ 500*(71/100*t) := by
  have he := bridge_exists ht hl
  obtain ⟨i,hi,hmin⟩ : ∃ i, (i < N ∧ Z*t^2/2 ≤ G i) ∧
      ∀ j, (j < N ∧ Z*t^2/2 ≤ G j) → i ≤ j :=
    ⟨Nat.find he,Nat.find_spec he, fun _ h => Nat.find_min' he h⟩
  have hm := bridge_low ht hi.2
  refine ⟨i,hi.1,hi.2,bridge_upper ht hi.1 hm ?_⟩
  by_contra! h
  have hh' : i ≤ i-1 := hmin (i-1) ⟨by have := hi.1; omega,h⟩
  have hh := h_pos
  omega

end Strata.Drift

/-!
A bound uniform in the number of future levels. Above the grid we use a
square-root estimate stated with a rational parameter t.
-/
namespace Strata.Drift
open Strata.Grid Strata.Term
variable {i s r L : ℕ} {a : ℕ → ℕ} {t : ℚ}

def FiniteEstimate (L : ℕ) : Prop :=
  ∀ {a r s i}, UnitR r → Fits a r → 4 ≤ s → i < N →
    Plain 0 L s a (G i) ≤ (U i:ℚ)/64

def LargeEstimate (L : ℕ) : Prop :=
  ∀ {a r s}, UnitR r → Fits a r → 4 ≤ s → ∀ t : ℚ, 1 ≤ t →
    Plain 0 L s a (Z*t^2) ≤ 500*t

theorem large_next (hf : FiniteEstimate L) (hg : LargeEstimate L) : LargeEstimate (L+1) := by
  intro a r s hr ha hs t ht
  have he : Plain 0 L s (east s (rest a)) (Z*t^2/2) ≤ 500*(71/100*t) := by
    by_cases h : 1 ≤ 71/100*t
    · have hx : Z*t^2/2 ≤ Z*(71/100*t)^2 := by
        unfold Z
        linarith only [sq_nonneg t]
      exact (plain_mono hx).trans (hg (e_good hr) (ha.rest.east hs) hs _ h)
    · obtain ⟨j,hj,hz,hu⟩ := grid_bridge ht (lt_of_not_ge h)
      exact (plain_mono hz).trans ((hf (e_good hr) (ha.rest.east hs) hs hj).trans hu)
  have ho := hg (o_good r) (ha.rest.west hs) (by omega : 4 ≤ s+1) (123/100*t) (by linarith)
  exact (plain_reduce (push_big ht) _ _ _).trans (by linarith only [he,ho,ht])

theorem even_plain (hf : FiniteEstimate L) (hr : UnitR r) (ha : Fits a r)
    (hs : 4 ≤ s) (hi : i < N) : Plain 0 L s a (G (i-H)) ≤ (below i:ℚ)/64 := by
  unfold below
  split
  next h =>
    have hc := (weight_bounds hr).1
    rw [Nat.sub_eq_zero_of_le h.le,grid_start,plain_zero hs ha (show 2 ≤ C r by linarith)]
    norm_num
  next => exact hf hr ha hs (by omega)

theorem push_adapt (hi : i < N) :
    Transfer (G i) (G (i-H)) (3*(G i+1)/2) := by
  intro x hx
  split
  next he => rw [push_even hx he]; exact grid_even hi
  next he =>
    have hu := grid_max hi
    unfold Z at hu
    exact push_odd hx (by omega) (by linarith)

private theorem scale_up {l v : ℕ} (h : 32000^2*3*(l + H) ≤ 2*height*v^2) :
    3*((l:ℚ)/H+1)/2 ≤ Z*((v:ℚ)/32000)^2 := by
  have hn : (32000:ℚ)^2*3*(l + (H:ℚ)) ≤ 2*height*(v:ℚ)^2 := by exact_mod_cast h
  rw [show height=21474836480 from rfl,show H=320 from rfl] at hn
  rw [show H=320 from rfl,Z]
  push_cast at hn ⊢
  linarith only [hn]

theorem odd_plain (hf : FiniteEstimate L) (hg : LargeEstimate L) (hr : UnitR r)
    (ha : Fits a r) (hs : 4 ≤ s) (hi : i < N)
    (hu : if next i = N then
         32000 ≤ slack i ∧ 32000^2*3*(level i + H) ≤ 2*height*slack i^2
       else U (next i) ≤ slack i) :
    Plain 0 L s a (3*(G i+1)/2) ≤ (slack i:ℚ)/64 := by
  split at hu
  · have hp : (32000:ℚ) ≤ slack i := by exact_mod_cast hu.1
    have hh := hg hr ha hs (slack i / 32000) (by linarith only [hp])
    exact (plain_mono (scale_up hu.2)).trans (hh.trans (by linarith only))
  next h =>
    have he := (index_ok hi).2.1
    have hn : next i < N := by omega
    exact (plain_mono (grid_odd hi hn)).trans ((hf hr ha hs hn).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hu) (by norm_num)))

theorem finite_next (hf : FiniteEstimate L) (hg : LargeEstimate L) :
    FiniteEstimate (L+1) := by
  intro a r s i hr ha hs hi
  by_cases h : G i ≤ C r
  · rw [plain_zero hs ha h]
    positivity
  have hk : ¬2*level i < 7*H := by
    have hh := (weight_bounds hr).1
    unfold G at h
    rw [show H=320 from rfl] at h ⊢
    push_cast at h
    have hu : (7:ℚ)*320 ≤ 2*level i := by linarith only [h,hh]
    exact not_lt.mpr (by exact_mod_cast hu)
  obtain ⟨hc,hu⟩ := (upper_ok hi).2.2.resolve_left hk
  have he := even_plain hf (e_good hr) (ha.rest.east hs) hs hi
  have ho := odd_plain hf hg (o_good r) (ha.rest.west hs) (by omega : 4 ≤ s+1) hi hu
  have heq : 128 + (below i:ℚ) + slack i ≤ 2*U i := by
    exact_mod_cast (show 128 + below i + slack i ≤ 2*U i by unfold slack; omega)
  exact (plain_reduce (push_adapt hi) _ _ _).trans (by linarith only [he,ho,heq])

theorem lifetime (L : ℕ) : FiniteEstimate L ∧ LargeEstimate L := by
  induction L with
  | zero =>
    constructor
    · intro a r s i hr ha hs hi
      simp only [Plain,Finset.range_zero,Finset.sum_empty]
      positivity
    · intro a r s hr ha hs t ht
      simp only [Plain,Finset.range_zero,Finset.sum_empty]
      linarith
  | succ L ih => exact ⟨finite_next ih.1 ih.2,large_next ih.1 ih.2⟩

theorem plain_edge (hr : UnitR r) (ha : Fits a r) (hs : 4 ≤ s) (n L : ℕ) :
    Plain n L s a edge ≤ 615 := by
  have h : Fits (fun j => a (j-n)) r := fun _ => ha _
  exact (plain_pad n L s a edge).trans
    (((lifetime (n+L)).2 hr h hs (123/100) (by norm_num)).trans (by norm_num))

end Strata.Drift

end A153330Goal3Proof
