import Mathlib

/- Sign expansion as in the public round 3 trace_plus guide. The character
   orthogonality proof is adapted from my TraceIntegerThreshold proof. -/
namespace PeakWeights
open Finset Function
noncomputable section
def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
def V (n : ℕ) := Icc 3 (6 * n + 2)
def E (n : ℕ) := (V n).filter (fun x => T x ≤ 6 * n + 2)
def I (n : ℕ) := (E n).powerset.filter (fun s => s.image T = s)
def sg (s : Finset ℕ) (x : ℕ) : ℝ := if x ∈ s then -1 else 1
def phase (s : Finset ℕ) (x : ℕ) := sg s x * sg s (T x)
lemma cardV (n : ℕ) : (V n).card = 6*n := by rw [V, Nat.card_Icc]; omega
lemma sg_sq (s : Finset ℕ) (x : ℕ) : sg s x * sg s x = 1 := by
  unfold sg
  split <;> norm_num

lemma orth (n : ℕ) (S : Finset ℕ) (hs : S ⊆ V n) :
    (∑ g ∈ (V n).powerset, ∏ x ∈ S, phase g x) =
    if S.image T = S then (2:ℝ) ^ (6*n) else 0 := by
  split
  next he =>
    have hinj : Set.InjOn T (↑S : Set ℕ) := card_image_iff.mp (by rw [he])
    have hg (g : Finset ℕ) : (∏ x ∈ S, phase g x) = 1 := by
      unfold phase
      rw [prod_mul_distrib, ← prod_image hinj, he, ← prod_mul_distrib]
      simp [sg_sq]
    simp [hg, card_powerset, cardV]
  next he =>
    obtain ⟨a, ha, hna⟩ := not_subset.mp (show ¬ S ⊆ S.image T from
      fun hh => he (eq_of_subset_of_card_le hh card_image_le).symm)
    have hv := hs ha
    let W := (V n).erase a
    have ht : V n = insert a W := (insert_erase hv).symm
    have hc (g : Finset ℕ) (hg : g ∈ W.powerset) :
        (∏ x ∈ S, phase (insert a g) x) = - ∏ x ∈ S, phase g x := by
      have hn : a ∉ g := fun h => (mem_erase.mp (mem_powerset.mp hg h)).1 rfl
      have hm (x : ℕ) (hx : x ∈ S) : T x ≠ a := fun eq => hna (mem_image.mpr ⟨x,hx,eq⟩)
      rw [← mul_prod_erase _ _ ha, ← mul_prod_erase S (phase g) ha]
      have hsame : (∏ x ∈ S.erase a, phase (insert a g) x) = ∏ x ∈ S.erase a, phase g x := by
        apply prod_congr rfl
        intro x hx
        obtain ⟨hne, hx⟩ := mem_erase.mp hx
        simp [phase, sg, hne, hm x hx]
      rw [hsame]
      have hf : phase (insert a g) a = - phase g a := by simp [phase, sg, hm a ha, hn]; split <;> norm_num
      rw [hf, neg_mul]
    rw [ht, sum_powerset_insert (show a ∉ W from notMem_erase _ _),
      sum_congr rfl hc, sum_neg_distrib, add_neg_cancel]


def wt (g : Finset ℕ) (x : ℕ) : ℕ :=
  if (x ∈ g ↔ T x ∈ g) then 1 else if x % 2 = 0 then 3 else 2
def W (n : ℕ) := ∑ g ∈ (V n).powerset, ∏ x ∈ E n, wt g x
def a (x : ℕ) : ℝ := if x % 2 = 0 then 2 else 3/2
def b (x : ℕ) : ℝ := -1 / (if x % 2 = 1 then 3 else 2)
def w (S : Finset ℕ) := ∏ x ∈ S, b x
def Z (n : ℕ) := ∑ S ∈ I n, w S
def D (n : ℕ) := (2:ℝ)^(6*n) * ∏ x ∈ E n, a x

lemma Wpos (n : ℕ) : 0 < (W n:ℝ) := by
  suffices 0 < W n by exact_mod_cast this
  apply sum_pos _ ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  intro g _
  apply prod_pos
  intro x _
  unfold wt
  split_ifs <;> decide

lemma expansion (g : Finset ℕ) (x : ℕ) :
    (wt g x : ℝ) = a x * (1 + b x * phase g x) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
    by_cases hx : x ∈ g <;> by_cases ht : T x ∈ g <;>
      norm_num [wt, a, b, phase, sg, hx, ht, h]

lemma weight (n : ℕ) : (W n:ℝ) = D n * Z n := by
  rw [W, Nat.cast_sum]
  simp_rw [Nat.cast_prod, expansion, prod_mul_distrib, prod_one_add, prod_mul_distrib]
  rw [← mul_sum, sum_comm]
  unfold D Z I
  rw [mul_comm ((2:ℝ)^(6*n)), mul_assoc]
  congr 1
  rw [sum_filter, mul_sum]
  apply sum_congr rfl
  intro S hs
  have hv : S ⊆ V n := (mem_powerset.mp hs).trans (filter_subset _ _)
  rw [← mul_sum, orth n S hv]
  unfold w
  split <;> ring

lemma edgeStep (n : ℕ) :
    E (n+1) = insert (6*n+4) (insert (6*n+6) (insert (6*n+8)
      (insert (4*n+3) (insert (4*n+5) (E n))))) := by
  ext x
  simp only [E, mem_filter, V, mem_Icc, mem_insert]
  unfold T
  split <;> omega

lemma scale (n : ℕ) : D (n+1) = 1152 * D n := by
  unfold D
  rw [edgeStep, prod_insert, prod_insert, prod_insert, prod_insert, prod_insert]
  · rw [show 6*(n+1)=6*n+6 by omega, pow_add]
    have he (x : ℕ) (h : x % 2 = 0) : a x = 2 := by simp [a,h]
    have ho (x : ℕ) (h : x % 2 = 1) : a x = 3/2 := by simp [a,h]
    rw [he (6*n+4) (by omega), he (6*n+6) (by omega), he (6*n+8) (by omega),
      ho (4*n+3) (by omega), ho (4*n+5) (by omega)]
    ring
  all_goals
    simp only [mem_insert, E, mem_filter, V, mem_Icc]
    unfold T
    split <;> omega

def M (n : ℕ) := 6*n+8
def P (n d : ℕ) := 0 < d ∧ T^[d] (M n) = M n ∧ ∀ i < d, T^[i] (M n) ≤ M n
def C (n d : ℕ) := (range d).image fun i => T^[i] (M n)
def clock (n : ℕ) := minimalPeriod T (M n)
def odds (n d : ℕ) := ((range d).filter fun i => T^[i] (M n) % 2 = 1).card

lemma inv {n : ℕ} {S : Finset ℕ} : S ∈ I n ↔ S ⊆ V n ∧ S.image T = S := by
  rw [I, mem_filter, mem_powerset]
  constructor
  · exact fun h => ⟨h.1.trans (filter_subset _ _), h.2⟩
  rintro ⟨h,he⟩
  refine ⟨?_,he⟩
  intro x hx
  have ht : T x ∈ S := he ▸ mem_image_of_mem T hx
  exact mem_filter.mpr ⟨h hx, (mem_Icc.mp (h ht)).2⟩

lemma closed {S : Finset ℕ} (h : S.image T = S) :
    Set.MapsTo T (↑S : Set ℕ) (↑S : Set ℕ) := by
  intro x hx
  change T x ∈ S
  rw [← h]
  exact mem_image_of_mem T hx

lemma older (n : ℕ) : I n ⊆ I (n+1) := by
  intro S hs
  obtain ⟨h,he⟩ := inv.mp hs
  refine inv.mpr ⟨?_,he⟩
  intro x hx
  have ht := mem_Icc.mp (h hx)
  exact mem_Icc.mpr (by omega)

lemma absent {n : ℕ} {S : Finset ℕ} (h : S ∈ I n) : M n ∉ S := by
  intro hm
  have hv := mem_Icc.mp ((inv.mp h).1 hm)
  unfold M at hv
  omega

lemma old {n : ℕ} {S : Finset ℕ} (h : S ∈ I (n+1)) (hn : M n ∉ S) : S ∈ I n := by
  obtain ⟨hs,he⟩ := inv.mp h
  refine inv.mpr ⟨?_, he⟩
  intro x hx
  let y := S.max' ⟨x,hx⟩
  have hy : y ∈ S := max'_mem _ _
  have hyx : x ≤ y := le_max' _ _ hx
  have hv := mem_Icc.mp (hs hy)
  have hvx := mem_Icc.mp (hs hx)
  have ne : y ≠ 6*n+8 := by intro e; apply hn; unfold M; rwa [← e]
  have hty : T y ≤ y := le_max' _ _ (show T y ∈ S from closed he hy)
  obtain ⟨z,hz,ez⟩ := mem_image.mp (show y ∈ S.image T by rwa [he])
  have hzy : z ≤ y := le_max' _ _ hz
  apply mem_Icc.mpr
  unfold T at ez hty
  split at ez <;> split at hty <;> omega

lemma detects {n : ℕ} {S : Finset ℕ} (hs : S ∈ I (n+1)) (hm : M n ∈ S) :
    ∃ d, P n d := by
  obtain ⟨hv, he⟩ := inv.mp hs
  have hf := closed he
  have hi : Set.InjOn T (↑S : Set ℕ) := card_image_iff.mp (by rw [he])
  have hmem (i : ℕ) : T^[i] (M n) ∈ S := hf.iterate i hm
  have hcard : S.card < (range (S.card+1)).card := by simp
  obtain ⟨i, _, j, _, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    hcard (f := fun i => T^[i] (M n)) (fun i _ => hmem i)
  have ret (u v : ℕ) (lt : u < v) (e : T^[u] (M n) = T^[v] (M n)) : P n (v-u) := by
    refine ⟨by omega, hi.iterate hf u (hmem (v-u)) hm ?_, ?_⟩
    · rw [← iterate_add_apply, Nat.add_sub_cancel' lt.le, e]
    · intro r _
      have := (mem_Icc.mp (hv (hmem r))).2
      change T^[r] (M n) ≤ 6*n+8
      omega
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨_,ret i j lt eq⟩
  · exact ⟨_,ret j i gt eq.symm⟩

lemma first {n : ℕ} (h : ∃ d, P n d) : P n (clock n) := by
  obtain ⟨d, hd, he, hu⟩ := h
  have hper : IsPeriodicPt T d (M n) := he
  exact ⟨hper.minimalPeriod_pos hd, iterate_minimalPeriod,
    fun i hi => hu i (lt_of_lt_of_le hi (hper.minimalPeriod_le hd))⟩

lemma retSmall (m d : ℕ) (hm : m < 3) : T^[d] m < 3 := by
  induction d with
  | zero => exact hm
  | succ d ih =>
    rw [iterate_succ_apply', T]
    split <;> omega

lemma cycle {n d : ℕ} (hp : P n d) : C n d ∈ I (n+1) ∧ M n ∈ C n d := by
  obtain ⟨hd,he,hu⟩ := hp
  have hm : M n ∈ C n d := mem_image.mpr ⟨0,mem_range.mpr hd,rfl⟩
  refine ⟨inv.mpr ⟨?_,?_⟩,hm⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have ilt := mem_range.mp hi
    have hlo : 3 ≤ T^[i] (M n) := by
      by_contra! hn
      have h := retSmall _ (d-i) hn
      rw [← iterate_add_apply, Nat.sub_add_cancel ilt.le, he] at h
      unfold M at h
      omega
    refine mem_Icc.mpr ⟨hlo, le_trans (hu i ilt) ?_⟩
    unfold M
    omega
  · symm
    apply eq_of_subset_of_card_le _ card_image_le
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have ilt := mem_range.mp hi
    cases i with
    | zero =>
      exact mem_image.mpr ⟨T^[d-1] (M n), mem_image.mpr ⟨d-1, mem_range.mpr (by omega), rfl⟩,
        by rw [← iterate_succ_apply' T, show (d-1).succ = d by omega, he]; rfl⟩
    | succ i =>
      exact mem_image.mpr ⟨T^[i] (M n), mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩,
        (iterate_succ_apply' _ _ _).symm⟩

lemma separate {n d : ℕ} {S : Finset ℕ} (hp : P n d) (hs : S ∈ I n) : Disjoint S (C n d) := by
  apply disjoint_left.mpr
  intro x hx hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  have h : T^[d-i] (T^[i] (M n)) ∈ S := (closed (inv.mp hs).2).iterate _ hx
  rw [← iterate_add_apply, Nat.sub_add_cancel (mem_range.mp hi).le, hp.2.1] at h
  exact absent hs h

lemma decomp {n d : ℕ} (hp : P n d) :
    I (n+1) = I n ∪ (I n).image (fun S => S ∪ C n d) := by
  obtain ⟨hc,hm⟩ := cycle hp
  obtain ⟨hcsub,hcim⟩ := inv.mp hc
  ext S
  rw [mem_union]
  constructor
  · intro h
    by_cases ho : M n ∈ S
    · right
      obtain ⟨hsub,he⟩ := inv.mp h
      have hcs : C n d ⊆ S := by
        intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact (closed he).iterate i ho
      have hin : Set.InjOn T (↑S : Set ℕ) := card_image_iff.mp (by rw [he])
      have hd : S \ C n d ∈ I (n+1) := by
        rw [inv,image_sdiff_of_injOn hin hcs,he,hcim]
        exact ⟨sdiff_subset.trans hsub,rfl⟩
      exact mem_image.mpr ⟨S \ C n d, old hd (notMem_sdiff_of_mem_right hm),
        sdiff_union_of_subset hcs⟩
    exact Or.inl (old h ho)
  · rintro (h|h)
    · exact older n h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    obtain ⟨has,hai⟩ := inv.mp (older n ha)
    rw [inv, image_union, hai, hcim]
    exact ⟨union_subset has hcsub,rfl⟩

lemma zStep {n d : ℕ} (hp : P n d) : Z (n+1) = Z n * (1 + w (C n d)) := by
  have hd : Disjoint (I n) ((I n).image (fun S => S ∪ C n d)) := by
    apply disjoint_left.mpr
    intro S hs hh
    obtain ⟨A,_,rfl⟩ := mem_image.mp hh
    exact absent hs (mem_union_right _ (cycle hp).2)
  have hin : Set.InjOn (fun S => S ∪ C n d) (↑(I n) : Set (Finset ℕ)) := by
    intro S hs U hu e
    have h1 := disjoint_left.mp (separate hp hs)
    have h2 := disjoint_left.mp (separate hp hu)
    ext x
    have eq : x ∈ S ∪ C n d ↔ x ∈ U ∪ C n d := by exact iff_of_eq (congrArg (fun A => x ∈ A) e)
    rw [mem_union, mem_union] at eq
    constructor
    · intro h
      exact (eq.mp (Or.inl h)).resolve_right (h1 h)
    · intro h
      exact (eq.mpr (Or.inl h)).resolve_right (h2 h)
  rw [Z, Z, decomp hp, sum_union hd, sum_image hin, mul_add, mul_one, sum_mul]
  congr 1
  exact sum_congr rfl fun S hs => prod_union (separate hp hs)

def G (n : ℕ) := (W (n+1):ℝ) / (1152 * (W n:ℝ)) - 1

lemma quotient (n : ℕ) (t : ℝ) (h : Z (n+1) = Z n * (1+t)) : G n = t := by
  have he : (W (n+1):ℝ) = 1152 * (W n:ℝ) * (1+t) := by
    rw [weight, weight, scale, h]
    ring
  have hn : (1152:ℝ) * (W n:ℝ) ≠ 0 := by have := Wpos n; positivity
  rw [G, he, mul_div_cancel_left₀ _ hn]
  ring

lemma noPeak {n : ℕ} (h : ¬ ∃ d, P n d) : G n = 0 := by
  have he : I (n+1) = I n := by
    refine Subset.antisymm ?_ (older n)
    intro S hs
    exact old hs fun hm => h (detects hs hm)
  apply quotient
  simp [Z, he]
lemma sameOdd {u v a b : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (he : 2 ^ a * u = 2 ^ b * v) : u = v := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using he
    | succ b => rw [pow_zero, one_mul, pow_succ', mul_assoc] at he; omega
  | succ a ih =>
    cases b with
    | zero => rw [pow_zero, one_mul, pow_succ', mul_assoc] at he; omega
    | succ b =>
      rw [pow_succ', pow_succ' 2 b, mul_assoc, mul_assoc 2 (2 ^ b)] at he
      exact ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he)


def code (d k : ℕ) := (-1:ℝ)^d / (2^(d-k) * 3^k)

lemma distinguish {d k e j : ℕ} (hk : k ≤ d) (hj : j ≤ e)
    (hc : code d k = code e j) : d = e ∧ k = j := by
  have hx := congrArg abs hc
  simp only [code, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by norm_num : (0:ℝ) < 3)] at hx
  have hr : (2:ℝ)^(d-k) * 3^k = 2^(e-j) * 3^j :=
    by simpa only [one_div, inv_inj] using hx
  have hn : (2:ℕ)^(d-k) * 3^k = 2^(e-j) * 3^j := by exact_mod_cast hr
  have ho (r : ℕ) : 3^r % 2 = 1 :=
    Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow)
  have he := sameOdd (ho k) (ho j) hn
  have hkj := (Nat.pow_right_inj (by decide : 1 < 3)).mp he
  rw [he] at hn
  have ht := (Nat.pow_right_inj (by decide : 1 < 2)).mp
    (Nat.eq_of_mul_eq_mul_right (show 0 < (3:ℕ)^j by positivity) hn)
  omega

lemma oddLe (n d : ℕ) : odds n d ≤ d :=
  (card_filter_le _ _).trans (card_range d).le

lemma nonzero (d k : ℕ) : code d k ≠ 0 := by
  unfold code
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

lemma value (n : ℕ) (h : ∃ d, P n d) :
    G n = code (clock n) (odds n (clock n)) := by
  have hp := first h
  have hin : Set.InjOn (fun i => T^[i] (M n)) (↑(range (clock n)) : Set ℕ) :=
    fun _ hi _ hj => iterate_injOn_Iio_minimalPeriod (mem_range.mp hi) (mem_range.mp hj)
  rw [quotient n _ (zStep hp), w, C, prod_image hin]
  unfold b code
  rw [prod_div_distrib, prod_const, card_range, prod_ite, prod_const, prod_const]
  have hcard := card_filter_add_card_filter_not (s := range (clock n))
    (fun i => T^[i] (M n) % 2 = 1)
  rw [card_range] at hcard
  unfold odds
  congr 1
  rw [mul_comm]
  congr 2
  omega

theorem result (n : ℕ) :
    (G n = 0 ↔ ¬ ∃ d, P n d) ∧ ∀ d k : ℕ, 0 < d → k ≤ d →
      (G n = code d k ↔ P n d ∧ (∀ j, 0 < j → j < d → T^[j] (M n) ≠ M n) ∧ odds n d = k) := by
  constructor
  · refine ⟨?_, noPeak⟩
    intro eq h
    exact nonzero _ _ ((value n h).symm.trans eq)
  intro d k hd hk
  constructor
  · intro e
    have h : ∃ r, P n r := by
      by_contra hn
      exact nonzero d k (e.symm.trans (noPeak hn))
    obtain ⟨ed,ek⟩ := distinguish (oddLe n (clock n)) hk ((value n h).symm.trans e)
    rw [← ed, ← ek]
    refine ⟨first h, ?_, rfl⟩
    intro j hj hj' he
    have hle : clock n ≤ j :=
      IsPeriodicPt.minimalPeriod_le hj (show IsPeriodicPt T j (M n) from he)
    omega
  · rintro ⟨hp, hmin, he⟩
    have h : ∃ r, P n r := ⟨d,hp⟩
    have hle : clock n ≤ d :=
      IsPeriodicPt.minimalPeriod_le hd (show IsPeriodicPt T d (M n) from hp.2.1)
    have hc : clock n = d := hle.eq_or_lt.resolve_right
      (fun ht => hmin _ (first h).1 ht (first h).2.1)
    rw [value n h, hc, he]

end
end PeakWeights

theorem Conjectures.Collatz.TracePeakClocks : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let W : ℕ → ℕ := fun n => ∑ s ∈ (V n).powerset, ∏ x ∈ E n, (if (x ∈ s ↔ T x ∈ s) then 1 else if x % 2 = 0 then 3 else 2); ∀ n : ℕ,
    let M := 6 * n + 8
    let P : ℕ → Prop := fun d => 0 < d ∧ T^[d] M = M ∧ ∀ i : ℕ, i < d → T^[i] M ≤ M
    let G : ℝ := (W (n+1) : ℝ) / (1152 * (W n : ℝ)) - 1
    (G = 0 ↔ ¬ ∃ d : ℕ, P d) ∧
    (∀ d k : ℕ, 0 < d → k ≤ d →
        (G = (-1 : ℝ)^d / (2^(d-k) * 3^k) ↔
         (P d ∧ (∀ j : ℕ, 0 < j → j < d → T^[j] M ≠ M) ∧
          ((Finset.range d).filter (fun i => T^[i] M % 2 = 1)).card = k))))) := by
  exact PeakWeights.result
