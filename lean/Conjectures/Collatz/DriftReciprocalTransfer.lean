import Conjectures.Collatz.ImageUniformCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

open Finset
noncomputable section
namespace DriftTransfer

def p := Real.log 2 / Real.log 3
def r := Real.binEntropy p / Real.log 2

lemma log2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma log3p : 0 < Real.log 3 := Real.log_pos (by norm_num)
lemma pp : 0 < p := div_pos log2p log3p
lemma p1 : p < 1 := (div_lt_one log3p).mpr (Real.log_lt_log (by norm_num) (by norm_num))

lemma p_lb : 429 < 680 * p := by
  have exactint : (3:ℕ)^429 < 2^680 := by decide +kernel
  have logs (a b : ℕ) (e : (3:ℕ)^a < 2^b) :
      a * Real.log 3 < b * Real.log 2 := by
    have cmp : (3:ℝ)^a < 2^b := by exact_mod_cast e
    have w := Real.log_lt_log (by positivity) cmp
    rwa [Real.log_pow,Real.log_pow] at w
  have z := logs 429 680 exactint
  push_cast at z
  rw [p,← mul_div_assoc,lt_div_iff₀ log3p]
  exact z

lemma entropy_upper {x y : ℝ} (h : 0 < x) (e : 0 < y) :
    x * Real.log x⁻¹ ≤ x * Real.log y⁻¹ + (y-x) := by
  have z := Real.log_le_sub_one_of_pos (div_pos e h)
  rw [Real.log_div e.ne' h.ne'] at z
  have u := mul_le_mul_of_nonneg_left z h.le
  rw [mul_sub x (y/x),mul_div_cancel₀ _ h.ne'] at u
  rw [Real.log_inv,Real.log_inv]
  linarith only [u]

lemma tangent : Real.binEntropy p ≤ Real.log 27 - Real.log 10 -
      p * (Real.log 17 - Real.log 10) := by
  have a := entropy_upper pp (by norm_num : (0:ℝ) < 17/27)
  have b := entropy_upper (sub_pos.mpr p1) (by norm_num : (0:ℝ) < 10/27)
  rw [Real.log_inv (17/27), Real.log_div (by norm_num) (by norm_num)] at a
  rw [Real.log_inv (10/27), Real.log_div (by norm_num) (by norm_num)] at b
  unfold Real.binEntropy
  linarith only [a,b]

lemma numeric :
    680 * Real.log 27 < 646 * Real.log 2 + 429 * Real.log 17 + 251 * Real.log 10 := by
  have u : (27:ℕ)^680 < 2^646 * 17^429 * 10^251 := by decide +kernel
  have logs (a b c d : ℕ) (e : (27:ℕ)^a < 2^b * 17^c * 10^d) :
      a * Real.log 27 < b * Real.log 2 + c * Real.log 17 + d * Real.log 10 := by
    have v : (27:ℝ)^a < 2^b * 17^c * 10^d := by exact_mod_cast e
    have z := Real.log_lt_log (by positivity) v
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at z
  have t := logs 680 646 429 251 u
  push_cast at t
  exact t

theorem strict : r < 19/20 := by
  have a : Real.log 10 < Real.log 17 := Real.log_lt_log (by norm_num) (by norm_num)
  have b := mul_lt_mul_of_pos_right p_lb (sub_pos.mpr a)
  rw [r,div_lt_iff₀ log2p]
  linarith only [tangent,numeric,b]

end DriftTransfer
end

open Finset
noncomputable section
namespace DriftTransfer

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def V (S : Finset ℕ) (f : ℕ → ℝ) := ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1
def D (S : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ y ∈ S, max (0:ℝ) (f y - ∑ x ∈ S.filter (fun x => T x = y), f x)
def M (S : Finset ℕ) (f : ℕ → ℝ) (h : ℕ) := ∑ x ∈ S.filter (fun x => x ≤ 2^h), f x

lemma nonneg (S : Finset ℕ) (f : ℕ → ℝ) : 0 ≤ D S f :=
  sum_nonneg fun _ _ => le_max_left _ _

lemma backward {S : Finset ℕ} {f : ℕ → ℝ} (hv : V S f)
    (A : ℕ → Prop) [DecidablePred A] :
    ∑ y ∈ S.filter A, f y ≤ (∑ x ∈ S.filter (fun x => A (T x)), f x) + D S f := by
  let b (y : ℕ) := ∑ x ∈ S.filter (fun x => T x = y), f x
  have inner : ∑ y ∈ S.filter A, b y ≤ ∑ x ∈ S.filter (fun x => A (T x)), f x := by
    have beq (y : ℕ) : b y = ∑ x ∈ S, if T x = y then f x else 0 := sum_filter _ _
    simp only [beq]
    rw [sum_comm,sum_filter (fun x => A (T x)) f]
    refine sum_le_sum fun x hx => ?_
    by_cases h : T x ∈ S.filter A
    · rw [sum_eq_single_of_mem (T x) h]
      · simp [(mem_filter.mp h).2]
      · intro y _ hy
        simp [Ne.symm hy]
    · rw [sum_eq_zero]
      · split
        · exact (hv x hx).2.1
        · exact le_rfl
      · intro y hy
        have ne : T x ≠ y := fun e => h (e.symm ▸ hy)
        simp [ne]
  calc
    _ ≤ ∑ y ∈ S.filter A, (b y + max 0 (f y - b y)) := by
      exact sum_le_sum fun y _ => by linarith only [le_max_right (0:ℝ) (f y - b y)]
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add inner (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        le_max_left _ _)

def step (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
lemma step_shift (k x : ℕ) : step k (T x) = step (k+1) x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg T ih

lemma transport {S : Finset ℕ} {f : ℕ → ℝ} (hv : V S f) (A : ℕ → Prop) [DecidablePred A] (k : ℕ) :
    (∑ x ∈ S.filter A, f x) ≤
    (∑ x ∈ S.filter (fun x => A (step k x)), f x) + k * D S f := by
  induction k with
  | zero => rw [Nat.cast_zero,zero_mul,add_zero]; exact le_rfl
  | succ k ih =>
    have b := backward hv (fun x => A (step k x))
    simp only [step_shift] at b
    push_cast
    linarith only [ih,b]

lemma flow {S : Finset ℕ} {f : ℕ → ℝ} (hv : V S f) (h k : ℕ) :
    M S f h ≤ (((Ico 1 (1+2^h)).image (step k)).card : ℝ) + k * D S f := by
  let A := (Ico 1 (1+2^h)).image (step k)
  have left : M S f h ≤ ∑ x ∈ S.filter (fun x => step k x ∈ A), f x := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun x hx _ => (hv x (mem_filter.mp hx).1).2.1
    intro x hx
    obtain ⟨hx,ux⟩ := mem_filter.mp hx
    have xp := (hv x hx).1
    exact mem_filter.mpr ⟨hx,mem_image_of_mem _ (mem_Ico.mpr (by omega))⟩
  have right : (∑ x ∈ S.filter (fun x => x ∈ A), f x) ≤ (A.card : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ S.filter (fun x => x ∈ A), (1:ℝ) :=
        sum_le_sum fun x hx => (hv x (mem_filter.mp hx).1).2.2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast card_le_card (show S.filter (fun x => x ∈ A) ⊆ A from
          fun _ hx => (mem_filter.mp hx).2)
  have out := transport hv (fun x => x ∉ A) k
  change M S f h ≤ A.card + (k:ℝ) * D S f
  have c0 := sum_filter_add_sum_filter_not S (fun x => x ∈ A) f
  have ck := sum_filter_add_sum_filter_not S (fun x => step k x ∈ A) f
  linarith only [left,right,out,c0,ck]

end DriftTransfer
end

open Finset
noncomputable section
namespace DriftTransfer

def a := Real.log (p / (1-p)) / Real.log 3
def Q (k : ℕ) : ℝ := Nat.rec (motive := fun _ => ℝ) 1 (fun _ q => q * (r+a) / (q+a)) k
lemma ap : 0 < a := by
  refine div_pos (Real.log_pos ((lt_div_iff₀ (sub_pos.mpr p1)).mpr ?_)) log3p
  linarith only [p_lb]

lemma cross : ∃ k : ℕ, Q k < 19/20 := by
  by_contra! bad
  let g : ℝ := (19/20) * (19/20-r) / (1+a)
  have gp : 0 < g := div_pos (mul_pos (by norm_num) (sub_pos.mpr strict)) (by have := ap; positivity)
  have dec (k : ℕ) : Q k ≤ 1 - k * g := by
    induction k with
    | zero => simp [Q]
    | succ k ih =>
      have lo := bad k
      have hi : Q k ≤ 1 := ih.trans (sub_le_self _ (by positivity))
      have dp : 0 < Q k + a := by linarith only [lo,ap]
      have id : Q k - Q (k+1) = Q k * (Q k-r) / (Q k+a) := by
        change Q k - Q k * (r+a) / (Q k+a) = _
        field_simp
        ring
      have cost : g ≤ Q k - Q (k+1) := by
        rw [id]
        apply (le_div_iff₀ dp).mpr
        have ha : 0 < 1 + a := by linarith only [ap]
        calc
          g * (Q k + a) ≤ g * (1 + a) :=
            mul_le_mul_of_nonneg_left (by linarith only [hi]) gp.le
          _ = 19/20 * (19/20 - r) := div_mul_cancel₀ _ ha.ne'
          _ ≤ _ := mul_le_mul lo (sub_le_sub_right lo r) (sub_pos.mpr strict).le
            (by linarith only [lo])
      push_cast
      linarith only [cost,ih]
  obtain ⟨n,hn⟩ := exists_nat_gt (1/g)
  exact (not_lt_of_ge (bad n)) (by linarith only [dec n,(div_lt_iff₀ gp).mp hn])

def J (t x : ℕ) := ((range t).filter (fun i => step i x % 2 = 1)).card
def P (t x : ℕ) := (step t x,J t x)

lemma upper : ∃ R C B : ℝ, 1 < R ∧ R ^ 20 < 2 ^ 19 ∧ 0 < C ∧ 0 < B ∧
    ∀ (S : Finset ℕ) (f : ℕ → ℝ) (h : ℕ), V S f → M S f h ≤ C * R ^ h + B * h * D S f := by
  obtain ⟨k,hk⟩ := cross
  have kp : 0 < k := by
    by_contra! e
    have : k = 0 := by omega
    rw [this] at hk
    change (1:ℝ) < 19/20 at hk
    norm_num at hk
  let q := max (1/2 : ℝ) (Q k)
  have qp : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have qs : q < 19/20 := max_lt (by norm_num) hk
  obtain ⟨C,hC,H⟩ := Conjectures.Collatz.ImageUniformCurve
  refine ⟨(2:ℝ)^q,C,k,Real.one_lt_rpow (by norm_num) qp,?_,hC,by positivity,?_⟩
  · rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast (2:ℝ) 19]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith only [qs])
  intro S f h hv
  have proj : ((Ico 1 (1+2^h)).image (step (k*h))).card ≤
      ((Ico 1 (1+2^h)).image (P (k*h))).card := by
    have pr := card_image_le (s := ((Ico 1 (1+2^h)).image (P (k*h)))) (f := Prod.fst)
    rw [image_image] at pr
    exact pr
  have im := H h k (k*h) 1 le_rfl
  change (((Ico 1 (1+2^h)).image (P (k*h))).card : ℝ) ≤
    C * ((2:ℝ)^(Q k * (h:ℝ)) / ((h:ℝ)+1)^((1-Q k)/(2*(1-r)))) at im
  have d : 1 ≤ ((h:ℝ)+1)^((1-Q k)/(2*(1-r))) :=
    Real.one_le_rpow (by simp) (div_nonneg (by linarith only [hk]) (by linarith only [strict]))
  have z : (2:ℝ)^(Q k * (h:ℝ)) / ((h:ℝ)+1)^((1-Q k)/(2*(1-r))) ≤ ((2:ℝ)^q)^h := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact (div_le_self (by positivity) d).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have fl := flow hv h (k*h)
  rw [Nat.cast_mul] at fl
  exact fl.trans (add_le_add_left ((Nat.cast_le.mpr proj).trans
    (im.trans <| mul_le_mul_of_nonneg_left z hC.le)) _)

end DriftTransfer
end

open Finset
noncomputable section
namespace DriftTransfer

abbrev Index := ℕ × ℕ
def Cy (z : Index) :=
  (0 < z.1 ∧ 0 < z.2 ∧ step z.2 z.1 = z.1 ∧
    ∀ j, 0 < j → j < z.2 → step j z.1 ≠ z.1) ∧
    ∀ i < z.2, z.1 ≤ step i z.1

def orb (z : Index) := (range z.2).image (fun i => step i z.1)
def allPts (S : Finset Index) := S.biUnion orb

lemma after (i j x : ℕ) : step (i+j) x = step j (step i x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc]
    exact congrArg T ih

lemma Cy.returns {z : Index} (u : Cy z) (i : ℕ) (hi : i ≤ z.2) :
    step (z.2-i) (step i z.1) = z.1 := by
  rw [← after,Nat.add_sub_of_le hi,u.1.2.2.1]

lemma Cy.low {z : Index} (u : Cy z) (i : ℕ) : z.1 ≤ step i z.1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_or_ge i z.2 with a|a
    · exact u.2 i a
    have e : step i z.1 = step (i-z.2) z.1 := by
      calc
        _ = step (z.2+(i-z.2)) z.1 := by rw [Nat.add_sub_of_le a]
        _ = _ := by rw [after,u.1.2.2.1]
    rw [e]
    exact ih _ (by have := u.1.2.1;omega)

lemma Cy.before {z : Index} (u : Cy z) {i j : ℕ} (lt : i < j) (hj : j < z.2) :
    step i z.1 ≠ step j z.1 := by
  intro e
  apply u.1.2.2.2 (i+(z.2-j)) (by omega) (by omega)
  rw [after,e,u.returns j hj.le]

lemma Cy.inject {z : Index} (u : Cy z) :
    Set.InjOn (fun i => step i z.1) (↑(range z.2) : Set ℕ) := by
  intro i hi j hj eq
  rcases lt_trichotomy i j with l|l|l
  · exact (u.before l (mem_range.mp hj) eq).elim
  · exact l
  · exact (u.before l (mem_range.mp hi) eq.symm).elim

lemma Cy.min_le {z w : Index} (u : Cy z) (v : Cy w) {x : ℕ} (a : x ∈ orb z) (b : x ∈ orb w) :
    z.1 ≤ w.1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  obtain ⟨j,hj,eq⟩ := mem_image.mp b
  have t := u.low (i+(w.2-j))
  rw [after,←eq,v.returns j (mem_range.mp hj).le] at t
  exact t

lemma Cy.sep {z w : Index} (u : Cy z) (v : Cy w) (ne : z ≠ w) : Disjoint (orb z) (orb w) := by
  refine disjoint_left.mpr fun x a b => ne ?_
  have e := le_antisymm (u.min_le v a b) (v.min_le u b a)
  apply Prod.ext e
  rcases lt_trichotomy z.2 w.2 with h|h|h
  · exact (v.1.2.2.2 z.2 u.1.2.1 h (by rw [← e,u.1.2.2.1])).elim
  · exact h
  · exact (u.1.2.2.2 w.2 v.1.2.1 h (by rw [e,v.1.2.2.1])).elim

lemma Cy.pred {z : Index} (u : Cy z) (y : ℕ) (hy : y ∈ orb z) :
    ∃ x ∈ orb z, T x = y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have l := mem_range.mp hi
  cases i with
  | zero =>
    refine ⟨step (z.2-1) z.1,mem_image_of_mem _ (mem_range.mpr (by omega)),?_⟩
    change step (z.2-1+1) z.1 = z.1
    rw [show z.2-1+1 = z.2 by omega,u.1.2.2.1]
  | succ i => exact ⟨step i z.1,mem_image_of_mem _ (mem_range.mpr (by omega)),rfl⟩

lemma collect {S : Finset Index} (hs : ∀ z ∈ S, Cy z) (f : ℕ → ℝ) :
    ∑ z ∈ S, ∑ i ∈ range z.2, f (step i z.1) = ∑ y ∈ allPts S, f y := by
  rw [allPts,sum_biUnion]
  · exact sum_congr rfl fun z hz => (sum_image (hs z hz).inject).symm
  · exact fun z hz w hw ne => (hs z hz).sep (hs w hw) ne

lemma closed {S : Finset Index} (hs : ∀ z ∈ S, Cy z) :
    D (allPts S) (fun _ => 1) = 0 := by
  refine sum_eq_zero fun y hy => ?_
  obtain ⟨z,hz,hy⟩ := mem_biUnion.mp hy
  obtain ⟨x,hx,e⟩ := (hs z hz).pred y hy
  have p : ((allPts S).filter (fun x => T x = y)).Nonempty :=
    ⟨x,mem_filter.mpr ⟨mem_biUnion.mpr ⟨z,hz,hx⟩,e⟩⟩
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact max_eq_left <| sub_nonpos.mpr (by exact_mod_cast card_pos.mpr p)

lemma all_low {S : Finset Index} {Y : ℕ} (hs : ∀ z ∈ S, Cy z ∧ Y ≤ z.1)
    (x : ℕ) (hx : x ∈ allPts S) : Y ≤ x := by
  obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact (hs z hz).2.trans ((hs z hz).1.low i)

lemma sum_period {z : Index} (u : Cy z) (f : ℕ → ℂ) :
    (∑ i ∈ range z.2, (f (T (step i z.1)) - f (step i z.1))) = 0 := by
  have h := sum_range_sub (fun i => f (step i z.1)) z.2
  rw [u.1.2.2.1,show step 0 z.1 = z.1 from rfl,sub_self] at h
  exact h

end DriftTransfer
end

open Finset
noncomputable section
namespace DriftTransfer

def sums (S : Finset ℕ) := ∑ x ∈ S, 1/(x:ℝ)

lemma tail_bound {R C : ℝ} (hR : 1 < R) (hr : R < 2) (hc : 0 < C) (N k : ℕ)
    (S : Finset ℕ) (lo : ∀ x ∈ S, 2^k ≤ x) (hi : ∀ x ∈ S, x < 2^(k+N))
    (size : ∀ h : ℕ, ((S.filter (fun x => x ≤ 2^h)).card : ℝ) ≤ C*R^h) :
    sums S ≤ C*R/(1-R/2) * (R/2)^k := by
  have rp : 0 < R := by linarith
  have den : 0 < 1-R/2 := by linarith
  induction N generalizing S k with
  | zero =>
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => not_lt_of_ge (lo x hx) (hi x hx)
    rw [sums,e,sum_empty]
    positivity
  | succ N ih =>
    let p (x : ℕ) := 2^(k+1) ≤ x
    have big := ih (k+1) (S.filter p) (fun x hx => (mem_filter.mp hx).2)
      (fun x hx => by rw [show k+1+N = k+(N+1) by omega];exact hi x (mem_filter.mp hx).1)
      (fun h => le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset p S)))) (size h))
    let L := S.filter (fun x => ¬p x)
    have c : (L.card:ℝ) ≤ C*R^(k+1) := by
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (size (k+1))
      intro x hx
      obtain ⟨u,v⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨u,le_of_not_ge v⟩
    have small : sums L ≤ C*R*(R/2)^k := by
      calc
        _ ≤ ∑ _x ∈ L, 1/(2:ℝ)^k := by
          refine sum_le_sum fun x hx => ?_
          have e : (2:ℝ)^k ≤ x := by exact_mod_cast lo x (mem_filter.mp hx).1
          exact one_div_le_one_div_of_le (by positivity) e
        _ = L.card / (2:ℝ)^k := by rw [sum_const,nsmul_eq_mul];ring
        _ ≤ C*R^(k+1) / 2^k := by gcongr
        _ = _ := by rw [div_pow,pow_succ];ring
    have eq : sums S = sums (S.filter p) + sums L :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    rw [eq]
    apply (add_le_add big small).trans_eq
    rw [pow_succ]
    field_simp
    ring

lemma factor {R : ℝ} (hR : 1 < R) (hr : R^20 < 2^19) {Y : ℕ} (hy : 0 < Y) :
    (R/2)^(Nat.log 2 Y) ≤ 2*(Y:ℝ)^(-(1/20:ℝ)) := by
  have rp : 0 < R := by linarith
  let k := Nat.log 2 Y
  have e : (Y:ℝ) ≤ 2 * (2:ℝ)^k := by
    have g := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y
    rw [pow_succ'] at g
    exact_mod_cast g.le
  have u : (R/2)^20 ≤ (1:ℝ)/2 := by
    rw [div_pow]
    linarith only [hr]
  have a : ((R/2)^k)^20 ≤ 2/(Y:ℝ) := by
    rw [← pow_mul,mul_comm k,pow_mul]
    apply (pow_le_pow_left₀ (by positivity) u k).trans
    rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    simpa using e
  have b : (2*(Y:ℝ)^(-(1/20:ℝ)))^20 = 2^20 / (Y:ℝ) := by
    rw [mul_pow,← Real.rpow_natCast ((Y:ℝ)^(-(1/20:ℝ))) 20,
      ← Real.rpow_mul (by positivity)]
    rw [show -(1/20:ℝ)*((20:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one]
    ring
  by_contra! no
  have d := pow_lt_pow_left₀ no (by positivity) (by decide : 20 ≠ 0)
  rw [b] at d
  exact d.not_ge (a.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

lemma harmonic : ∃ L : ℝ, 0 < L ∧ ∀ (S : Finset Index) (Y : ℕ), 0 < Y →
    (∀ z ∈ S, Cy z ∧ Y ≤ z.1) →
    (∑ z ∈ S, ∑ i ∈ range z.2, 1/(step i z.1:ℝ)) ≤ L * (Y:ℝ)^(-(1/20:ℝ)) := by
  obtain ⟨R,C,B,hR,hp,hC,_,cap⟩ := upper
  have rp : 0 < R := by linarith
  have hr : R < 2 := by
    by_contra! e
    have p : (2:ℝ)^20 ≤ R^20 := by gcongr
    linarith
  have d : 0 < 1-R/2 := by linarith
  refine ⟨C*R/(1-R/2)*2,by positivity,fun S Y hy h => ?_⟩
  have cy := fun z hz => (h z hz).1
  rw [collect cy (fun x => 1/(x:ℝ))]
  let U := allPts S
  have hi : ∀ x ∈ U, x < 2^(Nat.log 2 Y + U.sup id) := by
    intro x hx
    have e : x ≤ U.sup id := le_sup (f:=id) hx
    exact (e.trans (Nat.le_add_left _ _)).trans_lt (Nat.lt_two_pow_self)
  have lo := fun x hx => (Nat.pow_log_le_self 2 hy.ne').trans (all_low h x hx)
  have bd (j : ℕ) : ((U.filter (fun x => x ≤ 2^j)).card:ℝ) ≤ C*R^j := by
    have b := cap U (fun _ => 1) j (fun x hx => ⟨hy.trans_le (all_low h x hx), zero_le_one,le_rfl⟩)
    rw [show D U (fun _ => 1) = 0 from closed cy,mul_zero,add_zero,M,sum_const,nsmul_eq_mul,mul_one] at b
    exact b
  apply (tail_bound hR hr hC (U.sup id) (Nat.log 2 Y) U lo hi bd).trans
  rw [mul_assoc (C*R/(1-R/2))]
  exact mul_le_mul_of_nonneg_left (factor hR hp hy) (by positivity)

end DriftTransfer
end

open Finset
noncomputable section
namespace DriftTransfer

def U (x : ℕ) := Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ((Real.log (x:ℝ) / Real.log 2:ℝ):ℂ))
def Z (H x : ℕ) := U x ^ H
def tau (H : ℕ) := 2 * (Real.pi:ℂ) * Complex.I * (H:ℂ) / (Real.log 2:ℂ)
def L := 2 * Real.pi / Real.log 2
def w (H : ℕ) := Z H 3

lemma L_pos : 0 < L := div_pos (by positivity) log2p

lemma norm_tau (H : ℕ) : ‖tau H‖ = L*H := by
  rw [tau,L,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_natCast,Complex.norm_of_nonneg Real.pi_pos.le,Complex.norm_of_nonneg log2p.le]
  norm_num
  ring

lemma circle (H : ℕ) (u : ℝ) : ‖Complex.exp (tau H * u)‖ = 1 := by
  have a : tau H * u = ((L*H*u:ℝ):ℂ) * Complex.I := by
    unfold tau L
    push_cast
    ring
  rw [a,Complex.norm_exp_ofReal_mul_I]

lemma express (H x : ℕ) : Z H x = Complex.exp (tau H * (Real.log x:ℂ)) := by
  rw [Z,U,← Complex.exp_nat_mul]
  unfold tau
  push_cast
  congr 1
  ring
lemma Z_norm (H x : ℕ) : ‖Z H x‖ = 1 := by rw [express,circle]
lemma w_norm (H : ℕ) : ‖w H‖ = 1 := Z_norm H 3
lemma doubling (H y : ℕ) (hy : 0 < y) : Z H (2*y) = Z H y := by
  rw [express,express,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),
    Complex.ofReal_add,mul_add,Complex.exp_add]
  have t : tau H * (Real.log 2:ℂ) = (H:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    have nz : (Real.log 2:ℂ) ≠ 0 := by exact_mod_cast log2p.ne'
    rw [tau,div_mul_cancel₀ _ nz];ring
  rw [t,Complex.exp_nat_mul_two_pi_mul_I,one_mul]

def inc (x : ℕ) : ℝ := 1 / (3 * (x:ℝ))

lemma inc_le {x : ℕ} (hx : 0 < x) : 0 ≤ inc x ∧ inc x ≤ 1/(x:ℝ) :=
  ⟨by unfold inc;positivity,one_div_le_one_div_of_le (by positivity) (by linarith)⟩

lemma odd_phase (H x : ℕ) (hx : 0 < x) (o : x % 2=1) :
    Z H (T x) = w H * Z H x * Complex.exp (tau H * (Real.log (1+inc x):ℂ)) := by
  have p : 2*T x = 3*x+1 := by unfold T;split <;> omega
  have e : (3:ℝ)*x+1 = (3*x)*(1+inc x) := by
    rw [inc,mul_add,mul_one,mul_one_div_cancel (by positivity)]
  have d := (inc_le hx).1
  have f : 0 < T x := by omega
  rw [← doubling H (T x) f,p,w,express,express,express]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,e,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Complex.ofReal_add,Complex.ofReal_add,mul_add,mul_add,Complex.exp_add,Complex.exp_add]

lemma exp_first (u : ℂ) (h : ‖Complex.exp u‖ = 1) :
    ‖Complex.exp u - 1‖ ≤ 2*‖u‖ := by
  rcases le_or_gt ‖u‖ 1 with l|l
  · exact Complex.norm_exp_sub_one_le l
  · apply (norm_sub_le _ _).trans
    rw [h,norm_one]
    linarith

lemma exp_second (u : ℂ) (h : ‖Complex.exp u‖ = 1) :
    ‖Complex.exp u - 1 - u‖ ≤ 3 * ‖u‖^2 := by
  rcases le_or_gt ‖u‖ 1 with l|l
  · exact (Complex.norm_exp_sub_one_sub_id_le l).trans (by nlinarith)
  · apply (norm_sub_le _ _).trans
    nlinarith only [exp_first u h,l]

lemma log_error {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Real.log (1+y) ∧ Real.log (1+y) ≤ y ∧ |Real.log (1+y)-y| ≤ y^2 := by
  have p : 0 < 1+y := by linarith
  have s : Real.log (1+y) ≤ y := by linarith only [Real.log_le_sub_one_of_pos p]
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at a
  have b := mul_le_mul_of_nonneg_right a p.le
  rw [sub_mul,inv_mul_cancel₀ p.ne'] at b
  have lo : 0 ≤ Real.log (1+y) := Real.log_nonneg (by linarith)
  refine ⟨lo,s,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr s)]
  linarith only [b,mul_le_mul_of_nonneg_right s hy]

end DriftTransfer
end

open Finset
noncomputable section
namespace DriftTransfer

def rem (H x : ℕ) := Z H (T x) - w H * Z H x

lemma phase_errors (H x : ℕ) (hx : 0 < x) (o : x % 2=1) :
    ‖rem H x‖ ≤ 2 * ‖tau H‖ * (1/(x:ℝ)) ∧
    ‖rem H x - tau H * w H * Z H x * (inc x:ℂ)‖ ≤
      (3 * ‖tau H‖ ^ 2 + ‖tau H‖) * (1/(x:ℝ))^2 := by
  let v := Real.log (1 + inc x)
  let a := tau H * (v:ℂ)
  obtain ⟨i,b⟩ := inc_le hx
  obtain ⟨p,l,r⟩ := log_error i
  have q : ‖a‖ ≤ ‖tau H‖ * (1/(x:ℝ)) := by
    rw [show a = tau H * (v:ℂ) from rfl,norm_mul,Complex.norm_of_nonneg p]
    exact mul_le_mul_of_nonneg_left (l.trans b) (norm_nonneg _)
  have first : rem H x = w H * Z H x * (Complex.exp a-1) := by
    rw [rem,odd_phase H x hx o,mul_sub,mul_one]
  have w1 : ‖w H * Z H x‖ = 1 := by rw [norm_mul,w_norm,Z_norm,one_mul]
  have na : ‖Complex.exp a‖ = 1 := circle H v
  constructor
  · rw [first,norm_mul,w1,one_mul,mul_assoc]
    exact (exp_first a na).trans (by gcongr)
  · have eq : rem H x - tau H * w H * Z H x * (inc x:ℂ) =
        w H * Z H x * ((Complex.exp a - 1 - a) + tau H * ((v-inc x:ℝ):ℂ)) := by
      rw [first,Complex.ofReal_sub]
      unfold a
      ring
    rw [eq,norm_mul,w1,one_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have l2 : |v - inc x| ≤ (1/(x:ℝ))^2 :=
      r.trans (pow_le_pow_left₀ i b _)
    apply (add_le_add (exp_second a na) (mul_le_mul_of_nonneg_left l2 (norm_nonneg _))).trans
    calc
      _ ≤ 3 * (‖tau H‖ * (1/(x:ℝ)))^2 + ‖tau H‖ * (1/(x:ℝ))^2 := by gcongr
      _ = _ := by ring

def weighted (H x : ℕ) := Z H x / (x:ℂ)
def slope (H x : ℕ) := if x % 2 = 1 then (1-w H) * Z H x else 0
def correction (H x : ℕ) := if x % 2 = 0 then weighted H x else 0
def errorA (H x : ℕ) := slope H x + (Z H (T x) - Z H x)
def errorB (H x : ℕ) :=
  (3-2*w H)*errorA H x + tau H*w H*(weighted H (T x) - weighted H x - correction H x)

lemma even_zero (H x : ℕ) (hx : 0 < x) (e : x % 2=0) : errorA H x = 0 ∧ errorB H x = 0 := by
  have d : 2*T x = x := by rw [T,ite_eq_left e];omega
  have t : 0 < T x := by omega
  have eq : Z H x = Z H (T x) := (congrArg (Z H) d).symm.trans (doubling H (T x) t)
  have p : errorA H x = 0 := by
    rw [errorA,slope,ite_eq_right (by omega),eq,sub_self,add_zero]
  have v : weighted H (T x) = 2 * weighted H x := by
    calc
      _ = 2 * weighted H (2*T x) := by
        rw [weighted,weighted,doubling _ _ t,Nat.cast_mul,Nat.cast_ofNat]
        ring
      _ = _ := by rw [d]
  refine ⟨p,?_⟩
  rw [errorB,p,correction,ite_eq_left e,v]
  ring

lemma odd_A (H x : ℕ) (o : x % 2=1) : errorA H x = rem H x := by
  rw [errorA,slope,ite_eq_left o,rem]
  ring

lemma odd_B (H x : ℕ) (hx : 0 < x) (o : x % 2=1) :
    errorB H x = (3-2*w H) * (rem H x - tau H * w H * Z H x * (inc x:ℂ)) +
      tau H * w H * (2/(3*(x:ℂ)+1)) * (rem H x - w H * Z H x * (inc x:ℂ)) := by
  have nx : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have nt : 3*(x:ℂ)+1 ≠ 0 := by exact_mod_cast (show 3*x+1 ≠ 0 by omega)
  have p : 2*T x = 3*x+1 := by unfold T;split <;> omega
  have t : (T x:ℂ) = (3*(x:ℂ)+1)/2 := by
    apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
    rw [mul_comm]
    exact_mod_cast p
  rw [errorB,odd_A H x o,correction,ite_eq_right (by omega),weighted,weighted,t,inc,rem]
  push_cast
  field_simp
  ring

end DriftTransfer
end

open Finset
noncomputable section
namespace DriftTransfer

lemma coeff (H : ℕ) : ‖3 - 2*w H‖ ≤ 5 := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul,w_norm]
  norm_num

lemma factor_norm (x : ℕ) (hx : 0 < x) : ‖2/(3*(x:ℂ)+1)‖ ≤ 2*(1/(x:ℝ)) := by
  have e : 3*(x:ℂ)+1 = (((3*x+1:ℕ):ℝ):ℂ) := by push_cast; rfl
  rw [e, norm_div,Complex.norm_of_nonneg (by positivity)]
  norm_num
  rw [div_eq_mul_inv]
  have t : (x:ℝ) ≤ 3*x+1 := by linarith
  gcongr

lemma raw_B (H x : ℕ) (hx : 0 < x) (o : x % 2=1) : ‖errorB H x‖ ≤
    (19 * ‖tau H‖^2 + 7 * ‖tau H‖) * (1/(x:ℝ))^2 := by
  obtain ⟨p,q⟩ := phase_errors H x hx o
  have inner : ‖rem H x - w H * Z H x * (inc x:ℂ)‖ ≤ (2*‖tau H‖+1) * (1/(x:ℝ)) := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,w_norm,Z_norm,Complex.norm_of_nonneg (inc_le hx).1]
    linarith only [p,(inc_le hx).2]
  rw [odd_B H x hx o]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul (tau H * w H * _),norm_mul (tau H * w H),norm_mul (tau H),
    w_norm,mul_one]
  calc
    _ ≤ 5 * ((3*‖tau H‖^2+‖tau H‖)*(1/(x:ℝ))^2) +
        ‖tau H‖ * (2*(1/(x:ℝ))) * ((2*‖tau H‖+1)*(1/(x:ℝ))) := by
      have c := coeff H
      have f := factor_norm x hx
      gcongr
    _ = _ := by ring

def rate := 19*L^2 + 9*L
lemma rate_pos : 0 < rate := by have := L_pos;unfold rate;positivity

lemma prices (H Y x : ℕ) (hH : 0 < H) (hY : 0 < Y) (y : Y ≤ x) :
    ‖errorA H x‖ ≤ rate * H * (1/(x:ℝ)) ∧
    ‖errorB H x‖ ≤ rate * (H:ℝ)^2 / Y * (1/(x:ℝ)) := by
  have p := rate_pos
  have q := L_pos
  have hx := hY.trans_le y
  by_cases e : x % 2=0
  · obtain ⟨a,b⟩ := even_zero H x hx e
    rw [a,b,norm_zero]
    constructor <;> positivity
  have o : x % 2=1 := by omega
  constructor
  · rw [odd_A H x o]
    apply (phase_errors H x hx o).1.trans
    rw [norm_tau,← mul_assoc]
    have s : 2*L ≤ rate := by unfold rate;nlinarith
    gcongr
  · apply (raw_B H x hx o).trans
    rw [norm_tau]
    have hv : (H:ℝ) ≤ (H:ℝ)^2 :=
      le_self_pow₀ (by exact_mod_cast hH) (by decide)
    have hv' := mul_le_mul_of_nonneg_left hv q.le
    have v : 19*(L*H)^2+7*(L*H) ≤ rate * (H:ℝ)^2 := by
      unfold rate
      linarith only [hv', show 0 ≤ L*(H:ℝ)^2 by positivity]
    have s : 1/(x:ℝ) ≤ 1/(Y:ℝ) := by gcongr
    calc
      _ ≤ rate * (H:ℝ)^2 * (1/(x:ℝ))^2 := by gcongr
      _ = rate * (H:ℝ)^2 * (1/(x:ℝ)) * (1/(x:ℝ)) := by ring
      _ ≤ rate * (H:ℝ)^2 * (1/(Y:ℝ)) * (1/(x:ℝ)) := by gcongr
      _ = _ := by ring

end DriftTransfer
end

open Finset
noncomputable section
namespace DriftTransfer

def signal (z : Index) (H : ℕ) :=
  ∑ i ∈ (range z.2).filter (fun i => step i z.1 % 2 = 1), Z H (step i z.1)
def R (z : Index) (H : ℕ) :=
  ∑ i ∈ (range z.2).filter (fun i => step i z.1 % 2 = 0), weighted H (step i z.1)

lemma lap {z : Index} (u : Cy z) (H : ℕ) :
    (∑ i ∈ range z.2, errorA H (step i z.1)) = (1-w H) * signal z H ∧
    (∑ i ∈ range z.2, errorB H (step i z.1)) =
      (3-2*w H)*(1-w H)*signal z H - tau H*w H*R z H := by
  have a : (∑ i ∈ range z.2, errorA H (step i z.1)) = (1-w H) * signal z H := by
    unfold errorA
    rw [sum_add_distrib,sum_period u (Z H),add_zero,signal,mul_sum,sum_filter]
    rfl
  refine ⟨a,?_⟩
  have c : (∑ i ∈ range z.2, correction H (step i z.1)) = R z H := by rw [R,sum_filter];rfl
  unfold errorB
  rw [sum_add_distrib,← mul_sum,a,← mul_sum,sum_sub_distrib,sum_period u (weighted H),c]
  ring

lemma sum_bound (S : Finset Index) (U : Index → ℂ) (e : ℕ → ℂ) (B : ℝ)
    (h : ∀ z ∈ S, (∑ i ∈ range z.2, e (step i z.1)) = U z)
    (p : ∀ z ∈ S, ∀ i ∈ range z.2, ‖e (step i z.1)‖ ≤ B * (1/(step i z.1 : ℝ))) :
    ∑ z ∈ S, ‖U z‖ ≤ B * ∑ z ∈ S, ∑ i ∈ range z.2, 1/(step i z.1:ℝ) := by
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [←h z hz,mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum (p z hz))

theorem result : ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℕ, 0 < H → 0 < Y →
    ∀ S : Finset Index, (∀ z ∈ S, Cy z ∧ Y ≤ z.1) →
    (∑ z ∈ S, ‖(1-w H)*signal z H‖) ≤ C * H * (Y:ℝ)^(-(1/20:ℝ)) ∧
    (∑ z ∈ S, ‖(3-2*w H)*(1-w H)*signal z H - tau H*w H*R z H‖) ≤
      C * (H:ℝ)^2 * (Y:ℝ)^(-(21/20:ℝ)) := by
  obtain ⟨K,hK,hs⟩ := harmonic
  have rp := rate_pos
  refine ⟨rate*K,by positivity,fun H Y hH hY S u => ?_⟩
  have price := fun z hz i => prices H Y (step i z.1) hH hY
    ((u z hz).2.trans ((u z hz).1.low i))
  constructor
  · apply le_trans (sum_bound S _ (errorA H) (rate*H) (fun z hz => (lap (u z hz).1 H).1)
      (fun z hz i _ => (price z hz i).1))
    apply (mul_le_mul_of_nonneg_left (hs S Y hY u) (by positivity : 0 ≤ rate*H)).trans_eq
    ring
  · apply le_trans (sum_bound S _ (errorB H) (rate*(H:ℝ)^2/Y)
      (fun z hz => (lap (u z hz).1 H).2) (fun z hz i _ => (price z hz i).2))
    apply (mul_le_mul_of_nonneg_left (hs S Y hY u) (by positivity : 0 ≤ rate*(H:ℝ)^2/Y)).trans_eq
    rw [show -(21/20:ℝ) = -(1/20:ℝ) + -1 by norm_num,Real.rpow_add (by positivity),Real.rpow_neg_one]
    ring

end DriftTransfer
end

theorem Conjectures.Collatz.DriftReciprocalTransfer : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x; let Cy : ℕ × ℕ → Prop := fun z => Btm z.1 z.2; let K : ℕ × ℕ → ℕ := fun z => W z.2 z.1; let d : ℕ × ℕ → ℝ := fun z => D z.2 z.1; let g : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K z); let den : ℕ × ℕ → ℕ := fun z => K z / g z; let num : ℕ × ℕ → ℕ := fun z => z.2 / g z; let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); let P : ℕ × ℕ → ℕ → ℂ := fun z h => ∑ i ∈ O z.2 z.1, U (X i z.1) ^ h; let R : ℕ × ℕ → ℕ → ℂ := fun z h => ∑ i ∈ (Finset.range z.2).filter (fun i => X i z.1 % 2 = 0), (U (X i z.1) ^ h) / (X i z.1 : ℂ); ∃ V : ℝ, 0 < V ∧ ∀ H Y : ℕ, 0 < H → 0 < Y → ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy z ∧ Y ≤ z.1) → (let w : ℂ := U 3 ^ H; let t : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (H : ℂ) / (Real.log 2 : ℂ); (∑ z ∈ S, ‖(1 - w) * P z H‖) ≤ V * (H : ℝ) * (Y : ℝ) ^ (-(1 / 20 : ℝ)) ∧ (∑ z ∈ S, ‖(3 - 2 * w) * (1 - w) * P z H - t * w * R z H‖) ≤ V * (H : ℝ) ^ 2 * (Y : ℝ) ^ (-(21 / 20 : ℝ))))) := by
  classical
  intro T X O W C a D Btm Cy K d g den num U P R
  exact DriftTransfer.result
