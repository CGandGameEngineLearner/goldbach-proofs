import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset
noncomputable section
namespace UniformOrbit

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def atT (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
def tag (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0
def cnt (n : ℕ) (p : ℕ → Prop) :=
  (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (range n)).card

lemma tag_bounds (P : Prop) : 0 ≤ tag P ∧ tag P ≤ 1 := by
  unfold tag;split <;> norm_num
lemma sum_tag (n : ℕ) (p : ℕ → Prop) :
    (cnt n p : ℝ) = ∑ i ∈ range n, tag (p i) := by
  classical
  rw [cnt,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold tag
  split_ifs <;> simp

lemma after (j h x : ℕ) : atT (h+j) x = atT j (atT h x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih

def meet (x y : ℕ) := ∃ k, atT k x = atT k y
def ret (t p : ℕ) := 0 < p ∧ ∃ a : ℕ, atT (a+p) t = atT a t
def per (t p : ℕ) := (p = 0 ∧ ∀ d, ¬ret t d) ∨ (ret t p ∧ ∀ d < p, ¬ret t d)

lemma forever {p t b : ℕ} (u : atT (b+p) t = atT b t) (a q : ℕ) :
    atT (b+a+p*q) t = atT (b+a) t := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,show b+a+(p*q+p)=b+p+(a+p*q) by omega,after (a+p*q),u,
      ← after,← Nat.add_assoc,ih]

lemma small_residue {t p : ℕ} (hp : ret t p) (hmin : ∀ d < p, ¬ret t d)
    {a d : ℕ} (u : atT (a+d) t = atT a t) : d % p = 0 := by
  obtain ⟨h,b,hb⟩ := hp
  by_contra hn
  apply hmin _ (Nat.mod_lt d h)
  refine ⟨Nat.pos_of_ne_zero hn,b+a,?_⟩
  have e := forever hb (a+d % p) (d/p)
  rw [show b+(a+d % p)+p*(d/p)=a+d+b by have := Nat.mod_add_div d p;omega,
    after b (a+d),u,← after] at e
  rw [Nat.add_assoc,← e,Nat.add_comm a b]


lemma shifts {t p : ℕ} (k l : ℕ) (u : per t p) :
    meet (atT k t) (atT l t) ↔ k % p = l % p := by
  change (∃ i, atT i (atT k t) = atT i (atT l t)) ↔ _
  simp only [← after, Nat.add_comm k, Nat.add_comm l]
  have hf : ∀ i d, atT (i+d) t = atT i t → d % p=0 := by
    intro i d e
    rcases u with h|h
    · have : d = 0 := by
        by_contra hn
        exact h.2 d ⟨Nat.pos_of_ne_zero hn,i,e⟩
      simp [this]
    · exact small_residue h.1 h.2 e
  constructor
  · rintro ⟨i,hi⟩
    rcases le_total k l with h|h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [← Nat.add_assoc] at hi
      rw [Nat.add_mod, hf _ _ hi.symm,Nat.add_zero,Nat.mod_mod]
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [← Nat.add_assoc] at hi
      rw [Nat.add_mod,hf _ _ hi,Nat.add_zero,Nat.mod_mod]
  · intro e
    rcases u with h|h
    · rw [h.1,Nat.mod_zero,Nat.mod_zero] at e
      exact ⟨0,by rw [e]⟩
    · obtain ⟨_,a,ha⟩ := h.1
      refine ⟨a,?_⟩
      have ek := forever ha (k % p) (k/p)
      have el := forever ha (l % p) (l/p)
      rw [Nat.add_assoc,Nat.mod_add_div,e] at ek
      rw [Nat.add_assoc,Nat.mod_add_div] at el
      exact ek.trans el.symm

def joins (x y : ℕ) := ∃ i j, atT i x = atT j y
def bit (x y : ℕ) := tag (meet x y)
def err (i : ℕ) := tag (¬meet i (i+1))
def U (x X : ℕ) := ∑ j ∈ range X, bit x (j+1)
def W (x X : ℕ) := ∑ j ∈ range X, tag (joins x (j+1))
def D (X : ℕ) := ∑ j ∈ range X, err (j+1)

lemma ty {p : Prop} (h : p) : tag p = 1 := by unfold tag;exact ite_eq_left h
lemma tn {p : Prop} (h : ¬p) : tag p = 0 := by unfold tag;exact ite_eq_right h
lemma meet.sym {x y : ℕ} : meet x y → meet y x := fun ⟨i,h⟩ => ⟨i,h.symm⟩

lemma simult (x y n : ℕ) : meet (atT n x) (atT n y) ↔ meet x y := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨n+i,by rw [after,after i n y,h]⟩
  · rintro ⟨i,h⟩
    exact ⟨i,by rw [← after,← after,Nat.add_comm n,after,after n i y,h]⟩

lemma meet.chain {x y z : ℕ} (a : meet x y) (b : meet y z) : meet x z := by
  obtain ⟨n,hn⟩ := a
  apply (simult _ _ n).mp
  rw [hn]
  exact (simult _ _ n).mpr b

lemma same_set {x y : ℕ} (a : meet x y) (z : ℕ) : meet x z ↔ meet y z :=
  ⟨fun u => a.sym.chain u,fun v => a.chain v⟩

lemma same_count {x y : ℕ} (a : meet x y) (X : ℕ) : U x X = U y X := by
  simp only [U, bit, same_set a]

lemma tag_exists {x y p : ℕ} (hp : per x p) (h : 0 < p) (v : joins x y) :
    ∃ i ∈ range p, meet (atT i x) y := by
  obtain ⟨a,b,e⟩ := v
  refine ⟨(a+(p-b % p)) % p,mem_range.mpr (Nat.mod_lt _ h),?_⟩
  apply (simult _ _ b).mp
  rw [← after,← e,shifts _ _ hp]
  have w : b+(p-b % p) ≡ 0 [MOD p] := by
    refine (Nat.ModEq.add_right _ (show b ≡ b % p [MOD p] from (Nat.mod_mod _ _).symm)).trans ?_
    rw [Nat.add_sub_of_le (Nat.mod_lt b h).le];change p % p = 0 % p;simp
  have z := w.add_left a
  rw [Nat.add_zero,show a+(b+(p-b % p)) = a+(p-b % p)+b by omega] at z
  rw [Nat.mod_add_mod]
  exact z

lemma sep {x p l y i j : ℕ} (hp : per x p) (hl : p = 0 ∨ l ≤ p)
    (hi : i ∈ range l) (hj : j ∈ range l)
    (u : meet (atT i x) y) (v : meet (atT j x) y) : i = j := by
  have w := (shifts _ _ hp).mp (u.chain v.sym)
  rcases hl with h|h
  · simpa [h] using w
  · rwa [Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le h),
      Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le h)] at w

lemma row_sup {x p l : ℕ} (hp : per x p) (hl : p = 0 ∨ l ≤ p) (y : ℕ) :
    ∑ i ∈ range l, bit (atT i x) y ≤ 1 := by
  by_cases e : ∃ i ∈ range l, meet (atT i x) y
  · obtain ⟨i,hi,u⟩ := e
    rw [sum_eq_single_of_mem i hi,bit,ty u]
    intro j hj hne
    exact tn fun v => hne (sep hp hl hj hi v u)
  · rw [sum_eq_zero (fun i hi => show bit (atT i x) y = 0 from tn fun v => e ⟨i,hi,v⟩)]
    exact zero_le_one

lemma count_cap {x p l : ℕ} (hp : per x p) (hl : p = 0 ∨ l ≤ p) (X : ℕ) :
    ∑ i ∈ range l, U (atT i x) X ≤ (X:ℝ) := by
  unfold U
  rw [sum_comm]
  exact (sum_le_sum (fun j _ => row_sup hp hl (j+1))).trans (by simp)

lemma count_exact {x p : ℕ} (hp : per x p) (h : 0 < p) (X : ℕ) :
    ∑ i ∈ range p, U (atT i x) X = W x X := by
  unfold U W
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : joins x (j+1)
  · obtain ⟨i,hi,u⟩ := tag_exists hp h e
    rw [ty e]
    exact le_antisymm (row_sup hp (Or.inr le_rfl) _)
      ((ty u).symm.le.trans (single_le_sum (fun _ _ => (tag_bounds _).1) hi))
  · rw [tn e]
    apply sum_eq_zero
    intro i _
    apply tn
    rintro ⟨k,hk⟩
    exact e ⟨i+k,k,by rw [after,hk]⟩

end UniformOrbit
end

open Finset
noncomputable section
namespace UniformOrbit

lemma upper {X : ℕ} (s : ℕ → Prop) :
    (∑ i ∈ range X, tag (s (i+1))) ≤ (X : ℝ) :=
  (sum_le_sum (fun i _ => (tag_bounds (s (i+1))).2)).trans (by simp)

lemma bounds (x X : ℕ) : 0 ≤ U x X ∧ U x X ≤ (X:ℝ) :=
  ⟨sum_nonneg fun _ _ => (tag_bounds _).1,upper (meet x)⟩
lemma wb (x X : ℕ) : 0 ≤ W x X ∧ W x X ≤ (X:ℝ) :=
  ⟨sum_nonneg fun _ _ => (tag_bounds _).1,upper (joins x)⟩

lemma prefix_gap (x A B : ℕ) (h : A ≤ B) :
    U x A ≤ U x B ∧ U x B - U x A ≤ (B:ℝ) - A := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold U
  rw [sum_range_add,Nat.cast_add]
  have l : 0 ≤ ∑ i ∈ range d, bit x (A+i+1) :=
    sum_nonneg fun _ _ => (tag_bounds _).1
  have r : (∑ i ∈ range d, bit x (A+i+1)) ≤ (d:ℝ) :=
    (sum_le_sum (fun i _ => (tag_bounds (meet x (A+i+1))).2)).trans (by simp)
  constructor <;> linarith

lemma edge (x i : ℕ) : |bit x i - bit x (i+1)| ≤ err i := by
  by_cases e : meet i (i+1)
  · have v : meet x i ↔ meet x (i+1) := ⟨fun u => u.chain e,fun u => u.chain e.sym⟩
    rw [bit,bit,v,sub_self,abs_zero]
    exact (tag_bounds _).1
  · rw [err,ty e,abs_le,bit,bit]
    constructor <;> linarith only [tag_bounds (meet x i),tag_bounds (meet x (i+1))]

lemma step (x y : ℕ) : bit x y = bit (T x) (T y) := by
  unfold bit
  rw [← simult x y 1]
  rfl

lemma ev (x i : ℕ) : bit x (2*i+2) = bit (T x) (i+1) := by
  rw [step,show T (2*i+2) = i+1 by unfold T; split <;> omega]

lemma odd (x i : ℕ) : bit (2*x) (2*i+1) = bit x (3*i+2) := by
  rw [step,show T (2*x) = x by unfold T; split <;> omega,
    show T (2*i+1) = 3*i+2 by unfold T; split <;> omega]

lemma double (x X : ℕ) : |U x (2*X) - 2 * U (T x) X| ≤ D (2*X) := by
  induction X with
  | zero => simp [U,D]
  | succ X ih =>
    have e := edge x (2*X+1)
    rw [abs_le] at e ih ⊢
    unfold U D at ih ⊢
    rw [Nat.mul_succ]
    simp only [sum_range_succ]
    have q : 0 ≤ err (2*X+2) := (tag_bounds _).1
    rw [ev] at e ⊢
    constructor <;> linarith only [e,ih,q]

lemma triple (x X : ℕ) : |U x (3*X) - 3 * U x X| ≤ 3 * D (2*X) + D (3*X) := by
  induction X with
  | zero => simp [U,D]
  | succ X ih =>
    have a := edge x (3*X+1)
    have b := edge x (3*X+2)
    have c := edge (2*x) (2*X+1)
    rw [odd,ev,show T (2*x)=x by unfold T;split <;> omega] at c
    rw [abs_le] at ih a b c ⊢
    unfold U D at ih ⊢
    rw [Nat.mul_succ, Nat.mul_succ]
    simp only [sum_range_succ]
    have e : 0 ≤ err (2*X+2) := (tag_bounds _).1
    have d : 0 ≤ err (3*X+3) := (tag_bounds _).1
    constructor <;> linarith only [a,b,c,ih,e,d]

end UniformOrbit
end

open Finset
noncomputable section
namespace UniformOrbit

def sparse := ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → D X ≤ δ * X
def law (A i : ℕ) := 0 < A ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
  ∀ X : ℕ, N ≤ X → ∀ x : ℕ, |U x (A*X) - A * U (atT i x) X| ≤ δ * X

lemma large {n X B : ℕ} (h : n ≤ X) (b : 0 < B) : n ≤ B*X :=
  h.trans (Nat.le_mul_of_pos_left X b)

lemma law2 (s : sparse) : law 2 1 := by
  refine ⟨by decide,fun δ hd => ?_⟩
  obtain ⟨N,hN⟩ := s (δ/2) (by positivity)
  refine ⟨N,fun X hX x => ?_⟩
  have d := hN (2*X) (large hX (by decide))
  rw [Nat.cast_mul,Nat.cast_ofNat] at d
  rw [Nat.cast_ofNat]
  exact (double x X).trans (by linarith only [d])

lemma law3 (s : sparse) : law 3 0 := by
  refine ⟨by decide,fun δ hd => ?_⟩
  obtain ⟨N,hN⟩ := s (δ/9) (by positivity)
  refine ⟨N,fun X hX x => ?_⟩
  have d := hN (2*X) (large hX (by decide))
  have e := hN (3*X) (large hX (by decide))
  rw [Nat.cast_mul,Nat.cast_ofNat] at d e
  rw [Nat.cast_ofNat]
  exact (triple x X).trans (by linarith only [d,e])

lemma law.mul {A B i j : ℕ} (a : law A i) (b : law B j) : law (A*B) (i+j) := by
  obtain ⟨ha,hA⟩ := a
  obtain ⟨hb,hB⟩ := b
  refine ⟨by positivity,fun δ hd => ?_⟩
  let z := δ/((A:ℝ)+B)
  have hz : 0 < z := by unfold z;positivity
  obtain ⟨n,a'⟩ := hA z hz
  obtain ⟨m,b'⟩ := hB z hz
  refine ⟨n+m,fun X hX x => ?_⟩
  have u := abs_le.mp (a' (B*X) (large (by omega) hb) x)
  have v := abs_le.mp (b' X (by omega) (atT i x))
  have w := mul_le_mul_of_nonneg_left v.1 (Nat.cast_nonneg A)
  have w' := mul_le_mul_of_nonneg_left v.2 (Nat.cast_nonneg A)
  have eq : z*((A:ℝ)+B) * X = δ*X := by unfold z;rw [div_mul_cancel₀ _ (by positivity)]
  rw [Nat.cast_mul] at u
  rw [Nat.mul_assoc, Nat.cast_mul,after,abs_le]
  constructor <;> linarith only [u,w,w',eq]

lemma law.powers {A i : ℕ} (a : law A i) (n : ℕ) : law (A^n) (i*n) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.mul_zero]
    refine ⟨by decide,fun δ hd => ⟨0,fun X _ x => ?_⟩⟩
    simp [show atT 0 x = x from rfl]
    positivity
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact ih.mul a

lemma by2 (s : sparse) (i : ℕ) : law (2^i) i := by simpa using (law2 s).powers i
lemma by3 (s : sparse) (j : ℕ) : law (3^j) 0 := by simpa using (law3 s).powers j

def mixed (p a : ℕ) := ∃ i j : ℕ, a = 2^(p*i) * 3^j
lemma mixed.positive {p a : ℕ} (ha : mixed p a) : 0 < a := by
  obtain ⟨i,j,rfl⟩ := ha
  positivity
lemma mixed.pow {p a : ℕ} (h : mixed p a) (n : ℕ) : mixed p (a^n) := by
  obtain ⟨i,j,rfl⟩ := h
  exact ⟨i*n,j*n,by rw [mul_pow,← pow_mul,← pow_mul, Nat.mul_assoc]⟩

lemma mixed.action {p a : ℕ} (h : mixed p a) (s : sparse) (i : ℕ)
    (δ : ℝ) (hd : 0 < δ) : ∃ N : ℕ, ∀ X ≥ N, ∀ x : ℕ, per x p →
    |U x (a * 2^i * X) - (a * 2^i : ℕ) * U (atT i x) X| ≤ δ * X := by
  obtain ⟨b,c,rfl⟩ := h
  obtain ⟨N,hN⟩ := (((by2 s (p*b)).mul (by3 s c)).mul (by2 s i)).2 δ hd
  refine ⟨N,fun X hX x hp => ?_⟩
  have e : meet (atT (p*b+0+i) x) (atT i x) := by
    rw [shifts _ _ hp,Nat.add_zero,Nat.add_comm, Nat.add_mul_mod_self_left]
  rw [← same_count e X]
  exact hN X hX x

end UniformOrbit
end

open Finset
noncomputable section
namespace UniformOrbit

def idx (k : ℕ) := Nat.log 3 (2^k)
def frac (k : ℕ) := (2^k : ℕ) / ((3^idx k : ℕ) : ℝ)

lemma powers (k : ℕ) : 3^idx k ≤ (2:ℕ)^k ∧ (2:ℕ)^k ≤ 3^idx k * 3 := by
  have e := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^k)
  rw [pow_succ] at e
  exact ⟨Nat.pow_log_le_self 3 (by positivity),e.le⟩
lemma interval (k : ℕ) : 1 ≤ frac k ∧ frac k ≤ 3 := by
  unfold frac
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),one_mul,mul_comm (3:ℝ)]
  exact_mod_cast powers k

lemma different {k j : ℕ} (h : k < j) : frac k ≠ frac j := by
  unfold frac
  rw [ne_eq,div_eq_div_iff (by positivity) (by positivity)]
  intro e
  have v : (2:ℕ)^k*3^idx j = 2^j*3^idx k := by exact_mod_cast e
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
  rw [show j=k+(a+1) by omega,pow_add,mul_assoc] at v
  have e₁ := Nat.mul_left_cancel (by positivity : 0 < (2:ℕ)^k) v
  apply (show Odd (3^idx (k+(a+1))) from (show Odd (3:ℕ) by decide).pow).not_two_dvd_nat
  rw [e₁,pow_succ',mul_assoc]
  exact dvd_mul_right _ _

lemma ratio_exists {p : ℕ} (hp : 0 < p) {δ : ℝ} (hd : 0 < δ) :
    ∃ a b, mixed p a ∧ mixed p b ∧ (1:ℝ) < a / (b:ℝ) ∧ a / (b:ℝ) ≤ 1+δ := by
  let f := fun i => frac (p*i)
  let box := fun i => ⌊f i / δ⌋₊
  obtain ⟨L,hL⟩ := exists_nat_gt (3/δ)
  have lo (i) : 1 ≤ f i := (interval _).1
  have nn (i) : 0 ≤ f i / δ := div_nonneg (zero_le_one.trans (lo i)) hd.le
  have bd : Set.MapsTo box (range (L+1)) (range L) := by
    intro i _
    change box i ∈ range L
    rw [mem_range]
    exact (Nat.floor_lt (nn i)).mpr ((div_le_div_of_nonneg_right (interval _).2 hd.le).trans_lt hL)
  obtain ⟨i,_,j,_,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (range L).card < (range (L+1)).card) bd
  have neq : f i ≠ f j := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact different (Nat.mul_lt_mul_of_pos_left h hp)
    · exact (different (Nat.mul_lt_mul_of_pos_left h hp)).symm
  have ord : ∃ i j, f j < f i ∧ box i = box j := by
    rcases lt_or_gt_of_ne neq with h|h
    · exact ⟨j,i,h,e.symm⟩
    · exact ⟨i,j,h,e⟩
  obtain ⟨u,v,lt,eq⟩ := ord
  have uf : f u / δ < (box u : ℝ)+1 := Nat.lt_floor_add_one _
  rw [eq] at uf
  have vf : (box v : ℝ) ≤ f v / δ := Nat.floor_le (nn v)
  have hdiff : f u - f v < δ := by
    rw [← div_lt_one hd,sub_div]
    linarith only [uf,vf]
  have hpos : 0 < f v := zero_lt_one.trans_le (lo v)
  have r₁ : 1 < f u / f v := (one_lt_div hpos).mpr lt
  have r₂ : f u / f v ≤ 1+δ := by
    rw [div_le_iff₀ hpos]
    nlinarith only [hdiff,hd,lo v]
  let a := 2^(p*u)*3^idx (p*v)
  let b := 2^(p*v)*3^idx (p*u)
  have q : f u / f v = (a:ℝ)/(b:ℝ) := by
    unfold a b f frac
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  exact ⟨a,b,⟨u,idx (p*v),rfl⟩,⟨v,idx (p*u),rfl⟩,q ▸ r₁,q ▸ r₂⟩

lemma near {p : ℕ} (hp : 0 < p) (i : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ a b, mixed p a ∧ mixed p b ∧ a ≤ b*2^i ∧ ((b*2^i:ℕ):ℝ) ≤ (1+δ)*a := by
  obtain ⟨u,v,hu,hv,h₁,h₂⟩ := ratio_exists hp hd
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i)) h₁
  refine ⟨u^n,v^n,hu.pow n,hv.pow n,?_,?_⟩
  · have vp := hv.positive
    rw [div_pow,div_le_iff₀ (by positivity),mul_comm] at hn
    exact_mod_cast hn
  · rw [pow_succ] at hn'
    have v₁ := mul_le_mul_of_nonneg_left h₂
      (by positivity : (0:ℝ) ≤ ((u:ℝ)/v)^n)
    have v₂ := hn'.le.trans v₁
    rw [div_pow,div_mul_eq_mul_div] at v₂
    have vp := hv.positive
    rw [le_div_iff₀ (by positivity)] at v₂
    push_cast
    rw [mul_comm ((v:ℝ)^n),mul_comm (1+δ)]
    exact v₂

end UniformOrbit
end

open Finset
noncomputable section
namespace UniformOrbit

lemma finite_all {P : ℕ → ℕ → Prop} (l : ℕ)
    (h : ∀ i : ℕ, ∃ N : ℕ, ∀ X ≥ N, P i X) :
    ∃ N : ℕ, ∀ X ≥ N, ∀ i < l, P i X := by
  induction l with
  | zero => exact ⟨0,by simp⟩
  | succ l ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := h l
    refine ⟨a+b,fun X hX i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with u|u
    · exact ha X (by omega) i u
    · rw [u];exact hb X (by omega)

lemma close {x y a b X : ℕ} {δ : ℝ} (hd : 0 < δ) (ha : 0 < a)
    (ab : a ≤ b) (diff : (b:ℝ) ≤ (1+δ)*a)
    (u : |U x (a*X) - (a:ℝ)*U x X| ≤ δ*X)
    (v : |U x (b*X) - (b:ℝ)*U y X| ≤ δ*X) :
    |U x X - U y X| ≤ 3*δ*X := by
  have e := prefix_gap x (a*X) (b*X) (Nat.mul_le_mul_right _ ab)
  rw [Nat.cast_mul,Nat.cast_mul] at e
  have f : (a:ℝ) ≤ b := by exact_mod_cast ab
  have a₁ : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h1 := mul_le_mul_of_nonneg_right (sub_nonneg.mpr f) (bounds y X).1
  have h2 := mul_le_mul_of_nonneg_left (bounds y X).2 (sub_nonneg.mpr f)
  have h3 := mul_le_mul_of_nonneg_right diff (Nat.cast_nonneg X : (0:ℝ) ≤ X)
  have h4 := mul_le_mul_of_nonneg_right a₁ (by positivity : 0 ≤ δ*(X:ℝ))
  rw [abs_le] at u v ⊢
  constructor <;> apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ha : (0:ℝ) < a)
  · linarith only [e.2,u.2,v.1,h1,h3,h4]
  · linarith only [e.1,u.1,u.2,v.1,v.2,h2,h3,h4]

lemma short_one (s : sparse) {p : ℕ} (hp : 0 < p) (i : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ X ≥ N, ∀ x : ℕ, per x p → |U x X - U (atT i x) X| ≤ 3*δ*X := by
  obtain ⟨a,b,ha,hb,h,d⟩ := near hp i hd
  obtain ⟨n,hn⟩ := ha.action s 0 δ hd
  obtain ⟨k,hk⟩ := hb.action s i δ hd
  refine ⟨n+k,fun X hX x hx => close hd ha.positive h d ?_ (hk X (by omega) x hx)⟩
  have v := hn X (by omega) x hx
  rw [pow_zero,Nat.mul_one] at v
  exact v

lemma short_avg (s : sparse) {p : ℕ} (hp : 0 < p) {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ X ≥ N, ∀ x : ℕ, per x p → |U x X - W x X/(p:ℝ)| ≤ 3*δ*X := by
  obtain ⟨n,hn⟩ := finite_all p (fun i => short_one s hp i hd)
  refine ⟨n,fun X hX x hx => ?_⟩
  have e : |∑ i ∈ range p, (U x X - U (atT i x) X)| ≤ ∑ _i ∈ range p, 3*δ*X :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => hn X hX i (mem_range.mp hi) x hx)
  rw [sum_sub_distrib,count_exact hx hp X,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul] at e
  have pos : (0:ℝ) < p := Nat.cast_pos.mpr hp
  apply le_of_mul_le_mul_left _ pos
  rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos,mul_sub,mul_div_cancel₀ _ pos.ne']
  exact e

lemma long_one (s : sparse) (i : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ X ≥ N, ∀ x : ℕ, U x X ≤ 3 * U (atT i x) X + 2*δ*X := by
  obtain ⟨a,ha⟩ := (by3 s (idx i)).2 δ hd
  obtain ⟨b,hb⟩ := (by2 s i).2 δ hd
  refine ⟨a+b,fun X hX x => ?_⟩
  have u := (abs_le.mp (ha X (by omega) x)).1
  change -(δ*X) ≤ U x (3^idx i*X) - ((3^idx i:ℕ):ℝ)*U x X at u
  have v := (abs_le.mp (hb X (by omega) x)).2
  have e := (prefix_gap x _ _ (Nat.mul_le_mul_right X (powers i).1)).1
  have f : ((2^i:ℕ):ℝ) ≤ ((3^idx i:ℕ):ℝ)*3 := by exact_mod_cast (powers i).2
  have g := mul_le_mul_of_nonneg_right f (bounds (atT i x) X).1
  have h : (1:ℝ) ≤ ((3^idx i:ℕ):ℝ) := by exact_mod_cast (by positivity : 0 < (3:ℕ)^idx i)
  have j := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ δ*(X:ℝ))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ((3^idx i:ℕ):ℝ))
  linarith only [u,v,e,g,j]

end UniformOrbit
end

open Finset
noncomputable section
namespace UniformOrbit

lemma long_avg (s : sparse) {l : ℕ} {δ : ℝ} (hd : 0 < δ) (hl : 3 ≤ δ*l) :
    ∃ N : ℕ, ∀ X ≥ N, ∀ x p : ℕ, per x p → (p = 0 ∨ l ≤ p) →
    |U x X - (if p = 0 then 0 else W x X / (p:ℝ))| ≤ 3*δ*X := by
  obtain ⟨N,hN⟩ := finite_all l (fun i => long_one s i hd)
  have pos : (0:ℝ) < l := by
    by_contra! q
    linarith only [hl,mul_nonpos_of_nonneg_of_nonpos hd.le q]
  refine ⟨N,fun X hX x p hp h => ?_⟩
  have e : ∑ _i ∈ range l, U x X ≤ ∑ i ∈ range l, (3 * U (atT i x) X + 2*δ*X) :=
    sum_le_sum fun i hi => hN X hX i (mem_range.mp hi) x
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at e
  have ux : U x X ≤ 3 * δ * X := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [e,count_cap hp h X,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg X)]
  have w : 0 ≤ (if p = 0 then 0 else W x X/(p:ℝ)) ∧
      (if p = 0 then 0 else W x X/(p:ℝ)) ≤ 3*δ*X := by
    by_cases z : p = 0
    · rw [ite_eq_left z];exact ⟨le_rfl,by positivity⟩
    have le : (l:ℝ) ≤ p := by exact_mod_cast h.resolve_left z
    have pp := pos.trans_le le
    rw [ite_eq_right z]
    refine ⟨div_nonneg (wb _ _).1 pp.le,(div_le_iff₀ pp).mpr ?_⟩
    have hp' : 3 ≤ δ*p := hl.trans (mul_le_mul_of_nonneg_left le hd.le)
    linarith only [(wb x X).2,mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg X),
      Nat.cast_nonneg X (α:=ℝ)]
  rw [abs_le]
  constructor <;> linarith only [ux,w,(bounds x X).1]

theorem all_classes (s : sparse) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ X x p : ℕ, N ≤ X → 0 < x → per x p →
    |U x X - (if p = 0 then 0 else W x X / (p:ℝ))| ≤ ε * X := by
  let δ := ε/3
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨l,h⟩ := exists_nat_gt (3/δ)
  have hl : 3 ≤ δ*l := by rw [mul_comm]; exact ((div_lt_iff₀ hd).mp h).le
  obtain ⟨N,hN⟩ := long_avg s hd hl
  obtain ⟨M,hM⟩ := finite_all l (fun n => short_avg s (Nat.succ_pos n) hd)
  refine ⟨N+M,fun X x p hX _ hp => ?_⟩
  rw [show ε = 3*δ by unfold δ;ring]
  by_cases w : p = 0 ∨ l ≤ p
  · exact hN X (by omega) x p hp w
  · push Not at w
    rw [ite_eq_right w.1]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero w.1
    exact hM X (by omega) n (by omega) x hp

end UniformOrbit
end

theorem Conjectures.Collatz.BasinUniformClasses : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let S : ℕ → ℕ → Prop := fun x y => ∃ k : ℕ, Tn k x = Tn k y; let J : ℕ → ℕ → Prop := fun x y => ∃ i j : ℕ, Tn i x = Tn j y; let U : ℕ → ℕ → ℝ := fun x X => (cnt X (fun i => S x (i + 1)) : ℝ); let W : ℕ → ℕ → ℝ := fun x X => (cnt X (fun i => J x (i + 1)) : ℝ); let ret : ℕ → ℕ → Prop := fun t p => 0 < p ∧ ∃ a : ℕ, Tn (a + p) t = Tn a t; let per : ℕ → ℕ → Prop := fun t p => (p = 0 ∧ ∀ d : ℕ, ¬ ret t d) ∨ (ret t p ∧ ∀ d : ℕ, d < p → ¬ ret t d); (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → (cnt X (fun i => ¬ S (i + 1) (i + 2)) : ℝ) ≤ ε * X) → (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X x p : ℕ, N ≤ X → 0 < x → per x p → |U x X - (if p = 0 then 0 else W x X / (p : ℝ))| ≤ ε * X))) := by
  classical
  intro T Tn cnt S J U W ret per hyp ε he
  have s : UniformOrbit.sparse := by
    intro δ hd
    obtain ⟨N,hN⟩ := hyp δ hd
    refine ⟨N,fun X hX => ?_⟩
    exact (UniformOrbit.sum_tag X (fun i => ¬ UniformOrbit.meet (i+1) (i+2))).symm.le.trans (hN X hX)
  obtain ⟨N,hN⟩ := UniformOrbit.all_classes s ε he
  refine ⟨N,fun X x p hX hx hp => ?_⟩
  have u : U x X = UniformOrbit.U x X := UniformOrbit.sum_tag _ (fun i => S x (i+1))
  have w : W x X = UniformOrbit.W x X := UniformOrbit.sum_tag _ (fun i => J x (i+1))
  rw [u,w]
  exact hN X x p hX hx hp
