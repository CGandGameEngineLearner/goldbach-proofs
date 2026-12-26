import Conjectures.Collatz.BasinAnchor.Cubic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset AnchorFusion
noncomputable section
namespace EntryTable

def q (u x : ℕ) := ∑ i ∈ range u, (T^[i] x) % 2
def record (S : Finset ℕ) (x v u w : ℕ) :=
  v ∈ S ∧ T^[u] x = v ∧ (∀ j, j < u → T^[j] x ∉ S) ∧ w = q u x
abbrev Tag := ℕ × ℕ × ℕ
def reads (S : Finset ℕ) (x : ℕ) (p : Tag) := record S x p.1 p.2.1 p.2.2
def joint (S : Finset ℕ) (l x : ℕ) (p : Tag) := ∀ i, i < l → reads S (x+i) p
def same (S : Finset ℕ) (x y : ℕ) := ∀ p, reads S x p ↔ reads S y p

lemma unique {S : Finset ℕ} {x : ℕ} {p r : Tag} (a : reads S x p) (b : reads S x r) : p = r := by
  obtain ⟨hp,e,m,c⟩ := a
  obtain ⟨hr,d,n,f⟩ := b
  have u : p.2.1 = r.2.1 := by
    rcases lt_trichotomy p.2.1 r.2.1 with h|h|h
    · exact (n _ h (e.symm ▸ hp)).elim
    · exact h
    · exact (m _ h (d.symm ▸ hr)).elim
  rw [u] at e c
  exact Prod.ext (e.symm.trans d) (Prod.ext u (c.trans f.symm))

lemma joint.zero {S : Finset ℕ} {l x : ℕ} {p : Tag} (a : joint S l x p) (hl : 0 < l) :
    reads S x p := a 0 hl
lemma one {S : Finset ℕ} {x : ℕ} {p : Tag} : joint S 1 x p ↔ reads S x p := by
  refine ⟨fun h => h.zero (by decide),fun h i hi => ?_⟩
  have : i = 0 := by omega
  simpa [this] using h

lemma step_U (n x : ℕ) : T^[n] x = U n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',U_step,ih]

lemma Q_eq (n x : ℕ) : q n x = Q n x := by
  simp only [q,Q,step_U]

lemma beyond {t h x : ℕ} (hx : t*2^h < x) (i : ℕ) (hi : i ≤ h) : t < T^[i] x := by
  have e (j : ℕ) : x ≤ U j x * 2^j := by
    induction j with
    | zero => simp [U]
    | succ j ih =>
      have a : U j x ≤ 2*T (U j x) := by unfold T;split <;> omega
      rw [U_step,pow_succ]
      exact ih.trans ((Nat.mul_le_mul_right _ a).trans_eq (by ring))
  rw [step_U]
  by_contra! hh
  exact hx.not_ge ((e i).trans (Nat.mul_le_mul hh (Nat.pow_le_pow_right (by decide) hi)))

lemma transport {t h x y : ℕ} {S : Finset ℕ} (ht : S ⊆ Icc 1 t)
    (hx : t*2^h < x) (hy : t*2^h < y) (e : label h x = label h y)
    (p : Tag) (r : reads S x p) : reads S y p := by
  obtain ⟨v,a,b,c⟩ := r
  have g : h ≤ p.2.1 := by
    by_contra! l
    have w := beyond hx p.2.1 l.le
    rw [a] at w
    exact w.not_ge (mem_Icc.mp (ht v)).2
  have agree (j : ℕ) (hj : h ≤ j) :
      T^[j] x = T^[j] y ∧ q j x = q j y := by
    rw [step_U,step_U,Q_eq,Q_eq]
    have u := label_fwd hj e
    exact ⟨congrArg Prod.snd u,congrArg Prod.fst u⟩
  obtain ⟨u,o⟩ := agree _ g
  refine ⟨v,u.symm.trans a,fun j hj => ?_,c.trans o⟩
  rcases le_total h j with l|l
  · rw [← (agree j l).1]
    exact b j hj
  · exact fun hf => (beyond hy j l).not_ge (mem_Icc.mp (ht hf)).2

lemma synchronized {t h l x : ℕ} {S : Finset ℕ} (ht : S ⊆ Icc 1 t)
    (hx : t*2^h < x) (a : agrees h l x) {i : ℕ} (hi : i < l) :
    same S x (x+i) := by
  have g : label h (x+i) = label h x := Prod.ext (a.2 i hi) (a.1 i hi)
  have y : t*2^h < x+i := by omega
  exact fun p => ⟨transport ht hx y g.symm p,transport ht y hx g p⟩

def prior (x : ℕ) (p : Tag) : Tag := (p.1,p.2.1+1,p.2.2+x % 2)
lemma forward {x : ℕ} {S : Finset ℕ} (nx : x ∉ S) (p : Tag) :
    reads S x (prior x p) ↔ reads S (T x) p := by
  have v : q (p.2.1+1) x = q p.2.1 (T x) + x % 2 := by
    rw [q,q,sum_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  unfold reads record prior
  simp only [Function.iterate_succ_apply,v,add_left_inj]
  constructor
  · rintro ⟨a,b,c,d⟩
    refine ⟨a,b,fun j hj => ?_,d⟩
    have h := c (j+1) (by omega)
    rwa [Function.iterate_succ_apply] at h
  · rintro ⟨a,b,c,d⟩
    refine ⟨a,b,fun j hj => ?_,d⟩
    cases j with
    | zero => exact nx
    | succ j => rw [Function.iterate_succ_apply];exact c j (by omega)

lemma descend {x : ℕ} {S : Finset ℕ} (nx : x ∉ S) {p : Tag} (a : reads S x p) :
    ∃ r, reads S (T x) r := by
  have h : 0 < p.2.1 := by
    by_contra! e
    have u := a.2.1
    rw [show p.2.1 = 0 by omega,Function.iterate_zero_apply] at u
    exact nx (u.symm ▸ a.1)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have u := a.2.1
  rw [hi,Function.iterate_succ_apply] at u
  refine ⟨(p.1,i,q i (T x)),a.1,u,fun j hj => ?_,rfl⟩
  change j < i at hj
  have b := a.2.2.1 (j+1) (by omega)
  rwa [Function.iterate_succ_apply] at b

end EntryTable
end

open Finset AnchorFusion
noncomputable section
namespace EntryTable

structure Test where
  m : ℕ
  S : Finset ℕ
  g : ℕ → ℕ → ℕ → ℝ
  mp : 0 < m
  bd : ∀ v r s, |g v r s| ≤ 1

def weight (D : Test) (i j : ℕ) (p : Tag) :=
  D.g p.1 ((p.2.1+i) % D.m) ((p.2.2+j) % D.m)

def stamp (D : Test) (i j l x : ℕ) : ℝ := by
  classical
  exact if h : ∃ p, joint D.S l x p then weight D i j h.choose else 0

def score (D : Test) (i j x : ℕ) : ℝ := stamp D i j 1 x
def mass (D : Test) (i j Y : ℕ) : ℝ := ∑ n ∈ range Y, score D i j (n+1)
def av (D : Test) (i j Y : ℕ) := mass D i j Y / Y

variable {D : Test} {x y l : ℕ}

lemma stamp_eq (i j : ℕ) (hl : 0 < l) {p : Tag} (h : joint D.S l x p) :
    stamp D i j l x = weight D i j p := by
  have a : ∃ p, joint D.S l x p := ⟨p,h⟩
  rw [stamp,dite_eq_left a,unique (a.choose_spec.zero hl) (h.zero hl)]

lemma stamp_miss (i j : ℕ) (h : ¬ ∃ p, joint D.S l x p) :
    stamp D i j l x = 0 := by rw [stamp,dite_eq_right h]

lemma stamp_le (D : Test) (i j l x : ℕ) : |stamp D i j l x| ≤ 1 := by
  unfold stamp
  split
  · exact D.bd _ _ _
  · simp

lemma score_le (D : Test) (i j x : ℕ) : |score D i j x| ≤ 1 := stamp_le D i j 1 x
lemma score_eq (i j : ℕ) {p : Tag} (h : reads D.S x p) :
    score D i j x = weight D i j p := stamp_eq i j (by decide) (one.mpr h)
lemma score_miss (i j : ℕ) (h : ¬ ∃ p, reads D.S x p) :
    score D i j x = 0 :=
  stamp_miss i j (fun ⟨p,a⟩ => h ⟨p,one.mp a⟩)

lemma same_score (i j : ℕ) (h : same D.S x y) :
    score D i j x = score D i j y := by
  by_cases e : ∃ p, reads D.S x p
  · obtain ⟨p,hp⟩ := e
    rw [score_eq i j hp,score_eq i j ((h p).mp hp)]
  · rw [score_miss i j e,score_miss i j (show ¬ ∃ p, reads D.S y p from
      fun ⟨p,hp⟩ => e ⟨p,(h p).mpr hp⟩)]

lemma score_res (D : Test) (i j a b x : ℕ) (e : i % D.m = a % D.m) (f : j % D.m = b % D.m) :
    score D i j x = score D a b x := by
  by_cases h : ∃ p, reads D.S x p
  · obtain ⟨p,h⟩ := h
    rw [score_eq i j h,score_eq a b h,weight,weight,
      Nat.add_mod _ i,Nat.add_mod _ j,e,f,← Nat.add_mod,← Nat.add_mod]
  · rw [score_miss i j h,score_miss a b h]

lemma score_step (i j : ℕ) (nx : x ∉ D.S) :
    score D i j x = score D (i+1) (j+x % 2) (T x) := by
  by_cases h : ∃ p, reads D.S (T x) p
  · obtain ⟨p,h⟩ := h
    rw [score_eq i j ((forward nx p).mpr h),score_eq (i+1) (j+x % 2) h]
    simp only [weight,prior,show p.2.1+1+i = p.2.1+(i+1) by omega,
      show p.2.2+x % 2+j = p.2.2+(j+x % 2) by omega]
  · have a : ¬ ∃ p, reads D.S x p := fun ⟨_,hp⟩ => h (descend nx hp)
    rw [score_miss i j a,score_miss (i+1) (j+x % 2) h]

lemma mass_res (D : Test) (i j a b Y : ℕ) (e : i % D.m = a % D.m) (f : j % D.m = b % D.m) :
    mass D i j Y = mass D a b Y :=
  sum_congr rfl fun _ _ => score_res D i j a b _ e f

lemma mass_le (D : Test) (i j Y : ℕ) : |mass D i j Y| ≤ Y := by
  unfold mass
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s := range Y) (f := fun n => |score D i j (n+1)|)
    (g := fun _ => (1:ℝ)) fun n _ => score_le D i j (n+1))

lemma mass_diff (D : Test) (i j : ℕ) {U V : ℕ} (h : U ≤ V) :
    |mass D i j V - mass D i j U| ≤ (V:ℝ) - U := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [mass,mass,sum_range_add,add_sub_cancel_left,Nat.cast_add,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s := range k) (f := fun n => |score D i j (U+n+1)|)
    (g := fun _ => (1:ℝ)) fun n _ => score_le D i j (U+n+1))

end EntryTable
end

open Finset AnchorFusion
noncomputable section
namespace EntryTable

lemma agrees_period (h l x : ℕ) : agrees h l (x+2^h) ↔ agrees h l x := by
  have h0 (y : ℕ) : Q h (y+2^h) = Q h y ∧ U h (y+2^h) = U h y + 3^(Q h y) := by
    simpa only [mul_one] using label_shift h y 1
  have step (i : ℕ) : Q h (x+2^h+i) = Q h (x+i) ∧
      U h (x+2^h+i) = U h (x+i) + 3^(Q h (x+i)) := by
    rw [Nat.add_right_comm]
    exact h0 _
  constructor
  · rintro ⟨hu,hq⟩
    have he (i : ℕ) (hi : i < l) : Q h (x+i) = Q h x :=
      (step i).1.symm.trans ((hq i hi).trans (h0 x).1)
    refine ⟨fun i hi => ?_,he⟩
    have e := hu i hi
    rw [(step i).2,(h0 x).2,he i hi] at e
    exact Nat.add_right_cancel e
  · rintro ⟨hu,hq⟩
    exact ⟨fun i hi => by rw [(step i).2, (h0 x).2,hu i hi,hq i hi],
      fun i hi => by rw [(step i).1,(h0 x).1,hq i hi]⟩

def loss (h l x : ℕ) : ℕ := by
  classical
  exact if ¬ agrees h l x then 1 else 0

lemma period_window (h l x : ℕ) :
    ∑ i ∈ range (2^h), loss h l (x+i) = badBlock h l := by
  classical
  induction x with
  | zero =>
    simp only [Nat.zero_add,badBlock,count,card_filter,loss]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  | succ x ih =>
    let f := fun i => loss h l (x+i)
    have a := sum_range_succ' f (2^h)
    have b := sum_range_succ f (2^h)
    have e : f (2^h) = f 0 := by simp only [f,Nat.add_zero,loss,agrees_period]
    have eq : ∑ i ∈ range (2^h), f (i+1) = ∑ i ∈ range (2^h), f i := by omega
    rw [← ih,← eq]
    exact sum_congr rfl fun i _ => by rw [show x.succ + i = x+(i+1) by omega]

lemma whole_window (h l x k : ℕ) :
    ∑ i ∈ range (k*2^h), loss h l (x+i) = k * badBlock h l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,sum_range_add,ih]
    simp only [← Nat.add_assoc,period_window]

def losses (h l x n : ℕ) := ∑ i ∈ range n, loss h l (x+i)

lemma range_bound (h l x n : ℕ) (hn : 2^h ≤ n) :
    (losses h l x n : ℝ) * (2:ℝ)^h ≤ 2 * n * (badBlock h l:ℝ) := by
  have e := Nat.mod_add_div n (2^h)
  have u := Nat.mod_lt n (by positivity : 0 < 2^h)
  have b : n ≤ (n/2^h+1)*2^h := by rw [Nat.succ_mul,Nat.mul_comm _ (2^h)]; omega
  have a : losses h l x n ≤ (n/2^h+1)*badBlock h l := by
    rw [← whole_window h l x]
    exact sum_le_sum_of_subset_of_nonneg (range_mono b) fun _ _ _ => Nat.zero_le _
  have m : (n/2^h+1)*2^h ≤ 2*n := by rw [Nat.succ_mul,Nat.mul_comm _ (2^h)]; omega
  exact_mod_cast (Nat.mul_le_mul_right (2^h) a).trans (by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ m)


def stage (t h X : ℕ) := 0 < t ∧ t*4^h ≤ X
def cube (l : ℕ) := (1 + Real.log l)^3
def early (t h x : ℕ) : ℝ := if x ≤ t*2^h then 1 else 0
def fee (t h l x : ℕ) : ℝ := early t h x + loss h l x
def fees (t h l N : ℕ) := ∑ u ∈ range N, fee t h l (u+1)

lemma cube_ge {l : ℕ} (hl : 0 < l) : 1 ≤ cube l := by
  have p := Real.log_nonneg (show (1:ℝ) ≤ l by exact_mod_cast hl)
  exact one_le_pow₀ (by linarith : (1:ℝ) ≤ 1 + Real.log l)
lemma fee_nn (t h l x : ℕ) : 0 ≤ fee t h l x := by
  unfold fee early
  split <;> positivity

lemma valid {t h l x : ℕ} (e : fee t h l x < 1) : t*2^h < x ∧ agrees h l x := by
  classical
  unfold fee early loss at e
  split_ifs at e <;> norm_num at e;grind

lemma fees_mono (t h l : ℕ) {u v : ℕ} (e : u ≤ v) :
    fees t h l u ≤ fees t h l v :=
  sum_le_sum_of_subset_of_nonneg (range_mono e) fun _ _ _ => fee_nn _ _ _ _

lemma window (t h l a k : ℕ) :
    ∑ i ∈ range k, fee t h l (a+i+1) = fees t h l (a+k) - fees t h l a := by
  rw [fees,fees,sum_range_add,add_sub_cancel_left]

lemma prefix_fee (t h N : ℕ) :
    ∑ i ∈ range N, early t h (i+1) ≤ (t:ℝ)*2^h := by
  let K := t*2^h
  have e : ∑ i ∈ range K, early t h (i+1) = (t:ℝ)*2^h := by
    have b : ∑ i ∈ range K, early t h (i+1) = ∑ _i ∈ range K, (1:ℝ) :=
      sum_congr rfl fun i hi => ite_eq_left (show i+1 ≤ K from mem_range.mp hi)
    rw [b]
    simp [K]
  rw [← e]
  rcases le_total N K with a|a
  · exact sum_le_sum_of_subset_of_nonneg (range_mono a) fun _ _ _ => by
      unfold early;split <;> norm_num
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [sum_range_add]
    have u : ∑ i ∈ range k, early t h (K+i+1) = 0 :=
      sum_eq_zero fun i _ => ite_eq_right (show ¬ K+i+1 ≤ K by omega)
    rw [u,add_zero]

lemma stage.big {t h X : ℕ} (s : stage t h X) : 2^h ≤ X :=
  (Nat.pow_le_pow_left (by decide : 2 ≤ 4) h).trans
    ((Nat.le_mul_of_pos_left _ s.1).trans s.2)

lemma stage.short {t h X : ℕ} (s : stage t h X) :
    (t:ℝ)*2^h * Real.sqrt h ≤ X := by
  have b : Real.sqrt h ≤ (2:ℝ)^h := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have u : h ≤ (2^h)^2 := (Nat.lt_two_pow_self).le.trans (Nat.le_self_pow
      (by decide : 2 ≠ 0) (2^h))
    exact_mod_cast u
  calc
    _ ≤ (t:ℝ)*2^h*2^h := by gcongr
    _ = (t:ℝ)*4^h := by rw [mul_assoc,← mul_pow];norm_num
    _ ≤ _ := by exact_mod_cast s.2

def Covers (C : ℝ) := ∀ t h X l N : ℕ, stage t h X → 0 < l →
  fees t h l N * Real.sqrt h ≤ C * (X + (N:ℝ)) * cube l

theorem coverage : ∃ C : ℝ, 0 < C ∧ Covers C := by
  obtain ⟨D,hD,b⟩ := cubic_bound
  refine ⟨1+2*D,by positivity,fun t h X l N s hl => ?_⟩
  have q : (1:ℝ) ≤ cube l := cube_ge hl
  let n := X+N
  have u : 2^h ≤ n := s.big.trans (Nat.le_add_right X N)
  have e := range_bound h l 1 n u
  have v : (losses h l 1 n:ℝ) * Real.sqrt h ≤ 2*D*n*cube l := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^h by positivity)
    calc
      _ = (losses h l 1 n:ℝ) * 2^h * Real.sqrt h := by ring
      _ ≤ (2*n*badBlock h l:ℝ) * Real.sqrt h := by gcongr
      _ = 2*n*((badBlock h l:ℝ)*Real.sqrt h) := by ring
      _ ≤ 2*n*(D*2^h*cube l) :=
        mul_le_mul_of_nonneg_left (b h l hl) (by positivity)
      _ = _ := by ring
  have w : fees t h l n = (∑ i ∈ range n, early t h (i+1)) + (losses h l 1 n:ℝ) := by
    simp only [fees,fee,sum_add_distrib,losses,Nat.cast_sum,Nat.add_comm 1]
  have y : (X:ℝ) ≤ (n:ℝ) := by unfold n; simp
  calc
    _ ≤ fees t h l n * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (fees_mono t h l (Nat.le_add_left _ _)) (by positivity)
    _ ≤ (t:ℝ)*2^h*Real.sqrt h + 2*D*n*cube l := by
      rw [w,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (prefix_fee t h n) (by positivity)) v
    _ ≤ (n:ℝ)*cube l + 2*D*n*cube l := by
      have b := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) q
      linarith only [s.short,y,b]
    _ = _ := by unfold n;push_cast;ring

end EntryTable
end

open Finset AnchorFusion
noncomputable section
namespace EntryTable

variable {D : Test} {t h x u : ℕ}

lemma out (ht : D.S ⊆ Icc 1 t) (e : t < x) : x ∉ D.S :=
  fun a => e.not_ge (mem_Icc.mp (ht a)).2

lemma big (a : fee t h 2 x < 1) : t < x :=
  (Nat.le_mul_of_pos_right t (by positivity)).trans_lt (valid a).1

lemma edge (ht : D.S ⊆ Icc 1 t) (i j : ℕ) (e : fee t h 2 x < 1) :
    score D i j x = score D i j (x+1) :=
  same_score i j (synchronized ht (valid e).1 (valid e).2 (by decide))

lemma even_at (ht : D.S ⊆ Icc 1 t) (i j : ℕ) (a : t < 2*u+2) :
    score D i j (2*u+2) = score D (i+1) j (u+1) := by
  rw [score_step i j (out ht a),show (2*u+2) % 2 = 0 by omega,Nat.add_zero j,
    show T (2*u+2) = u+1 by unfold T;split <;> omega]

lemma prev (D : Test) (i : ℕ) : (i+D.m-1+1) % D.m = i % D.m := by
  have := D.mp
  rw [show i+D.m-1+1=i+D.m by omega,Nat.add_mod_right]

lemma center (ht : D.S ⊆ Icc 1 t) (i j : ℕ) (e : fee t h 2 (2*u+1) < 1) :
    score D i (j+1) (3*u+2) = score D i j (u+1) := by
  let r := i+D.m-1
  have a := big e
  have b := edge ht r j e
  rw [score_step r j (out ht a),show (2*u+1) % 2 = 1 by omega,
      show T (2*u+1) = 3*u+2 by unfold T;split <;> omega,
      even_at ht r j (by omega : t < 2*u+2),
      score_res D (r+1) (j+1) i (j+1) _ (prev D i) rfl,
      score_res D (r+1) j i j _ (prev D i) rfl] at b
  exact b

lemma cheap {a b P : ℝ} (pa : |a| ≤ 1) (pb : |b| ≤ 1)
    (nn : 0 ≤ P) (eq : P < 1 → a=b) : |a-b| ≤ 2*P := by
  rcases lt_or_ge P 1 with e|e
  · rw [eq e,sub_self,abs_zero];positivity
  · linarith only [pa,pb,e,abs_sub a b]

lemma cost_edge (ht : D.S ⊆ Icc 1 t) (i j h x : ℕ) :
    |score D i j x - score D i j (x+1)| ≤ 2*fee t h 2 x :=
  cheap (score_le _ _ _ _) (score_le _ _ _ _) (fee_nn _ _ _ _) (edge ht i j)

lemma cost2 (ht : D.S ⊆ Icc 1 t) (i j h u : ℕ) :
    |score D i j (2*u+1)+score D i j (2*u+2)-2*score D (i+1) j (u+1)| ≤
      2*(fee t h 2 (2*u+1)+fee t h 2 (2*u+2)) := by
  have a := score_le D (i+1) j (u+1)
  have b := cheap (score_le D i j (2*u+2)) a (fee_nn t h 2 (2*u+2))
    (fun e => even_at ht i j (big e))
  have c := cheap (score_le D i j (2*u+1)) a (fee_nn t h 2 (2*u+1))
    (fun e => (edge ht i j e).trans (even_at ht i j (by have := big e;omega)))
  rw [show ∀ a b d : ℝ, a+b-2*d = (a-d)+(b-d) from fun _ _ _ => by ring]
  exact (abs_add_le _ _).trans (by linarith only [b,c])

lemma cost3 (ht : D.S ⊆ Icc 1 t) (i j h u : ℕ) :
    |score D i (j+1) (3*u+1)+score D i (j+1) (3*u+2)+score D i (j+1) (3*u+3)-
      3*score D i j (u+1)| ≤
    6*(fee t h 2 (2*u+1)+fee t h 2 (2*u+2))+
    2*(fee t h 2 (3*u+1)+fee t h 2 (3*u+2)+fee t h 2 (3*u+3)) := by
  have b := cheap (score_le D i (j+1) (3*u+2)) (score_le D i j (u+1))
      (fee_nn t h 2 (2*u+1)) (center ht i j)
  have c := cost_edge ht i (j+1) h (3*u+1)
  have d := cost_edge ht i (j+1) h (3*u+2)
  rw [abs_sub_comm] at d
  rw [show ∀ a b c y : ℝ, a+b+c-3*y =
      (a-b)+(c-b)+3*(b-y) from fun _ _ _ _ => by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith only [b,c,d,fee_nn t h 2 (2*u+2),fee_nn t h 2 (3*u+3),
    abs_add_le (score D i (j+1) (3*u+1)-score D i (j+1) (3*u+2))
      (score D i (j+1) (3*u+3)-score D i (j+1) (3*u+2))]

lemma add_two (t h X : ℕ) :
    fees t h 2 (2*(X+1)) = fees t h 2 (2*X) + fee t h 2 (2*X+1) + fee t h 2 (2*X+2) := by
  unfold fees
  rw [Nat.mul_succ,sum_range_succ,sum_range_succ]

lemma add_three (t h X : ℕ) :
    fees t h 2 (3*(X+1)) = fees t h 2 (3*X) + fee t h 2 (3*X+1) +
      fee t h 2 (3*X+2) + fee t h 2 (3*X+3) := by
  unfold fees
  rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ]

lemma sum_two (ht : D.S ⊆ Icc 1 t) (i j h X : ℕ) :
    |mass D i j (2*X)-2*mass D (i+1) j X| ≤ 2*fees t h 2 (2*X) := by
  induction X with
  | zero => simp [mass,fees]
  | succ X ih =>
    have e := cost2 ht i j h X
    have u : mass D i j (2*(X+1)) =
        mass D i j (2*X)+score D i j (2*X+1)+score D i j (2*X+2) := by
      rw [Nat.mul_succ];simp only [mass,sum_range_succ]
    have v : mass D (i+1) j (X+1) = mass D (i+1) j X+score D (i+1) j (X+1) :=
      sum_range_succ _ _
    rw [u,v,add_two,show ∀ x y a b d : ℝ, x+a+b-2*(y+d) =
      (x-2*y)+(a+b-2*d) from fun _ _ _ _ _ => by ring]
    exact (abs_add_le _ _).trans (by linarith only [e,ih])

lemma sum_three (ht : D.S ⊆ Icc 1 t) (i j h X : ℕ) :
    |mass D i (j+1) (3*X)-3*mass D i j X| ≤
      6*fees t h 2 (2*X)+2*fees t h 2 (3*X) := by
  induction X with
  | zero => simp [mass,fees]
  | succ X ih =>
    have e := cost3 ht i j h X
    have u : mass D i (j+1) (3*(X+1)) =
        mass D i (j+1) (3*X)+score D i (j+1) (3*X+1)+
        score D i (j+1) (3*X+2)+score D i (j+1) (3*X+3) := by
      rw [Nat.mul_succ];simp only [mass,sum_range_succ]
    have v : mass D i j (X+1) = mass D i j X+score D i j (X+1) := sum_range_succ _ _
    rw [u,v,add_two,add_three,show ∀ x y a b c d : ℝ, x+a+b+c-3*(y+d) =
      (x-3*y)+(a+b+c-3*d) from fun _ _ _ _ _ _ => by ring]
    exact (abs_add_le _ _).trans (by linarith only [e,ih])

end EntryTable
end

open Finset AnchorFusion
noncomputable section
namespace EntryTable

def Costs (R : ℝ) := ∀ (D : Test) (t h X : ℕ), stage t h X → D.S ⊆ Icc 1 t →
  ∀ i j Y : ℕ,
    |mass D i j (2*Y)-2*mass D (i+1) j Y| * Real.sqrt h ≤ R*(X+(Y:ℝ)) ∧
    |mass D i (j+1) (3*Y)-3*mass D i j Y| * Real.sqrt h ≤ R*(X+(Y:ℝ))

theorem costs : ∃ R : ℝ, 0 < R ∧ Costs R := by
  obtain ⟨C,hC,f⟩ := coverage
  have p : 0 < cube 2 := zero_lt_one.trans_le (cube_ge (by decide))
  refine ⟨24*C*cube 2,by positivity,fun D t h X s ht i j Y => ?_⟩
  have u := f t h X 2 (2*Y) s (by decide)
  have v := f t h X 2 (3*Y) s (by decide)
  push_cast at u v
  have pX : 0 ≤ C * X * cube 2 := by positivity
  have pY : 0 ≤ C * Y * cube 2 := by positivity
  constructor
  · apply (mul_le_mul_of_nonneg_right (sum_two ht i j h Y) (Real.sqrt_nonneg _)).trans
    linarith only [u,pX,pY]
  · apply (mul_le_mul_of_nonneg_right (sum_three ht i j h Y) (Real.sqrt_nonneg _)).trans
    linarith only [u,v,pX,pY]

lemma stage.pos {t h X : ℕ} (s : stage t h X) : 0 < X :=
  lt_of_lt_of_le (by positivity) s.big

lemma normalize {A B R : ℝ} {d Y X h : ℕ} (hr : 0 < R) (hy : 0 < Y) (hd : 2 ≤ d)
    (xy : X ≤ Y) (e : |A-(d:ℝ)*B| * Real.sqrt h ≤ R*(X+(Y:ℝ))) :
    |A/((d*Y:ℕ):ℝ) - B/Y| * Real.sqrt h ≤ R := by
  have dp : 0 < d := by omega
  have x : (X:ℝ) ≤ Y := by exact_mod_cast xy
  have b : (2:ℝ) ≤ d := by exact_mod_cast hd
  rw [Nat.cast_mul,show A/((d:ℝ)*Y) - B/Y = (A-d*B)/(d*Y) by field_simp,
      abs_div,abs_of_pos (by positivity : 0 < (d:ℝ)*Y),div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ hr.le
  linarith only [x,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) Y)]

variable {R : ℝ} {D : Test} {t h X Y : ℕ}

lemma avg_two (hr : 0 < R) (c : Costs R) (s : stage t h X) (ht : D.S ⊆ Icc 1 t)
    (xy : X ≤ Y) (i j : ℕ) :
    |av D i j (2*Y) - av D (i+1) j Y| * Real.sqrt h ≤ R := by
  apply normalize (d := 2) hr (s.pos.trans_le xy) le_rfl xy
  simpa using (c D t h X s ht i j Y).1

lemma avg_three (hr : 0 < R) (c : Costs R) (s : stage t h X) (ht : D.S ⊆ Icc 1 t)
    (xy : X ≤ Y) (i j : ℕ) :
    |av D i (j+1) (3*Y) - av D i j Y| * Real.sqrt h ≤ R := by
  apply normalize (d := 3) hr (s.pos.trans_le xy) (by decide) xy
  simpa using (c D t h X s ht i j Y).2

lemma iterate_two (hr : 0 < R) (c : Costs R) (s : stage t h X) (ht : D.S ⊆ Icc 1 t)
    (xy : X ≤ Y) (i j a : ℕ) :
    |av D i j (2^a*Y) - av D (i+a) j Y| * Real.sqrt h ≤ a*R := by
  induction a generalizing i with
  | zero => simp
  | succ a ih =>
    have u := avg_two hr c s ht
      (xy.trans (Nat.le_mul_of_pos_left Y (show 0 < 2^a by positivity))) i j
    rw [pow_succ',mul_assoc,show i+(a+1)=i+1+a by omega]
    apply (mul_le_mul_of_nonneg_right (abs_sub_le _ (av D (i+1) j (2^a*Y)) _)
      (Real.sqrt_nonneg _)).trans
    push_cast
    linarith only [u,ih (i+1)]

lemma iterate_three (hr : 0 < R) (c : Costs R) (s : stage t h X) (ht : D.S ⊆ Icc 1 t)
    (xy : X ≤ Y) (i j b : ℕ) :
    |av D i (j+b) (3^b*Y) - av D i j Y| * Real.sqrt h ≤ b*R := by
  induction b with
  | zero => simp
  | succ b ih =>
    have u := avg_three hr c s ht
      (xy.trans (Nat.le_mul_of_pos_left Y (show 0 < 3^b by positivity))) i (j+b)
    rw [pow_succ',mul_assoc,← add_assoc]
    apply (mul_le_mul_of_nonneg_right (abs_sub_le _ (av D i (j+b) (3^b*Y)) _)
      (Real.sqrt_nonneg _)).trans
    push_cast
    linarith only [u,ih]

lemma av_le (D : Test) (i j Y : ℕ) : |av D i j Y| ≤ 1 := by
  by_cases hy : Y = 0
  · simp [av,hy]
  rw [av,abs_div,Nat.abs_cast]
  exact (div_le_one (by positivity : (0:ℝ) < Y)).mpr (mass_le D i j Y)

lemma av_change (D : Test) (i j : ℕ) (hx : 0 < X) (xy : X ≤ Y) :
    |av D i j Y - av D i j X| ≤ 2*(Real.log Y-Real.log X) := by
  have x : 0 < (X:ℝ) := by positivity
  have y : 0 < (Y:ℝ) := by exact_mod_cast hx.trans_le xy
  have a : (X:ℝ) ≤ Y := by exact_mod_cast xy
  have u := Real.log_le_sub_one_of_pos (div_pos x y)
  rw [Real.log_div x.ne' y.ne'] at u
  have e : av D i j Y - av D i j X =
      (mass D i j Y - mass D i j X)/Y - av D i j X*(1-(X:ℝ)/Y) := by
    unfold av
    field_simp
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have k : 0 ≤ 1-(X:ℝ)/Y := sub_nonneg.mpr ((div_le_one y).mpr a)
  rw [abs_div,abs_of_pos y,abs_mul,abs_of_nonneg k]
  have t1 : |mass D i j Y - mass D i j X|/(Y:ℝ) ≤ 1-(X:ℝ)/Y := by
    simpa only [sub_div,div_self y.ne'] using
      (div_le_div_of_nonneg_right (mass_diff D i j xy) y.le)
  linarith only [t1,u,mul_le_mul_of_nonneg_right (av_le D i j X) k]

lemma change_av (D : Test) (i j : ℕ) (hx : 0 < X) (hy : 0 < Y) :
    |av D i j Y - av D i j X| ≤ 2*|Real.log Y-Real.log X| := by
  rcases le_total X Y with e|e
  · exact (av_change D i j hx e).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  · rw [abs_sub_comm,abs_sub_comm (Real.log _)]
    exact (av_change D i j hy e).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end EntryTable
end

open Finset AnchorFusion
noncomputable section
namespace EntryTable

variable {D : Test} {t h l a x k : ℕ}

lemma uniform_stamp (hl : 0 < l) (e : ∀ i, i < l → same D.S x (x+i)) :
    stamp D 0 0 l x = score D 0 0 x := by
  by_cases b : ∃ p, reads D.S x p
  · obtain ⟨p,r⟩ := b
    have j : joint D.S l x p := fun i hi => (e i hi p).mp r
    rw [stamp_eq 0 0 hl j,score_eq 0 0 r]
  · have n : ¬ ∃ p, joint D.S l x p := fun ⟨p,u⟩ => b ⟨p,u.zero hl⟩
    rw [stamp_miss 0 0 n,score_miss 0 0 b]

def cell (D : Test) (a l : ℕ) :=
  (l:ℝ)*stamp D 0 0 l (a+1) - (mass D 0 0 (a+l)-mass D 0 0 a)

lemma cell_le (D : Test) (a l : ℕ) : |cell D a l| ≤ 2*l := by
  have e := mass_diff D 0 0 (Nat.le_add_right a l)
  push_cast at e
  unfold cell
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,Nat.abs_cast]
  linarith only [e,mul_le_mul_of_nonneg_left (stamp_le D 0 0 l (a+1))
    (Nat.cast_nonneg (α := ℝ) l)]

lemma cell_zero (hl : 0 < l) (e : ∀ i, i < l → same D.S (a+1) (a+1+i)) :
    cell D a l = 0 := by
  rw [cell,uniform_stamp hl e,mass,mass,sum_range_add,add_sub_cancel_left]
  have k : ∑ i ∈ range l, score D 0 0 (a+i+1) = ∑ _i ∈ range l, score D 0 0 (a+1) := by
    apply sum_congr rfl
    intro i hi
    rw [show a+i+1 = a+1+i by omega]
    exact (same_score 0 0 (e i (mem_range.mp hi))).symm
  rw [k,sum_const,card_range,nsmul_eq_mul,sub_self]

lemma next_cell (ht : D.S ⊆ Icc 1 t) (hl : 0 < l) (a h : ℕ) :
    |cell D (a+l) l| ≤ 2*(fees t h (2*l) (a+l)-fees t h (2*l) a) := by
  rw [← window]
  by_cases b : ∃ i, i < l ∧ fee t h (2*l) (a+i+1) < 1
  · obtain ⟨i,il,e⟩ := b
    obtain ⟨v,r⟩ := valid e
    have u : ∀ j, j < l → same D.S (a+i+1) (a+l+1+j) := by
      intro j jl
      rw [show a+l+1+j = a+i+1+(l-i+j) by omega]
      exact synchronized ht v r (by omega)
    have y : cell D (a+l) l = 0 := cell_zero hl
      (fun j hj p => ((u 0 hl p).symm.trans (u j hj p)))
    rw [y,abs_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => fee_nn _ _ _ _)
  · have u : ∑ _i ∈ range l, (1:ℝ) ≤ ∑ i ∈ range l, fee t h (2*l) (a+i+1) :=
      sum_le_sum fun i hi => le_of_not_gt fun e => b ⟨i,mem_range.mp hi,e⟩
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at u
    exact (cell_le D (a+l) l).trans (mul_le_mul_of_nonneg_left u (by norm_num))

def block (D : Test) (a l k : ℕ) :=
  (l:ℝ)*∑ j ∈ range k, stamp D 0 0 l (a+j*l+1)

def error (D : Test) (a l k : ℕ) :=
  block D a l k - (mass D 0 0 (a+k*l)-mass D 0 0 a)

lemma fees_nn (t h l N : ℕ) : 0 ≤ fees t h l N :=
  sum_nonneg fun _ _ => fee_nn _ _ _ _

lemma charge (ht : D.S ⊆ Icc 1 t) (hl : 0 < l) (a h k : ℕ) :
    |error D a l (k+1)| ≤ 2*l + 2*fees t h (2*l) (a+k*l) := by
  induction k with
  | zero =>
    have b : error D a l (0+1) = cell D a l := by simp [error,block,cell]
    rw [b]
    exact (cell_le D a l).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (fees_nn _ _ _ _)))
  | succ k ih =>
    have b : error D a l (k+1+1) = error D a l (k+1)+cell D (a+(k+1)*l) l := by
      unfold error block cell
      rw [sum_range_succ _ (k+1),Nat.succ_mul (k+1),← Nat.add_assoc a ((k+1)*l) l]
      ring
    rw [b]
    refine (abs_add_le _ _).trans ?_
    rw [Nat.succ_mul,← Nat.add_assoc a (k*l) l]
    linarith only [ih,next_cell ht hl (a+k*l) h]

lemma total_charge (ht : D.S ⊆ Icc 1 t) (hl : 0 < l) (a h k : ℕ) :
    |error D a l k| ≤ 2*l + 2*fees t h (2*l) (a+k*l) := by
  cases k with
  | zero =>
    simp only [error,block,range_zero,sum_empty,zero_mul,add_zero,sub_self,mul_zero,abs_zero]
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (fees_nn _ _ _ _))
  | succ k =>
    refine (charge ht hl a h k).trans ?_
    rw [Nat.succ_mul k l]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (fees_mono t h (2*l) (show a+k*l ≤ a+(k*l+l) by omega)) (by norm_num)) _

end EntryTable
end

open Finset AnchorFusion
noncomputable section
namespace EntryTable

def mark (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

def cnt (n : ℕ) (p : ℕ → Prop) : ℝ :=
  ((@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (range n)).card : ℝ)

lemma mark_yes {p : Prop} (h : p) : mark p = 1 := by rw [mark,ite_eq_left h]
lemma mark_no {p : Prop} (h : ¬ p) : mark p = 0 := by rw [mark,ite_eq_right h]
lemma cnt_mark (n : ℕ) (p : ℕ → Prop) : cnt n p = ∑ i ∈ range n, mark (p i) := by
  classical
  rw [cnt,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : p i
  · rw [ite_eq_left h,mark_yes h,Nat.cast_one]
  · rw [ite_eq_right h,mark_no h,Nat.cast_zero]

def visit (S : Finset ℕ) (x v : ℕ) := ∃ u w : ℕ, record S x v u w
def event (S : Finset ℕ) (m l a j v r s : ℕ) := ∃ u w : ℕ, u % m = r ∧ w % m = s ∧
    ∀ i : ℕ, i < l → record S (a+j*l+i+1) v u w

def F (S : Finset ℕ) (X v : ℕ) := cnt (2*X) (fun i => visit S (i+1) v)
def G (S : Finset ℕ) (m l a k v r s : ℕ) := cnt k (fun j => event S m l a j v r s)

lemma cell_iff (S : Finset ℕ) (m l a j v r s : ℕ) :
    event S m l a j v r s ↔ ∃ p, joint S l (a+j*l+1) p ∧
      v = p.1 ∧ r = p.2.1 % m ∧ s = p.2.2 % m := by
  constructor
  · rintro ⟨u,w,rfl,rfl,h⟩
    refine ⟨(v,u,w),?_,rfl,rfl,rfl⟩
    intro i hi
    rw [show a+j*l+1+i = a+j*l+i+1 by omega]
    exact h i hi
  · rintro ⟨p,h,rfl,rfl,rfl⟩
    refine ⟨p.2.1,p.2.2,rfl,rfl,fun i hi => ?_⟩
    rw [show a+j*l+i+1 = a+j*l+1+i by omega]
    exact h i hi

lemma stamp_sum (D : Test) {l : ℕ} (hl : 0 < l) (a j : ℕ) :
    (∑ v ∈ D.S, ∑ r ∈ range D.m, ∑ s ∈ range D.m,
      D.g v r s * mark (event D.S D.m l a j v r s)) = stamp D 0 0 l (a+j*l+1) := by
  by_cases b : ∃ p, joint D.S l (a+j*l+1) p
  · obtain ⟨p,b⟩ := b
    have e (v r s : ℕ) : event D.S D.m l a j v r s ↔
        v = p.1 ∧ r = p.2.1 % D.m ∧ s = p.2.2 % D.m := by
      rw [cell_iff]
      constructor
      · rintro ⟨q,u,f⟩
        rwa [unique (u.zero hl) (b.zero hl)] at f
      · exact fun f => ⟨p,b,f⟩
    rw [stamp_eq 0 0 hl b,weight,Nat.add_zero,Nat.add_zero]
    simp only [e,mark,mul_ite,mul_one,mul_zero,ite_and]
    simp [(b.zero hl).1,Nat.mod_lt _ D.mp]
  · rw [stamp_miss 0 0 b]
    refine sum_eq_zero fun v _ => sum_eq_zero fun r _ => sum_eq_zero fun s _ => ?_
    have e : ¬ event D.S D.m l a j v r s := by
      intro k
      obtain ⟨p,h,_⟩ := (cell_iff _ _ _ _ _ _ _ _).mp k
      exact b ⟨p,h⟩
    rw [mark_no e,mul_zero]

lemma table_sum (D : Test) {l : ℕ} (hl : 0 < l) (a k : ℕ) :
    (∑ v ∈ D.S, ∑ r ∈ range D.m, ∑ s ∈ range D.m,
      D.g v r s * (l*G D.S D.m l a k v r s)) = block D a l k := by
  unfold block G
  have e := sum_congr (rfl : range k = range k) (fun j _ => stamp_sum D hl a j)
  rw [← e,mul_sum]
  simp only [cnt_mark,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro v _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro r _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro s _
  exact sum_congr rfl fun j _ => by ring

lemma cycle_sum (m x : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range m, f ((x+i) % m) = ∑ i ∈ range m, f i := by
  induction x with
  | zero => exact sum_congr rfl fun i hi => by rw [Nat.zero_add,Nat.mod_eq_of_lt (mem_range.mp hi)]
  | succ x ih =>
    let g (i : ℕ) := f ((x+i) % m)
    have u := sum_range_succ g m
    have v := sum_range_succ' g m
    have z : g m = g 0 := by rw [show g m = f ((x+m) % m) by rfl,Nat.add_mod_right];rfl
    have e : ∑ i ∈ range m, g (i+1) = ∑ i ∈ range m, g i := by linarith only [u,v,z]
    rw [← ih]
    refine Eq.trans ?_ e
    exact sum_congr rfl fun i _ => by unfold g;rw [show x.succ+i=x+(i+1) by omega]

lemma score_sum (D : Test) (x : ℕ) :
    (∑ i ∈ range D.m, ∑ j ∈ range D.m, score D i j x) =
      ∑ v ∈ D.S, ∑ r ∈ range D.m, ∑ s ∈ range D.m, D.g v r s*mark (visit D.S x v) := by
  by_cases b : ∃ p, reads D.S x p
  · obtain ⟨p,b⟩ := b
    have h (v : ℕ) : visit D.S x v ↔ v = p.1 := by
      constructor
      · rintro ⟨u,w,c⟩
        exact congrArg Prod.fst (unique (p := (v,u,w)) c b)
      · rintro rfl
        exact ⟨p.2.1,p.2.2,b⟩
    have w (i : ℕ) :
        ∑ j ∈ range D.m, score D i j x =
        ∑ s ∈ range D.m, D.g p.1 ((p.2.1+i) % D.m) s := by
      simp only [score_eq i _ b,weight]
      exact cycle_sum _ _ _
    simp only [w]
    rw [sum_eq_single_of_mem p.1 b.1]
    · simp only [h,mark_yes,mul_one]
      exact cycle_sum D.m p.2.1 (fun r => ∑ s ∈ range D.m, D.g p.1 r s)
    · intro v _ hv
      simp only [mark_no (mt (h v).mp hv),mul_zero,sum_const_zero]
  · have w (v : ℕ) : ¬ visit D.S x v := fun ⟨u,z,e⟩ => b ⟨(v,u,z),e⟩
    simp only [score_miss _ _ b,mark_no (w _),mul_zero,sum_const_zero]

lemma mass_sum (D : Test) (X : ℕ) :
    (∑ v ∈ D.S, ∑ r ∈ range D.m, ∑ s ∈ range D.m, D.g v r s * F D.S X v) =
      ∑ i ∈ range D.m, ∑ j ∈ range D.m, mass D i j (2*X) := by
  unfold mass F
  simp only [cnt_mark,mul_sum]
  have shift (m n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
      (∑ r ∈ range m, ∑ s ∈ range m, ∑ x ∈ range n, f r s x) =
        ∑ x ∈ range n, ∑ r ∈ range m, ∑ s ∈ range m, f r s x := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  simp only [shift]
  conv_lhs => rw [sum_comm]
  exact sum_congr rfl fun x _ => (score_sum D (x+1)).symm

end EntryTable
end
