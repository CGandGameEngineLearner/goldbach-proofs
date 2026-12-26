import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset
noncomputable section
namespace SameClocks

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def atT (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
def q (h x : ℕ) := ∑ i ∈ range h, atT i x % 2
def first (x t k : ℕ) := atT k x = t ∧ ∀ j : ℕ, j < k → atT j x ≠ t
def inCell (t m r s x : ℕ) :=
  ∃ k : ℕ, first x t k ∧ k % m = r % m ∧ q k x % m = s % m
def tag (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0
def mark (t m r s x : ℕ) := tag (inCell t m r s x)
def bad (h x : ℕ) := tag (atT h x ≠ atT h (x+1) ∨ q h x ≠ q h (x+1))
def init (t h x : ℕ) := tag (x ≤ t*2^h)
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

def basin (t x : ℕ) := ∃ k : ℕ, atT k x = t
def meet (x y : ℕ) := ∃ k, atT k x = atT k y
def ret (t p : ℕ) := 0 < p ∧ ∃ a : ℕ, atT (a+p) t = atT a t
def per (t p : ℕ) := (p = 0 ∧ ∀ d, ¬ret t d) ∨ (ret t p ∧ ∀ d < p, ¬ret t d)

lemma least_visit {x t : ℕ} (h : basin t x) : ∃ k, first x t k := by
  classical
  unfold basin at h
  exact ⟨Nat.find h, Nat.find_spec h,fun j h' => Nat.find_min h h'⟩

lemma uniq {k u t x : ℕ} (a : first x t k) (b : first x t u) : k=u := by
  exact le_antisymm (le_of_not_gt fun e => a.2 _ e b.1) (le_of_not_gt fun e => b.2 _ e a.1)

lemma meet_eq {x y k l t : ℕ} (a : atT k x = t) (b : atT l y = t) :
    meet x y ↔ ∃ i, atT (i+k) t = atT (i+l) t := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    have u := congrArg (atT (k+l)) hi
    rw [← after,← after,show i+(k+l)=k+(i+l) by omega,after (i+l) k x,a,
      show k+(i+l)=l+(i+k) by omega,after (i+k) l y,b] at u
    exact u.symm
  · rintro ⟨i,hi⟩
    refine ⟨k+(i+l),?_⟩
    rw [after (i+l) k x,a,show k+(i+l)=l+(i+k) by omega,after (i+k) l y,b]
    exact hi.symm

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

lemma residues {t p x y k l : ℕ} (a : atT k x = t) (b : atT l y = t) (u : per t p) :
    meet x y ↔ k % p=l % p := by
  rw [meet_eq a b]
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

def A (t X m r s : ℕ) := cnt X fun i => inCell t m r s (i+1)
def F (t X : ℕ) : ℝ := cnt X fun i => basin t (i+1)
lemma q_add (h j x : ℕ) : q (h+j) x = q h x + q j (atT h x) := by
  unfold q
  rw [sum_range_add]
  simp only [after]

lemma yes {p : Prop} (h : p) : tag p = 1 := by unfold tag;exact ite_eq_left h
lemma no {p : Prop} (h : ¬p) : tag p = 0 := by unfold tag;exact ite_eq_right h

def strong (x y : ℕ) := ∃ k, atT k x = atT k y ∧ q k x = q k y


lemma choose_period (t : ℕ) : ∃ p b, per t p ∧ atT (b+p) t = atT b t := by
  classical
  by_cases e : ∃ p, ret t p
  · obtain ⟨b,hb⟩ := (Nat.find_spec e).2
    exact ⟨Nat.find e,b,Or.inr ⟨Nat.find_spec e,fun _ h => Nat.find_min e h⟩,hb⟩
  · exact ⟨0,0, Or.inl ⟨rfl,fun d h => e ⟨d,h⟩⟩,rfl⟩

lemma q_circle {t p b : ℕ} (hb : atT (b+p) t = atT b t) (n k : ℕ) :
    q (p*n+(b+k)) t = q p (atT b t) * n + q (b+k) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := congrArg (q (p*n+k)) hb
    rw [Nat.mul_succ,show p*n+p+(b+k)=(b+p)+(p*n+k) by omega,
      q_add (b+p),e,q_add b p]
    rw [show p*n+(b+k)=b+(p*n+k) by omega,q_add b (p*n+k)] at ih
    rw [Nat.mul_succ]
    omega

lemma offset {t p b x y u v : ℕ} (hp : per t p)
    (hb : atT (b+p) t = atT b t) (hx : first x t u) (hy : first y t v)
    (s : strong x y) (h : u ≤ v) :
    ∃ n, v=u+p*n ∧ q v y = q u x + q p (atT b t)*n := by
  obtain ⟨k,hk,hq⟩ := s
  have e := (residues hx.1 hy.1 hp).mp ⟨k,hk⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have md : d % p = 0 := by
    have hh : u+d ≡ u+0 [MOD p] := e.symm
    have a : d % p = 0 % p := Nat.ModEq.add_left_cancel' u hh
    exact a.trans (Nat.zero_mod _)
  obtain ⟨n,rfl⟩ := Nat.dvd_of_mod_eq_zero md
  refine ⟨n,rfl,?_⟩
  have w : q (u+(p*n+(b+k))) x = q (u+p*n+(b+k)) y := by
    rw [show u+(p*n+(b+k))=k+(u+p*n+b) by omega,
      show u+p*n+(b+k)=k+(u+p*n+b) by omega,q_add k,q_add k,hk,hq]
  rw [q_add u,q_add (u+p*n),hx.1,hy.1,q_circle hb] at w
  omega

end SameClocks
end

open Finset
noncomputable section
namespace SameClocks

lemma reduce (a c n m : ℕ) : a+c*n ≡ a+c*(n % m) [MOD m] := by
  have e : n ≡ n % m [MOD m] := (Nat.mod_mod n m).symm
  exact (e.mul_left _).add_left _

lemma backwards (a c n m : ℕ) (hm : 0 < m) :
    a ≡ a+c*n + c*((m-n % m) % m) [MOD m] := by
  have e : n+(m-n % m) ≡ 0 [MOD m] := by
    have n' : n ≡ n % m [MOD m] := (Nat.mod_mod _ _).symm
    apply (n'.add_right (m-n % m)).trans
    rw [Nat.add_sub_of_le (Nat.mod_lt n hm).le]
    change m % m = 0 % m
    simp
  have r := (e.mul_left c).add_left a
  rw [Nat.mul_zero,Nat.add_zero,Nat.mul_add,← Nat.add_assoc] at r
  exact r.symm.trans (reduce _ _ _ _)

theorem cover {p b t x y u v m : ℕ} (hm : 0 < m) (hp : per t p)
    (hb : atT (b+p) t = atT b t) (hx : first x t u) (hy : first y t v)
    (s : strong x y) :
    ∃ n ∈ range m, inCell t m (u+p*n) (q u x + q p (atT b t)*n) y := by
  rcases le_total u v with e|e
  · obtain ⟨n,r,w⟩ := offset hp hb hx hy s e
    exact ⟨n % m,mem_range.mpr (Nat.mod_lt n hm),v,hy,
      by rw [r];exact reduce _ _ _ _, by rw [w];exact reduce _ _ _ _⟩
  · have s' : strong y x := by
      obtain ⟨k,h,h'⟩ := s
      exact ⟨k,h.symm,h'.symm⟩
    obtain ⟨n,r,w⟩ := offset hp hb hy hx s' e
    refine ⟨(m-n % m) % m,mem_range.mpr (Nat.mod_lt _ hm),v,hy,?_,?_⟩
    · rw [r];exact backwards _ _ _ _ hm
    · rw [w];exact backwards _ _ _ _ hm

def pair (t x y : ℕ) := basin t x ∧ basin t y ∧ strong x y
def row (t x X : ℕ) : ℝ := cnt X fun j => pair t x (j+1)
def G (t X : ℕ) := ∑ i ∈ range X, row t (i+1) X

lemma small_row {t X x m : ℕ} (hm : 0 < m) (hx : basin t x) :
    ∃ r s : ℕ → ℕ, row t x X ≤ ∑ n ∈ range m, (A t X m (r n) (s n) : ℝ) := by
  obtain ⟨u,hu⟩ := least_visit hx
  obtain ⟨p,b,hp,hb⟩ := choose_period t
  refine ⟨fun n => u+p*n,fun n => q u x + q p (atT b t)*n,?_⟩
  simp only [row,A,sum_tag]
  rw [sum_comm (s:=range m)]
  refine sum_le_sum fun j _ => ?_
  by_cases e : pair t x (j+1)
  · obtain ⟨v,hv⟩ := least_visit e.2.1
    obtain ⟨n,hn,h⟩ := cover hm hp hb hu hv e.2.2
    rw [yes e]
    exact (yes h).symm.le.trans (single_le_sum (fun a _ => (tag_bounds _).1) hn)
  · rw [no e]
    exact sum_nonneg fun _ _ => (tag_bounds _).1

theorem estimate {t X m : ℕ} (hm : 0 < m)
    (eq : ∀ r s, (m:ℝ)^2 * A t X m r s ≤ 2 * F t X) :
    (m : ℝ) * G t X ≤ F t X * (2 * F t X) := by
  have one (x : ℕ) : (m : ℝ) * row t x X ≤ tag (basin t x) * (2 * F t X) := by
    by_cases hx : basin t x
    · rw [yes hx,one_mul]
      obtain ⟨r,s,e⟩ := small_row (X:=X) hm hx
      have q₁ : ∑ n ∈ range m, ((m : ℝ)^2 * A t X m (r n) (s n)) ≤
          ∑ _n ∈ range m, 2 * F t X := sum_le_sum fun _ _ => eq _ _
      rw [← mul_sum,sum_const,card_range,nsmul_eq_mul,sq,mul_assoc] at q₁
      exact (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ m)).trans
        (le_of_mul_le_mul_left q₁ (Nat.cast_pos.mpr hm))
    · have zero : row t x X = 0 := by
        rw [row,sum_tag]
        exact sum_eq_zero fun _ _ => no fun a => hx a.1
      simp [no hx,zero]
  have v : F t X = ∑ i ∈ range X, tag (basin t (i+1)) := sum_tag _ _
  conv_rhs => lhs;rw [v]
  rw [G,mul_sum,sum_mul]
  exact sum_le_sum fun i _ => one _

end SameClocks
end

theorem Conjectures.Collatz.BasinStrongPairs : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h x => ∑ i ∈ Finset.range h, (Tn i x % 2); let fstHit : ℕ → ℕ → ℕ → Prop := fun x t k => Tn k x = t ∧ ∀ j : ℕ, j < k → Tn j x ≠ t; let A : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun t X m r s => cnt X (fun i => ∃ k : ℕ, fstHit (i + 1) t k ∧ k % m = r % m ∧ q k (i + 1) % m = s % m); let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let G : ℕ → ℕ → ℝ := fun t X => ∑ i ∈ Finset.range X, (cnt X (fun j => R (i + 1) t ∧ R (j + 1) t ∧ ∃ k : ℕ, Tn k (i + 1) = Tn k (j + 1) ∧ q k (i + 1) = q k (j + 1)) : ℝ); (∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ t X r s : ℕ, 0 < t → K * t ≤ X → |(m : ℝ) ^ 2 * (A t X m r s : ℝ) - F t X| ≤ ε * X) → ∀ t : ℕ, 0 < t → (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → c * X ≤ F t X) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → G t X ≤ ε * (F t X) ^ 2)) := by
  classical
  intro T Tn cnt q fstHit A R F G h t ht density ε he
  obtain ⟨c,hc,N,hN⟩ := density
  obtain ⟨m,ha⟩ := exists_nat_gt (2/ε)
  have hm : 0 < m := Nat.cast_pos.mp (lt_trans (by positivity : 0 < 2/ε) ha)
  have h₁ : 2 ≤ ε*(m:ℝ) := by rw [mul_comm];exact (div_lt_iff₀ he).mp ha |>.le
  obtain ⟨K,hK⟩ := h m hm c hc
  refine ⟨N+K*t,fun X hX => ?_⟩
  have hf := hN X (by omega)
  have hc' : ∀ r s : ℕ, (m:ℝ)^2 * A t X m r s ≤ 2 * F t X := by
    intro r s
    have d := (abs_le.mp (hK t X r s ht (by omega))).2
    linarith only [hf,d]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  calc
    _ ≤ F t X * (2 * F t X) := SameClocks.estimate hm hc'
    _ = 2 * (F t X)^2 := by ring
    _ ≤ (ε*m) * (F t X)^2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
    _ = _ := by ring
