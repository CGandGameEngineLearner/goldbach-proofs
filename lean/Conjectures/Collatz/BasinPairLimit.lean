import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset
noncomputable section
namespace BasinPair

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

end BasinPair
end

open Finset
noncomputable section
namespace BasinPair

def A (t X m r s : ℕ) := cnt X fun i => inCell t m r s (i+1)
def F (t X : ℕ) : ℝ := cnt X fun i => basin t (i+1)
def pair (t x y : ℕ) := basin t x ∧ basin t y ∧ meet x y
def row (t x X : ℕ) : ℝ := cnt X fun j => pair t x (j+1)
def E (t X : ℕ) : ℝ := ∑ i ∈ range X, row t (i+1) X
def label (t m r y : ℕ) := ∃ u, first y t u ∧ u % m=r % m

lemma yes {p : Prop} (h : p) : tag p = 1 := by unfold tag;exact ite_eq_left h
lemma no {p : Prop} (h : ¬p) : tag p = 0 := by unfold tag;exact ite_eq_right h

lemma tag_sum (m t r y : ℕ) (hm : 0 < m) :
    ∑ s ∈ range m, tag (inCell t m r s y) = tag (label t m r y) := by
  by_cases e : label t m r y
  · rw [yes e]
    obtain ⟨u,h,f⟩ := e
    rw [sum_eq_single_of_mem (q u y % m) (mem_range.mpr (Nat.mod_lt _ hm))]
    · exact yes ⟨u,h,f,by rw [Nat.mod_mod]⟩
    · intro s hs he
      apply no
      rintro ⟨v,hv,_,e⟩
      rw [uniq hv h,Nat.mod_eq_of_lt (mem_range.mp hs)] at e
      exact he e.symm
  · rw [no e]
    apply sum_eq_zero
    intro s _
    exact no fun ⟨v,h,a,_⟩ => e ⟨v,h,a⟩

lemma marginal (t X m r : ℕ) (hm : 0 < m) :
    ∑ s ∈ range m, (A t X m r s : ℝ) = (cnt X (fun j => label t m r (j+1)):ℝ) := by
  simp only [A,sum_tag]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => tag_sum _ _ _ _ hm

lemma nest (X : ℕ) {p q : ℕ → Prop} (h : ∀ i, p i → q i) : (cnt X p : ℝ) ≤ cnt X q := by
  simp only [sum_tag]
  refine sum_le_sum fun i _ => ?_
  by_cases u : p i
  · rw [yes u,yes (h i u)]
  · rw [no u];exact (tag_bounds _).1

theorem row_cmp {t p x m r : ℕ} (hp : per t p) (hm : 0 < m)
    (h : p ≠ 0 → m=p) (hr : first x t r) (X : ℕ) :
    row t x X ≤ ∑ s ∈ range m, (A t X m r s : ℝ) ∧
    (p ≠ 0 → (∑ s ∈ range m, (A t X m r s : ℝ)) ≤ row t x X) := by
  rw [marginal _ _ _ _ hm]
  constructor
  · apply nest
    rintro j ⟨_,hy,hw⟩
    obtain ⟨v,hv⟩ := least_visit hy
    have z := (residues hr.1 hv.1 hp).mp hw
    refine ⟨v,hv,?_⟩
    by_cases u : p = 0
    · rw [u,Nat.mod_zero,Nat.mod_zero] at z
      rw [z]
    · rw [h u,z]
  · intro u
    apply nest
    rintro j ⟨v,hv,e⟩
    rw [h u] at e
    exact ⟨⟨r,hr.1⟩,⟨v,hv.1⟩,(residues hr.1 hv.1 hp).mpr e.symm⟩

lemma row_error {t X m : ℕ} {z : ℝ} (hm : 0 < m)
    (h : ∀ r s, |(m:ℝ)^2 * A t X m r s - F t X| ≤ z) (r : ℕ) :
    |(m:ℝ) * (∑ s ∈ range m, (A t X m r s : ℝ)) - F t X| ≤ z := by
  have e : |∑ s ∈ range m, ((m:ℝ)^2 * A t X m r s - F t X)| ≤ ∑ _s ∈ range m, z :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => h r s)
  rw [sum_sub_distrib,← mul_sum, sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
    sq,mul_assoc,← mul_sub,abs_mul,abs_of_pos (Nat.cast_pos.mpr hm)] at e
  exact le_of_mul_le_mul_left e (Nat.cast_pos.mpr hm)

end BasinPair
end

open Finset
noncomputable section
namespace BasinPair

theorem tables {t p m X : ℕ} {z : ℝ} (hp : per t p) (hm : 0 < m)
    (h : p ≠ 0 → m=p) (hc : ∀ r s, |(m:ℝ)^2 * A t X m r s - F t X| ≤ z) :
    (m:ℝ)*E t X ≤ F t X * (F t X + z) ∧
    (p ≠ 0 → F t X * (F t X - z) ≤ (m:ℝ)*E t X) := by
  have one (x : ℕ) : (m:ℝ) * row t x X ≤ tag (basin t x) * (F t X + z) ∧
      (p ≠ 0 → tag (basin t x) * (F t X - z) ≤ (m:ℝ) * row t x X) := by
    by_cases hx : basin t x
    · obtain ⟨r,hr⟩ := least_visit hx
      have a := row_cmp hp hm h hr X
      have b := abs_le.mp (row_error hm hc r)
      have hm0 : (0:ℝ) ≤ m := by positivity
      rw [yes hx,one_mul,one_mul]
      constructor
      · exact (mul_le_mul_of_nonneg_left a.1 hm0).trans (by linarith only [b.2])
      · intro u
        exact le_trans (by linarith only [b.1]) (mul_le_mul_of_nonneg_left (a.2 u) hm0)
    · have rz : row t x X = 0 := by
        rw [row,sum_tag]
        exact sum_eq_zero fun _ _ => no fun a => hx a.1
      simp [rz,no hx]
  have fv : F t X = ∑ i ∈ range X, tag (basin t (i+1)) := sum_tag _ _
  unfold E
  rw [mul_sum]
  constructor
  · conv_rhs => lhs;rw [fv]
    rw [sum_mul]
    exact sum_le_sum fun i _ => (one (i+1)).1
  · intro u
    conv_lhs => lhs;rw [fv]
    rw [sum_mul]
    exact sum_le_sum fun i _ => (one (i+1)).2 u

theorem normalized {p m : ℕ} {b f z ε : ℝ} (hm : 0 < m)
    (h : p ≠ 0 → m=p) (hb : 0 ≤ b) (hf : 0 < f)
    (he : 0 < ε) (hz : z ≤ f) (hz' : z ≤ ε*f)
    (h0 : p = 0 → 2 ≤ ε*m)
    (hc : (m:ℝ)*b ≤ f * (f + z) ∧ (p ≠ 0 → f * (f - z) ≤ (m:ℝ)*b)) :
    |b / f^2 - (if p = 0 then 0 else (1:ℝ) / p)| ≤ ε := by
  have mm : (0:ℝ) < m := Nat.cast_pos.mpr hm
  by_cases u : p = 0
  · rw [ite_eq_left u,sub_zero,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity : 0 < f^2)]
    apply le_of_mul_le_mul_left _ mm
    calc
      _ ≤ f*(f+z) := hc.1
      _ ≤ f*(f+f) := by gcongr
      _ = 2 * f^2 := by ring
      _ ≤ (ε*m)*f^2 := by gcongr; exact h0 u
      _ = _ := by ring
  · rw [ite_eq_right u,← h u,abs_le]
    have he1 : ε*f*f ≤ ε*m*f^2 := by
      rw [show ε*m*f^2 = ε*f*f*m by ring]
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm)
    have hs := (mul_le_mul_of_nonneg_left hz' hf.le)
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity : 0 < f^2)]
      apply le_of_mul_le_mul_left _ mm
      rw [← mul_assoc,mul_add,mul_one_div_cancel mm.ne']
      linarith only [hc.2 u,hs,he1]
    · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < f^2)]
      apply le_of_mul_le_mul_left _ mm
      rw [← mul_assoc,mul_add,mul_one_div_cancel mm.ne']
      linarith only [hc.1,hs,he1]

end BasinPair
end

open Finset
noncomputable section
namespace BasinPair

theorem result (dist : ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ t X r s : ℕ,
    0 < t → K * t ≤ X → |(m : ℝ) ^ 2 * (A t X m r s : ℝ) - F t X| ≤ ε * X)
    (t p : ℕ) (ht : 0 < t) (hp : per t p)
    (density : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → c * X ≤ F t X)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → |E t X / (F t X) ^ 2 - (if p = 0 then 0 else (1 : ℝ) / p)| ≤ ε := by
  obtain ⟨c,hc,N,hN⟩ := density
  obtain ⟨a,ha⟩ := exists_nat_gt (2/ε)
  have h₁ : 2 ≤ ε*(a:ℝ) := by rw [mul_comm];exact (div_lt_iff₀ he).mp ha |>.le
  have mh : ∃ m : ℕ, 0 < m ∧ (p ≠ 0 → m=p) ∧ (p = 0 → 2 ≤ ε*(m:ℝ)) := by
    by_cases u : p = 0
    · exact ⟨a,Nat.cast_pos.mp (lt_trans (by positivity : 0 < 2/ε) ha),fun v => (v u).elim,fun _ => h₁⟩
    · exact ⟨p,Nat.pos_of_ne_zero u,fun _ => rfl,fun v => (u v).elim⟩
  obtain ⟨m,hm,h,h₀⟩ := mh
  obtain ⟨K,hK⟩ := dist m hm (min c (ε*c)) (by positivity)
  refine ⟨N+K*t+1,fun X hX => ?_⟩
  have hx : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hv := hN X (by omega)
  have hh := tables hp hm h (fun r s => hK t X r s ht (by omega))
  refine normalized hm h ?_ (lt_of_lt_of_le (by positivity) hv) he ?_ ?_ h₀ hh
  · unfold E row
    positivity
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le).trans hv
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hv he.le)

end BasinPair
end

theorem Conjectures.Collatz.BasinPairLimit : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h x => ∑ i ∈ Finset.range h, (Tn i x % 2); let fstHit : ℕ → ℕ → ℕ → Prop := fun x t k => Tn k x = t ∧ ∀ j : ℕ, j < k → Tn j x ≠ t; let A : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun t X m r s => cnt X (fun i => ∃ k : ℕ, fstHit (i + 1) t k ∧ k % m = r % m ∧ q k (i + 1) % m = s % m); let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let E : ℕ → ℕ → ℝ := fun t X => ∑ i ∈ Finset.range X, (cnt X (fun j => R (i + 1) t ∧ R (j + 1) t ∧ ∃ k : ℕ, Tn k (i + 1) = Tn k (j + 1)) : ℝ); let ret : ℕ → ℕ → Prop := fun t p => 0 < p ∧ ∃ a : ℕ, Tn (a + p) t = Tn a t; let per : ℕ → ℕ → Prop := fun t p => (p = 0 ∧ ∀ d : ℕ, ¬ ret t d) ∨ (ret t p ∧ ∀ d : ℕ, d < p → ¬ ret t d); (∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ t X r s : ℕ, 0 < t → K * t ≤ X → |(m : ℝ) ^ 2 * (A t X m r s : ℝ) - F t X| ≤ ε * X) → ∀ t p : ℕ, 0 < t → per t p → (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → c * X ≤ F t X) → (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → |E t X / (F t X) ^ 2 - (if p = 0 then 0 else (1 : ℝ) / p)| ≤ ε))) := by
  classical
  intro T Tn cnt q fstHit A R F E ret per
  exact BasinPair.result
