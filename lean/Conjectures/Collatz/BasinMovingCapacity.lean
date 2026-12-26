import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset
noncomputable section
namespace Capacity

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
def pair (t x y : ℕ) := basin t x ∧ basin t y ∧ meet x y
def row (t x X : ℕ) : ℝ := cnt X fun j => pair t x (j+1)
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


def joins (x y : ℕ) := ∃ i j, atT i x = atT j y
def U (x X : ℕ) : ℝ := cnt X fun i => meet x (i+1)
def W (x X : ℕ) : ℝ := cnt X fun i => joins x (i+1)
def B (t X k : ℕ) (D : Finset ℕ) : ℝ :=
  cnt X fun i => basin t (i+1) ∧ atT k (i+1) ∈ D
def L (t X p b : ℕ) := (if p = 0 then 0 else min 1 ((b:ℝ)/p)) * F t X
def mass (t X k d : ℕ) : ℝ :=
  cnt X fun j => basin t (j+1) ∧ atT k (j+1) = d

lemma fnn (t X : ℕ) : 0 ≤ F t X := Nat.cast_nonneg _
lemma mass_nn (t X k d : ℕ) : 0 ≤ mass t X k d := Nat.cast_nonneg _
lemma w_le (x X : ℕ) : W x X ≤ (X : ℝ) := by
  rw [W,sum_tag]
  exact (sum_le_sum (fun _ _ => (tag_bounds _).2)).trans (by simp)
lemma b_le (t X k : ℕ) (D : Finset ℕ) : B t X k D ≤ F t X :=
  nest X fun _ h => h.1

end Capacity
end

open Finset
noncomputable section
namespace Capacity

lemma top (f : ℕ → ℝ) (b : ℕ) (hb : 0 < b) (S : Finset ℕ) (h : b ≤ S.card) :
    ∃ D : Finset ℕ, D.card ≤ b ∧ (b : ℝ) * (∑ i ∈ S, f i) ≤ S.card * ∑ i ∈ D, f i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_or_lt_of_le h with e|e
    · exact ⟨S,e.ge,by rw [e]⟩
    obtain ⟨a,ha,hle⟩ := exists_min_image S f (card_pos.mp (lt_trans hb e))
    have c : (S.erase a).card+1 = S.card := card_erase_add_one ha
    obtain ⟨D,hD,w⟩ := ih (S.erase a) (erase_ssubset ha) (by omega)
    refine ⟨D,hD,?_⟩
    have cp : (0:ℝ) < (S.erase a).card := Nat.cast_pos.mpr (by omega)
    have equiv : ((S.erase a).card:ℝ) = (S.card:ℝ) - 1 :=
      eq_sub_of_add_eq (by exact_mod_cast c)
    have m : (S.card:ℝ)*f a ≤ ∑ i ∈ S, f i := by
      simpa using sum_le_sum hle
    have v : (∑ i ∈ S.erase a, f i) = (∑ i ∈ S, f i) - f a := by
      exact eq_sub_of_add_eq (sum_erase_add _ _ ha)
    rw [v,equiv] at w
    apply le_of_mul_le_mul_left _ cp
    rw [equiv]
    have u := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg S.card)
    have z := mul_le_mul_of_nonneg_left m (Nat.cast_nonneg b)
    linarith only [u,z]

theorem breakdown (t X k : ℕ) (D : Finset ℕ) : B t X k D = ∑ d ∈ D, mass t X k d := by
  simp only [B,mass,sum_tag]
  rw [sum_comm (s:=D)]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : basin t (i+1) ∧ atT k (i+1) ∈ D
  · rw [yes h,sum_eq_single_of_mem _ h.2]
    · exact (yes ⟨h.1,rfl⟩).symm
    · intro y _ hy;exact no fun e => hy e.2.symm
  · rw [no h]
    symm
    exact sum_eq_zero fun d hd => no fun u => h ⟨u.1, u.2.symm ▸ hd⟩

lemma attain {t X k p b : ℕ} (hp : 0 < p) (hb : 0 < b) {S : Finset ℕ}
    (hs : S.card ≤ p) (h : F t X ≤ B t X k S) :
    ∃ D : Finset ℕ, D.card ≤ b ∧ L t X p b ≤ B t X k D := by
  rw [L,ite_eq_right hp.ne']
  rcases le_or_gt S.card b with e|e
  · exact ⟨S,e, (mul_le_of_le_one_left (fnn _ _) (min_le_left _ _)).trans h⟩
  obtain ⟨D,hD,z⟩ := top (mass t X k) b hb S e.le
  rw [← breakdown,← breakdown] at z
  refine ⟨D,hD,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (fnn _ _))
  rw [div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr hp), mul_comm (B _ _ _ D)]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b)).trans (z.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by unfold B; positivity)))

end Capacity
end

open Finset
noncomputable section
namespace Capacity

lemma max_first (t X : ℕ) :
    ∃ K : ℕ, ∀ i < X, basin t (i+1) → ∃ u ≤ K, atT u (i+1) = t := by
  induction X with
  | zero => exact ⟨0,by simp⟩
  | succ X ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases e : basin t (X+1)
    · obtain ⟨k,hk⟩ := e
      refine ⟨K+k,fun i hi a => ?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with c|c
      · exact ⟨k,by omega,by rw [c,hk]⟩
      obtain ⟨u,hu,e⟩ := hK i c a
      exact ⟨u,by omega,e⟩
    · refine ⟨K,fun i hi a => ?_⟩
      have w : i ≠ X := fun r => e (r ▸ a)
      exact hK i (by omega) a

lemma lower (t X p b : ℕ) (hp : per t p) (hb : 0 < b) :
    ∃ (k : ℕ) (D : Finset ℕ), D.card ≤ b ∧ L t X p b ≤ B t X k D := by
  by_cases z : p = 0
  · exact ⟨0,∅,by simp,by rw [L,ite_eq_left z,zero_mul];exact Nat.cast_nonneg _⟩
  have pr := (hp.resolve_left (fun h => z h.1)).1
  obtain ⟨pos,a,ha⟩ := pr
  obtain ⟨K,hK⟩ := max_first t X
  let S := (range p).image (fun j => atT (a+j) t)
  have hs : S.card ≤ p := card_image_le.trans (card_range p).le
  refine ⟨K+a,attain pos hb hs ?_⟩
  rw [F,B,sum_tag,sum_tag]
  refine sum_le_sum fun i hi => ?_
  by_cases h : basin t (i+1)
  · obtain ⟨u,hu,ht⟩ := hK i (mem_range.mp hi) h
    have eq : atT (K+a) (i+1) ∈ S := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hu
      have e := forever ha (d % p) (d/p)
      rw [Nat.add_assoc,Nat.mod_add_div] at e
      refine mem_image.mpr ⟨d % p,mem_range.mpr (Nat.mod_lt d pos),?_⟩
      rw [show u+d+a=u+(a+d) by omega,after (a+d),ht,e]
    rw [yes h,yes (show basin t (i+1) ∧ atT (K+a) (i+1) ∈ S from ⟨h,eq⟩)]
  · rw [no h]
    exact (tag_bounds _).1

lemma ret_from {t x u : ℕ} (ht : atT u x = t) (d : ℕ) : ret x d ↔ ret t d := by
  constructor
  · rintro ⟨v,a,e⟩
    refine ⟨v,a,?_⟩
    have h := congrArg (atT u) e
    rw [← after,← after,Nat.add_comm (a+d) u,Nat.add_comm a u,after (a+d) u,after a u,ht] at h
    exact h
  · rintro ⟨v,a,e⟩
    exact ⟨v,u+a,by rw [Nat.add_assoc,after (a+d),after a u x,ht,e]⟩

lemma per_from {t p x u : ℕ} (hp : per t p) (ht : atT u x = t) : per x p := by
  simp only [per,ret_from ht]
  exact hp

lemma mass_bound {t X p k d : ℕ} (hp : per t p)
    (cap : ℝ) (nn : 0 ≤ cap)
    (h : ∀ x, 0 < x → per x p → basin t x → row t x X ≤ cap) :
    mass t X k d ≤ cap := by
  by_cases e : ∃ x, 0 < x ∧ basin t x ∧ atT k x = d
  · obtain ⟨x,hx,hy,hk⟩ := e
    have ht := hy
    obtain ⟨u,hu⟩ := hy
    have r := h x hx (per_from hp hu) ht
    apply le_trans _ r
    exact nest X fun _ a => ⟨ht,a.1,k,hk.trans a.2.symm⟩
  · have w : mass t X k d = 0 := by
      rw [mass,sum_tag]
      exact sum_eq_zero fun i _ => no fun u => e ⟨i+1,Nat.succ_pos i,u⟩
    rwa [w]

end Capacity
end

open Finset
noncomputable section
namespace Capacity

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

def spread := ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ t X r s : ℕ,
    0 < t → K * t ≤ X → |(m : ℝ)^2 * A t X m r s - F t X| ≤ ε*X
def classes := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X x p : ℕ, N ≤ X → 0 < x → per x p →
    |U x X - (if p = 0 then 0 else W x X / (p : ℝ))| ≤ ε*X

lemma short (s : spread) (p : ℕ) (hp : 0 < p) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℕ, ∀ M ≥ K, ∀ t X x : ℕ, 0 < t → M*t ≤ X → per t p → basin t x →
    row t x X ≤ F t X / (p:ℝ) + 2*δ*X := by
  obtain ⟨K,hK⟩ := s p hp δ hd
  refine ⟨K,fun M hM t X x ht hm H hx => ?_⟩
  have mq := hK t X
  have z := (Nat.mul_le_mul_right t hM).trans hm
  obtain ⟨r,hr⟩ := least_visit hx
  have v := (row_cmp H hp (fun _ => rfl) hr X).1
  have e := (abs_le.mp (row_error hp (fun r s => mq r s ht z) r)).2
  have pp : (0:ℝ) < p := Nat.cast_pos.mpr hp
  apply le_trans v
  apply le_of_mul_le_mul_left _ pp
  rw [mul_add,mul_div_cancel₀ _ pp.ne']
  have g := mul_le_mul_of_nonneg_right (by exact_mod_cast hp : (1:ℝ) ≤ p)
    (by positivity : 0 ≤ δ*(X:ℝ))
  linarith only [e,g,show 0 ≤ δ*(X:ℝ) by positivity]

lemma uniform_row (s : spread) (c : classes) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℕ, ∀ t X p x : ℕ, 0 < t → K*t ≤ X → per t p → 0 < x → per x p → basin t x →
    row t x X ≤ F t X / (p:ℝ) + 2*δ*X := by
  obtain ⟨l,hl⟩ := exists_nat_gt (1/δ)
  obtain ⟨N,hN⟩ := c δ hd
  obtain ⟨K,hK⟩ := finite_all l (fun i => short s (i+1) (Nat.succ_pos i) hd)
  refine ⟨N+K,fun t X p x ht hX hp hx hxp hx' => ?_⟩
  by_cases f : p ≠ 0 ∧ p < l
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero f.1
    exact hK (N+K) (by omega) n (by omega) t X x ht hX hp hx'
  have nh : N ≤ X := le_trans (by omega : N ≤ N+K)
    ((Nat.le_mul_of_pos_right (N+K) ht).trans hX)
  have u := (abs_le.mp (hN X x p nh hx hxp)).2
  have w : (if p = 0 then 0 else W x X/(p:ℝ)) ≤ δ*X := by
    by_cases e : p = 0
    · rw [ite_eq_left e];positivity
    have ll : (l:ℝ) ≤ p := Nat.cast_le.mpr (by omega)
    have z : 1 ≤ (p:ℝ)*δ := ((div_lt_iff₀ hd).mp (hl.trans_le ll)).le
    rw [ite_eq_right e,div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero e))]
    linarith only [w_le x X,mul_le_mul_of_nonneg_right z (Nat.cast_nonneg X)]
  have v : row t x X ≤ U x X := nest X fun _ a => a.2.2
  have r := div_nonneg (fnn t X) (Nat.cast_nonneg p)
  linarith only [v,w,u,r]

theorem upper (s : spread) (c : classes) (b : ℕ) (hb : 0 < b) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, ∀ (t X p k : ℕ) (D : Finset ℕ), 0 < t → per t p → K * t ≤ X →
    D.card ≤ b → B t X k D ≤ L t X p b + ε * X := by
  let δ := ε / ((b:ℝ)*2)
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨K,hK⟩ := uniform_row s c hd
  refine ⟨K,fun t X p k D ht hp hX hD => ?_⟩
  have nc : 0 ≤ F t X / (p:ℝ) + 2*δ*X :=
    by
      have hv := fnn t X
      positivity
  have v : B t X k D ≤ (b:ℝ)*(F t X / p + 2*δ*X) := by
    rw [breakdown]
    refine le_trans (sum_le_sum (s:=D) (fun d _ => mass_bound (k:=k) (d:=d) hp _ nc
      (fun x hx hxp e => hK t X p x ht hX hp hx hxp e))) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) nc
  have q : (b:ℝ)*(2*δ) = ε := by
    rw [← mul_assoc]
    exact mul_div_cancel₀ _ (by positivity)
  by_cases z : (b:ℝ) / p ≤ 1
  · have eq : L t X p b = (b:ℝ)/p * F t X := by
      unfold L
      by_cases e : p = 0
      · simp [e]
      rw [ite_eq_right e,min_eq_right z]
    rw [eq]
    apply v.trans
    rw [mul_add, ← mul_assoc (b:ℝ) (2*δ),q,div_mul_eq_mul_div,mul_div_assoc]
  · have nz : p ≠ 0 := fun u => z (by simp [u])
    rw [L,ite_eq_right nz,min_eq_left (le_of_not_ge z),one_mul]
    exact (b_le _ _ _ _).trans (le_add_of_nonneg_right (by positivity))

end Capacity
end

theorem Conjectures.Collatz.BasinMovingCapacity : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h x => ∑ i ∈ Finset.range h, (Tn i x % 2); let fstHit : ℕ → ℕ → ℕ → Prop := fun x t k => Tn k x = t ∧ ∀ j : ℕ, j < k → Tn j x ≠ t; let A : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun t X m r s => cnt X (fun i => ∃ k : ℕ, fstHit (i + 1) t k ∧ k % m = r % m ∧ q k (i + 1) % m = s % m); let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let S : ℕ → ℕ → Prop := fun x y => ∃ k : ℕ, Tn k x = Tn k y; let J : ℕ → ℕ → Prop := fun x y => ∃ i j : ℕ, Tn i x = Tn j y; let U : ℕ → ℕ → ℝ := fun x X => (cnt X (fun i => S x (i + 1)) : ℝ); let W : ℕ → ℕ → ℝ := fun x X => (cnt X (fun i => J x (i + 1)) : ℝ); let ret : ℕ → ℕ → Prop := fun t p => 0 < p ∧ ∃ a : ℕ, Tn (a + p) t = Tn a t; let per : ℕ → ℕ → Prop := fun t p => (p = 0 ∧ ∀ d : ℕ, ¬ ret t d) ∨ (ret t p ∧ ∀ d : ℕ, d < p → ¬ ret t d); let B : ℕ → ℕ → ℕ → Finset ℕ → ℝ := fun t X k D => (cnt X (fun i => R (i + 1) t ∧ Tn k (i + 1) ∈ D) : ℝ); let L : ℕ → ℕ → ℕ → ℕ → ℝ := fun t X p b => (if p = 0 then 0 else min 1 ((b : ℝ) / p)) * F t X; (∀ t X p b : ℕ, 0 < t → per t p → 0 < b → ∃ (k : ℕ) (D : Finset ℕ), D.card ≤ b ∧ L t X p b ≤ B t X k D) ∧ ((∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ t X r s : ℕ, 0 < t → K * t ≤ X → |(m : ℝ) ^ 2 * (A t X m r s : ℝ) - F t X| ≤ ε * X) → (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X x p : ℕ, N ≤ X → 0 < x → per x p → |U x X - (if p = 0 then 0 else W x X / (p : ℝ))| ≤ ε * X) → (∀ b : ℕ, 0 < b → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ (t X p k : ℕ) (D : Finset ℕ), 0 < t → per t p → K * t ≤ X → D.card ≤ b → B t X k D ≤ L t X p b + ε * X)))) := by
  classical
  intro T Tn cnt q fstHit A R F S J U W ret per B L
  exact ⟨fun t X p b _ hp hb => Capacity.lower t X p b hp hb, Capacity.upper⟩
