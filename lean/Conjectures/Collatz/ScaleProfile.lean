import Mathlib
import Conjectures.Collatz.ReturnBand
import Conjectures.Collatz.ReturnWord
import Conjectures.Collatz.ReturnPeak
import Conjectures.Collatz.ScaleEnvelope

/- ScaleProfile (Esythium, Dot internal research, 2026-12-25).
   Reuses four community verified theorems from their named modules. Parent
   target is kept literal. The new two-class rectangular inverse forest is a
   contribution by this lane building on the sibling's one-class construction.
   All upstream source hashes and exact reproduction commands are in the handoff. -/
namespace Esythium.ScaleProfilePrimitives
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+1)/2
def U (n x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ v => T v) n
lemma U_add (a b x : ℕ) : U (a+b) x = U b (U a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T ih
lemma T_double (v : ℕ) : T (2*v) = v := by simp [T]
lemma U_dbl (k v : ℕ) : U k (2^k*v) = v := by
  induction k with
  | zero => simp [U]
  | succ k ih =>
    rw [show k+1=1+k by omega,U_add]
    change U k (T (2^(1+k)*v))=v
    simpa [pow_add, Nat.mul_assoc, T_double] using ih


def pre (L b v : ℕ) := 2^(L-b)*((2^b*v-1)/3)
def P (r y : ℕ) : Bool :=
  decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a => U a y=y)).card)
def Y (r y : ℕ) : Bool := P r (U 2 y) && !(P r (T y))
def I (n : ℕ) := Finset.Ico (2^n : ℕ) (2^(n+1))
def A (n r : ℕ) := ((I n).filter (fun x => Y r (U n x)=true)).card
lemma U_positive {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < U i x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    change 0 < T (U i x)
    unfold T; split <;> omega


end Esythium.ScaleProfilePrimitives

namespace Esythium.ScaleProfileResearch
open Esythium.ScaleProfilePrimitives

def good (b v : ℕ) : Prop := (2^b*v) % 9=4 ∨ (2^b*v) % 9=7

def digits (v : ℕ) : ℕ×ℕ :=
  match v % 9 with
  | 1 => (2,4) | 2 => (1,3) | 4 => (2,6)
  | 5 => (3,5) | 7 => (4,6) | _ => (1,5)

lemma digits_ok (v : ℕ) (hv : v % 3≠0) :
    1 ≤ (digits v).1 ∧ (digits v).1 ≤ 4 ∧ (digits v).1 < (digits v).2 ∧ (digits v).2 ≤ 6 ∧
    good (digits v).1 v ∧ good (digits v).2 v := by
  have hv9 : v % 9=1 ∨ v % 9=2 ∨ v % 9=4 ∨ v % 9=5 ∨ v % 9=7 ∨ v % 9=8 := by omega
  rcases hv9 with h|h|h|h|h|h <;> norm_num [digits,h,good] <;> omega

lemma six_period (a h v : ℕ) (hh : good a v) : good (6*h+a) v := by
  induction h with
  | zero => simpa using hh
  | succ h ih =>
    change (2^(6*(h+1)+a)*v) % 9=4 ∨ (2^(6*(h+1)+a)*v) % 9=7
    change (2^(6*h+a)*v) % 9=4 ∨ (2^(6*h+a)*v) % 9=7 at ih
    rw [show 6*(h+1)+a=(6*h+a)+6 by omega,pow_add]
    rw [show 2^(6*h+a)*2^6*v = 64*(2^(6*h+a)*v) by ring]
    omega

def expo (v t : ℕ) : ℕ := 6*(t/2)+(if t % 2=0 then (digits v).1 else (digits v).2)
lemma expo_ok {s t v : ℕ} (hs : 3 ≤ s) (ht : t ≤ s) (hv : v % 3≠0) :
    1 ≤ expo v t ∧ expo v t ≤ 4*s ∧ good (expo v t) v := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:= digits_ok v hv
  unfold expo; split
  · exact ⟨by omega,by omega,six_period _ _ _ h5⟩
  · exact ⟨by omega,by omega,six_period _ _ _ h6⟩
lemma expo_inj {v : ℕ} (hv : v % 3≠0) : Function.Injective (expo v) := by
  obtain ⟨h1,h2,h3,h4,_,_⟩:= digits_ok v hv
  intro a b he
  unfold expo at he
  split at he <;> split at he <;> omega

lemma pre_good {L b v : ℕ} (hL : 6 ≤ L) (hb : 1 ≤ b) (hbl : b ≤ L)
    (hmod : (2^b*v) % 9=4 ∨ (2^b*v) % 9=7) :
    1  ≤  pre L b v ∧ pre L b v % 3 ≠ 0 ∧ U L (pre L b v)=v ∧
    3 * pre L b v + 2^(L-b) = 2^L*v ∧
    3 * (pre L b v - 1)  ≥  2^L*(v-1) := by
  let z := 2^b*v
  let u := (z-1)/3
  have hu : 3*u+1=z := by dsimp [u,z]; omega
  have hup : 0 < u := by dsimp [u,z]; omega
  have hum : u % 3=1 ∨ u % 3=2 := by dsimp [u,z]; omega
  have hsplit : z=2*(2^(b-1)*v) := by
    dsimp [z]
    nth_rewrite 1 [show b=1+(b-1) by omega]
    simp [pow_add,Nat.mul_assoc]
  have hodd : u % 2=1 := by omega
  have hTu : T u=2^(b-1)*v := by unfold T; split <;> omega
  have hpow : 2^(L-b)*2^b=(2:ℕ)^L := by rw [←pow_add];congr 1;omega
  have hpar : pre L b v=2^(L-b)*u := rfl
  have hxpos : 0 < pre L b v := hpar ▸ Nat.mul_pos (by positivity) hup
  have hunit : pre L b v % 3 ≠0 := by
    rw [hpar,Nat.mul_mod]
    have hn : ¬3 ∣ (2:ℕ)^(L-b) := by
      exact fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
    have hne : (2:ℕ)^(L-b) % 3≠0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hn
    have cases2 : (2:ℕ)^(L-b) % 3=1 ∨ (2:ℕ)^(L-b) % 3=2 := by omega
    rcases cases2 with hh|hh <;> rcases hum with hm|hm <;> rw [hh,hm] <;> decide
  have hiter : U L (pre L b v)=v := by
    rw [hpar,show L=(L-b)+b by omega,U_add]
    rw [show L-b+b-b=L-b by omega,U_dbl]
    rw [show b=1+(b-1) by omega,U_add]
    change U (b-1) (T u)=v
    rw [hTu,U_dbl]
  have hid : 3*pre L b v +2^(L-b)=2^L*v := by
    calc
      _ = 2^(L-b)*(3*u+1) := by rw [hpar];ring
      _ = 2^L*v := by rw [hu];dsimp [z];rw [←Nat.mul_assoc,hpow]
  have hlow : 3*(pre L b v-1) ≥ 2^L*(v-1) := by
    have hm : 2^(L-b)  ≤  (2:ℕ)^(L-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hk : 3  ≤  (2:ℕ)^(L-1) := by
      exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : (2:ℕ)^L=2*2^(L-1) := by
      nth_rewrite 1 [show L=1+(L-1) by omega];simp [pow_add]
    have hv : 0 < v := by
      cases v with
      | zero => simp at hmod
      | succ v => omega
    have hsub : 2^L*(v-1) + 2^L = 2^L*v := by
      rw [←Nat.mul_succ,show (v-1).succ=v by omega]
    omega
  exact ⟨hxpos,hunit,hiter,hid,hlow⟩

def branch (s v : ℕ) : Finset ℕ :=
  (Finset.range (s+1)).image (fun t => pre (4*s) (expo v t) v)

lemma branchFacts {v s : ℕ} (hs : 3 ≤ s) (hv : v % 3≠0) :
    (branch s v).card=s+1 ∧ ∀ x∈branch s v,
    1 ≤ x ∧ x % 3≠0 ∧ U (4*s) x=v ∧ 3*x ≤ 2^(4*s)*v ∧ 2^(4*s)*(v-1) ≤ 3*(x-1) := by
  have HH (t : ℕ) (ht : t < s+1) := by
    have ops := expo_ok hs (show t ≤ s by omega) hv
    exact pre_good (L:=4*s) (v:=v) (by omega) ops.1 ops.2.1 ops.2.2
  constructor
  · unfold branch; rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      have ha':=Finset.mem_range.mp ha
      have hb':=Finset.mem_range.mp hb
      have e1:=(HH a ha').2.2.2.1
      have e2:=(HH b hb').2.2.2.1
      dsimp at hab
      have peq : (2:ℕ)^(4*s-expo v a) = 2^(4*s-expo v b) := by omega
      have eq' := Nat.pow_right_injective (by decide : 1 < 2) peq
      have aa := (expo_ok hs (show a ≤ s by omega) hv).2.1
      have bb := (expo_ok hs (show b ≤ s by omega) hv).2.1
      exact expo_inj hv (by omega)
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h1,h2,h3,h4,h5⟩ := HH t (Finset.mem_range.mp ht)
    exact ⟨h1,h2,h3,(Nat.le_add_right _ _).trans h4.le,h5⟩

lemma profileForest {s y : ℕ} (hs : 3 ≤ s) (hy : y % 3≠0) (d : ℕ) :
    ∃ S : Finset ℕ, S.card=(s+1)^d ∧ ∀ x∈S,
      1 ≤ x ∧ x % 3≠0 ∧ U ((4*s)*d) x=y ∧
      3^d*x  ≤  2^((4*s)*d)*y ∧ 2^((4*s)*d)*(y-1)  ≤  3^d*(x-1) := by
  induction d with
  | zero =>
    refine ⟨{y},by simp,?_⟩
    intro x hx
    simpa [Finset.mem_singleton.mp hx,U,hy] using (show 1 ≤ y ∧ y % 3≠0 from ⟨by omega,hy⟩)
  | succ d ih =>
    obtain ⟨S,hcard,hS⟩:=ih
    let S' := S.biUnion (branch s)
    refine ⟨S',?_,?_⟩
    · dsimp [S']
      rw [Finset.card_biUnion]
      · calc
          _ = ∑ _v ∈ S, (s+1) := Finset.sum_congr rfl (fun v hv => (branchFacts hs (hS v hv).2.1).1)
          _ = (s+1)^(d+1) := by simp [hcard,pow_succ,Nat.mul_comm]
      · intro v hv w hw hne
        apply Finset.disjoint_left.mpr
        intro x hx h'x
        exact hne (((branchFacts hs (hS v hv).2.1).2 x hx).2.2.1.symm.trans
          (((branchFacts hs (hS w hw).2.1).2 x h'x).2.2.1))
    · intro x hx
      obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hx
      obtain ⟨vp,vm,vo,vu,vl⟩:=hS v hv
      obtain ⟨xp,xm,xo,xu,xl⟩:=(branchFacts hs vm).2 x hx
      refine ⟨xp,xm,?_,?_,?_⟩
      · rw [Nat.mul_succ,Nat.add_comm,U_add,xo,vo]
      · rw [pow_succ (3:ℕ) d,Nat.mul_succ (4*s) d,pow_add]
        calc
          _ = 3^d*(3*x) := by ring
          _  ≤  3^d*(2^(4*s)*v) := Nat.mul_le_mul_left _ xu
          _ = 2^(4*s)*(3^d*v) := by ring
          _  ≤  2^(4*s)*(2^(4*s*d)*y) := Nat.mul_le_mul_left _ vu
          _ = _ := by ring
      · rw [pow_succ (3:ℕ) d,Nat.mul_succ (4*s) d,pow_add]
        calc
          _ = 2^(4*s)*(2^(4*s*d)*(y-1)) := by ring
          _  ≤  2^(4*s)*(3^d*(v-1)) := Nat.mul_le_mul_left _ vl
          _ = 3^d*(2^(4*s)*(v-1)) := by ring
          _  ≤  3^d*(3*(x-1)) := Nat.mul_le_mul_left _ xl
          _ = _ := by ring

lemma profileCount {s d y n r : ℕ} (hs : 3 ≤ s) (hy : y % 3≠0)
    (hylo : 3^d < y) (hyhi : y < 2*3^d) (hn : 4*s*d ≤ n) (hY : Y r y=true) :
    (s+1)^d ≤ A n r := by
  obtain ⟨S,hcard,hS⟩:=profileForest hs hy d
  let L := 4*s*d
  let k := n-L
  have hs' : k+L=n := by dsimp [k,L];omega
  have hpad : 2^k*2^L=(2:ℕ)^n := by rw [←pow_add,hs']
  let Pad := fun x : ℕ => 2^k*x
  have hinj : Function.Injective Pad := fun _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^k) h
  have sub : S.image Pad ⊆ (I n).filter (fun x => Y r (U n x)=true) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,_,ho,hu,hl⟩:=hS x hx
    have hlo : 2^L ≤ x-1 := by
      apply Nat.le_of_mul_le_mul_left (c:=3^d) _ (by positivity)
      calc
        _ = 2^L*3^d := by ring
        _  ≤  2^L*(y-1) := Nat.mul_le_mul_left _ (by omega)
        _  ≤  _ := hl
    have hhi : x < 2*2^L := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^d)
      calc
        _  ≤  2^L*y := hu
        _ < 2^L*(2*3^d) := Nat.mul_lt_mul_of_pos_left hyhi (by positivity)
        _ = _ := by ring
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_,?_⟩,?_⟩
    · simpa [Pad,hpad] using (Nat.mul_le_mul_left (2^k) (show 2^L ≤ x by omega))
    · calc Pad x < 2^k*(2*2^L) := Nat.mul_lt_mul_of_pos_left hhi (by positivity)
           _ = 2^(n+1) := by rw [pow_succ,←hpad];ring
    · dsimp [Pad]
      rw [←hs',U_add,U_dbl]
      rw [ho]
      exact hY
  calc
    (s+1)^d = S.card := hcard.symm
    _ = (S.image Pad).card := (Finset.card_image_of_injective S hinj).symm
    _  ≤  _ := Finset.card_le_card sub

theorem lower_from_endpoint {n r d y : ℕ} (hd : 0 < d) (hn : 12*d ≤ n)
    (hylo : 3^d < y) (hyhi : y < 2*3^d) (hy : y % 3≠0) (hY : Y r y=true) :
    n^d  ≤  A n r*(4*d)^d := by
  let s := n/(4*d)
  have hL : 0 < 4*d := by omega
  have hs : 3 ≤ s := (Nat.le_div_iff_mul_le hL).2 (by omega)
  have hh : s*(4*d)  ≤  n := Nat.div_mul_le_self n (4*d)
  have cap : 4*s*d  ≤  n := by nlinarith only [hh]
  have hh' := profileCount hs hy hylo hyhi cap hY
  have next : n < (s+1)*(4*d) := by simpa [s,Nat.mul_comm] using Nat.lt_mul_div_succ n hL
  calc
    _  ≤  ((s+1)*(4*d))^d := Nat.pow_le_pow_left next.le _
    _ = (s+1)^d*(4*d)^d := mul_pow .. 
    _  ≤  _ := Nat.mul_le_mul_right _ hh'

end Esythium.ScaleProfileResearch

namespace Esythium.ScaleProfileResearch
open Esythium.ScaleProfilePrimitives
open Finset

def words (n x : ℕ) : Finset ℕ := (range n).filter (fun i => U i x % 2 = 1)
def H (r : ℕ) : ℕ := ((Icc 3 (6^r)).filter (fun z => P r z = true)).sup (fun z => z)
def D (r : ℕ) : ℕ := Nat.log 3 (4 * H r)
def starts (n r : ℕ) := (I n).filter (fun x => Y r (U n x) = true)
lemma env (r : ℕ) : (∀ x : ℕ, 2 < x → P r x = true → x  ≤  H r) ∧
    (0 < H r → 2 < H r ∧ P r (H r) = true) ∧ D r  ≤  2 * r :=
  Conjectures.Collatz.ScaleEnvelope r
lemma pb {r y : ℕ} : P r y = true ↔ 0 < y ∧ ∃ p, 1  ≤  p ∧ p  ≤  r ∧ U p y = y := by
  change decide _ = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hy,hh⟩; rcases Finset.card_pos.mp hh with ⟨p,hp⟩
    rcases mem_filter.mp hp with ⟨h0,h1⟩
    exact ⟨hy,p,(mem_Icc.mp h0).1,(mem_Icc.mp h0).2,h1⟩
  · rintro ⟨hy,p,hp,hr,he⟩; exact ⟨hy,Finset.card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hr⟩,he⟩⟩⟩
lemma y_info {r y : ℕ} (hy : Y r y = true) : P r (U 2 y) = true ∧ P r (T y) = false := by
  simpa [Y] using hy
lemma one_or_two {r : ℕ} (hr : 2  ≤  r) : P r 1 = true ∧ P r 2 = true := by
  constructor <;> apply pb.mpr
  · exact ⟨by decide,2,by decide,hr,by decide⟩
  · exact ⟨by decide,2,by decide,hr,by decide⟩
lemma first_nontrivial_or_eight {r y : ℕ} (hy : Y r y = true) :
    2 < U 2 y ∨ y = 8 := by
  by_cases zz : 2 < U 2 y
  · exact Or.inl zz
  right
  obtain ⟨hc,hf⟩ := y_info hy
  obtain ⟨hp,p,hp1,hpr,he⟩ := pb.mp hc
  have hr : 2  ≤  r := by
    by_contra! hh
    have hp' : p=1 := by omega
    rw [hp'] at he
    change T (U 2 y) = U 2 y at he
    generalize h : U 2 y = z at he hp
    unfold T at he; split at he <;> omega
  have t : T y ≠ 1 ∧ T y ≠ 2 := by
    constructor
    · intro hh; rw [hh,(one_or_two hr).1] at hf; contradiction
    · intro hh; rw [hh,(one_or_two hr).2] at hf; contradiction
  have small : T (T y)  ≤  2 := by change ¬ 2 < T (T y) at zz; omega
  have pos : 0 < T (T y) := hp
  have four : T y = 4 := by
    generalize h : T y = z at t small pos ⊢
    unfold T at small pos
    by_cases hz : z % 2=0 <;> simp [hz] at small pos <;> omega
  unfold T at four; split at four <;> omega
lemma wordBand {n x : ℕ} (hx : x ∈ I n) :
    ((words n x).card = 0 ∧ U n x = 1) ∨
    (0 < (words n x).card ∧ 3^(words n x).card < U n x ∧
      U n x < 2*3^(words n x).card ∧ U n x % 3 ≠ 0) := Conjectures.Collatz.ReturnBand n x hx
lemma not_eight {n x : ℕ} (hx : x ∈ I n) : U n x ≠ 8 := by
  intro eq
  rcases wordBand hx with ⟨_,hh⟩ | ⟨hk,hl,hu,_⟩
  · omega
  · rw [eq] at hl hu
    by_cases h : 2  ≤  (words n x).card
    · have h9 := Nat.pow_le_pow_right (by decide : 0 < 3) h
      norm_num at h9; omega
    · have he : (words n x).card = 1 := by omega
      rw [he] at hu; norm_num at hu
lemma wordLimits {n r x : ℕ} (hx : x ∈ starts n r) :
    0 < (words n x).card ∧ (words n x).card  ≤  D r := by
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  have hbig : 2 < U 2 (U n x) := (first_nontrivial_or_eight hy).resolve_right (not_eight hx)
  obtain ⟨hper,_⟩ := y_info hy
  have zcap : U 2 (U n x)  ≤  H r := (env r).1 _ hbig hper
  have step (y : ℕ) : y  ≤  2*T y := by unfold T; split <;> omega
  have cap : U n x  ≤  4*H r := by
    have a:=step (U n x); have b:=step (T (U n x))
    change T (T (U n x))  ≤  H r at zcap
    omega
  rcases wordBand hx with ⟨_,h1⟩ | ⟨hk,hl,hu,_⟩
  · rw [h1] at hbig
    exact False.elim ((by decide : ¬2 < U 2 1) hbig)
  · exact ⟨hk,Nat.le_log_of_pow_le (by decide) (hl.le.trans cap)⟩
lemma no_count {n r : ℕ} (h : D r = 0) : A n r = 0 := by
  change (starts n r).card = 0
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr (by intro x hx; obtain ⟨hp,hh⟩:=wordLimits hx; omega)
lemma highTarget {r : ℕ} (hd : 0 < D r) : ∃ y, 3^(D r) < y ∧ y < 2*3^(D r) ∧ y % 3≠0 ∧ Y r y=true := by
  have posH : 0 < H r := by
    by_contra! hh
    have z : H r=0 := by omega
    simp [D,z] at hd
  obtain ⟨hh,hp⟩ := (env r).2.1 posH
  obtain ⟨hp0,p,hp1,hpr,hback⟩ := pb.mp hp
  have bound (i : ℕ) (_ : i < p) : U i (H r)  ≤  H r := by
    by_cases lo : U i (H r)  ≤  2
    · omega
    apply (env r).1 _ (by omega) (pb.mpr ⟨U_positive hp0 _,p,hp1,hpr,?_⟩)
    calc U p (U i (H r)) = U (i+p) (H r) := (U_add i p _).symm
         _ = U (p+i) (H r) := by rw [Nat.add_comm]
         _ = U i (H r) := by rw [U_add,hback]
  obtain ⟨y,hy0,hy1,hy2,hy3⟩ := Conjectures.Collatz.ReturnPeak (H r) p hh hp1 hback bound
  exact ⟨y,hy0,hy1,hy2,hy3 r hpr⟩

end Esythium.ScaleProfileResearch

namespace Esythium.ScaleProfileResearch
open Esythium.ScaleProfilePrimitives Finset

lemma count_le_dyadic (n r : ℕ) : A n r  ≤  2^n := by
  calc A n r  ≤  (I n).card := card_le_card (filter_subset _ _)
       _ = _ := by simp [I,pow_succ]; omega

lemma weightedCount {n r : ℕ} {t : ℝ} (ht : 0  ≤  t) (hu : t  ≤  1) :
    t^(D r) * (A n r:ℝ)  ≤  (1+t)^n := by
  classical
  let S := starts n r
  have inside (x : ℕ) : words n x ⊆ range n := filter_subset _ _
  have inj : Set.InjOn (words n) S := by
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).1
    have hb' := (mem_filter.mp hb).1
    obtain ⟨v,hv,uniq⟩ := Conjectures.Collatz.ReturnWord n (words n a) (inside a)
    exact (uniq a ⟨ha',rfl⟩).trans (uniq b ⟨hb',hab.symm⟩).symm
  calc
    _ = ∑ _x ∈ S,t^(D r) := by simp [S,starts,A,nsmul_eq_mul,mul_comm]
    _  ≤  ∑ x ∈ S,t^(words n x).card := by
      apply sum_le_sum
      intro x hx
      exact pow_le_pow_of_le_one ht hu (wordLimits hx).2
    _ = ∑ v ∈ S.image (words n),t^v.card :=
      (sum_image (f:=fun v : Finset ℕ => t^v.card) inj).symm
    _  ≤  ∑ v ∈ (range n).powerset,t^v.card := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => pow_nonneg ht _)
      intro v hv
      rcases mem_image.mp hv with ⟨x,_,rfl⟩
      exact mem_powerset.mpr (inside x)
    _ = _ := by simpa using (prod_one_add (f:=fun _ : ℕ => t) (range n)).symm

lemma exp_bound {n d : ℕ} {t : ℝ} (ht : 0  ≤  t) (htd : (n:ℝ)*t=d) :
    (1+t)^n  ≤  (4:ℝ)^d := by
  calc
    _  ≤  (Real.exp t)^n := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp t]
    _ = Real.exp ((n:ℝ)*t) := by rw [Real.exp_nat_mul]
    _ = Real.exp ((d:ℝ)*1) := by rw [htd,mul_one]
    _ = (Real.exp 1)^d := Real.exp_nat_mul 1 d
    _  ≤  _ := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      linarith [Real.exp_one_lt_three]

theorem upperFull {n r : ℕ} (hd : 0 < D r) (h2 : D r  ≤  2*n) :
    A n r * (D r)^(D r)  ≤  (4*n)^(D r) := by
  let d:=D r
  change A n r * d^d  ≤  (4*n)^d
  by_cases dn : d  ≤  n
  · have nd : 0 < n := Nat.lt_of_lt_of_le hd dn
    have ndR : (0:ℝ) < n := by exact_mod_cast nd
    let t : ℝ := d/n
    have h0 : 0  ≤  t := by dsimp [t];positivity
    have h1 : t  ≤  1 := (div_le_one ndR).2 (by exact_mod_cast dn)
    have hdn : (n:ℝ)*t=d := by dsimp [t];field_simp
    have bound : t^d*(A n r:ℝ)  ≤  (4:ℝ)^d :=
      (weightedCount (n:=n) (r:=r) h0 h1).trans (exp_bound h0 hdn)
    have power : (n:ℝ)^d*t^d=(d:ℝ)^d := by rw [←mul_pow,hdn]
    have ar : (A n r:ℝ)*(d:ℝ)^d  ≤  ((4:ℝ)*n)^d := by
      calc
        _ = (t^d*(A n r:ℝ))*(n:ℝ)^d := by rw [←power];ring
        _  ≤  (4:ℝ)^d*(n:ℝ)^d := mul_le_mul_of_nonneg_right bound (pow_nonneg ndR.le _)
        _ = _ := (mul_pow ..).symm
    exact_mod_cast ar
  · calc
      A n r * d^d  ≤  (2:ℕ)^d*d^d :=
        Nat.mul_le_mul_right _ ((count_le_dyadic n r).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = (2*d)^d := (mul_pow ..).symm
      _  ≤  _ := Nat.pow_le_pow_left (by dsimp [d];omega) _

end Esythium.ScaleProfileResearch

theorem Conjectures.Collatz.ScaleProfile : by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; let H : ℕ → ℕ := fun r => ((Finset.Icc 3 (6 ^ r)).filter (fun z => P r z = true)).sup (fun z => z); let D : ℕ → ℕ := fun r => Nat.log 3 (4 * H r); ∀ n r : ℕ, let d := D r; (d = 0 → A n r = 0) ∧ (0 < d → d ≤ 2 * n → A n r * d ^ d ≤ (4 * n) ^ d) ∧ (0 < d → 12 * d ≤ n → n ^ d ≤ A n r * (4 * d) ^ d)) := by
  intro T₀ U₀ P₀ Y₀ I₀ A₀ H₀ D₀ n r d
  exact ⟨Esythium.ScaleProfileResearch.no_count,
    fun hd hh => Esythium.ScaleProfileResearch.upperFull hd hh,
    fun hd hn => by
      obtain ⟨y,hy1,hy2,hunit,hY⟩:=Esythium.ScaleProfileResearch.highTarget (r:=r) hd
      exact Esythium.ScaleProfileResearch.lower_from_endpoint hd hn hy1 hy2 hunit hY⟩
