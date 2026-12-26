import Mathlib

open Finset
open scoped Classical
namespace CollatzEnergyData

def step (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def run (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => step y) k

def oddCount (k x : ℕ) := ((range k).filter fun i => run i x % 2 = 1).card


lemma translate (h x c : ℕ) :
    run h (x + c * 2^h) = run h x + c * 3^oddCount h x ∧
    oddCount h (x + c * 2^h) = oddCount h x := by
  have more (k y : ℕ) : oddCount (k+1) y =
      oddCount k y + if run k y % 2 = 1 then 1 else 0 := by
    simp only [oddCount, card_filter, sum_range_succ]
  induction h generalizing c with
  | zero =>
    simp only [oddCount, card_filter, sum_range_zero, pow_zero, mul_one, and_true]
    rfl
  | succ k ih =>
    rw [show c * 2^(k+1) = (c*2) * 2^k by ring, more, more]
    obtain ⟨he, ho⟩ := ih (c*2)
    change step (run k _) = step (run k x) + _ ∧ _
    rw [he, ho]
    have he2 : c * 2 * 3 ^ oddCount k x = c * 3 ^ oddCount k x * 2 := by ring
    rw [he2]
    by_cases h1 : run k x % 2 = 1
    · simp only [step, show (run k x + c * 3 ^ oddCount k x * 2) % 2 = 1 by omega,
        h1, if_true, if_false, Nat.one_ne_zero, pow_succ, ← mul_assoc]
      constructor <;> first | trivial | omega
    · have h0 : run k x % 2 = 0 := by omega
      simp only [step, show (run k x + c * 3 ^ oddCount k x * 2) % 2 = 0 by omega,
        h0, if_true, if_false, Nat.zero_ne_one, add_zero]
      constructor <;> first | trivial | omega

lemma add_one (h x : ℕ) :
    oddCount (h+1) x = oddCount h x + if run h x % 2 = 1 then 1 else 0 := by
  simp only [oddCount, card_filter, sum_range_succ]

def peak (f : ℕ → ℕ) (x u : ℕ) := (range u).sup (fun i => f (x+i))

def spanJ (h x u : ℕ) := peak (oddCount h) x u -
  (h - peak (fun t => h - oddCount h t) x u)

lemma Jle (h x : ℕ) : oddCount h x ≤ h := by
  unfold oddCount
  exact (card_filter_le _ _).trans_eq (card_range h)

lemma span_bound (h x u : ℕ) : spanJ h x u ≤ h := by
  refine (Nat.sub_le _ _).trans ?_
  exact Finset.sup_le fun i _ => Jle _ _


end CollatzEnergyData

open Finset
open scoped Classical
open CollatzEnergyData
noncomputable section
namespace CollatzEnergyLaws

def upper (j x D : ℕ) := peak (oddCount j) x D
def lower (j x D : ℕ) := j - peak (fun t => j - oddCount j t) x D

lemma inside (j x D i : ℕ) (hi : i < D) :
    lower j x D ≤ oddCount j (x+i) ∧ oddCount j (x+i) ≤ upper j x D := by
  refine ⟨?_, Finset.le_sup (f := fun b => oddCount j (x+b)) (mem_range.mpr hi)⟩
  have e := Finset.le_sup (f := fun b => j - oddCount j (x+b)) (mem_range.mpr hi)
  simp only [lower, peak]
  omega

lemma extreme (j x D : ℕ) (hD : 0 < D) :
    (∃ i, i < D ∧ oddCount j (x+i) = upper j x D) ∧
    (∃ i, i < D ∧ oddCount j (x+i) = lower j x D) ∧ lower j x D ≤ upper j x D := by
  have pos := nonempty_range_iff.mpr hD.ne'
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup _ pos (fun b => oddCount j (x+b))
  obtain ⟨k, hk, hf⟩ := exists_mem_eq_sup _ pos (fun b => j - oddCount j (x+b))
  refine ⟨⟨i, mem_range.mp hi, he.symm⟩, ⟨k, mem_range.mp hk, ?_⟩, le_trans
    (inside j x D 0 hD).1 (inside j x D 0 hD).2⟩
  simp only [lower, peak, hf]
  have := Jle j (x+k)
  omega

def hit (D j x k b : ℕ) := ∃ i, i < D ∧ oddCount j (x+i) = k ∧ run j (x+i) % 2 = b
def both (D j x k : ℕ) := hit D j x k 0 ∧ hit D j x k 1
def mix (D j x : ℕ) := (if both D j x (upper j x D) then 1 else 0) +
  (if both D j x (lower j x D) then 1 else 0)
def splitBit (D j x : ℕ) := ∃ i k, i < D ∧ k < D ∧ oddCount j (x+i) = upper j x D ∧
  oddCount j (x+k) = lower j x D ∧ run j (x+i) % 2 ≠ run j (x+k) % 2
def extra (D j x : ℕ) := if mix D j x = 0 ∧ splitBit D j x then 1 else 0

lemma alt_hit (D j x k : ℕ) (e : ∃ i, i < D ∧ oddCount j (x+i) = k) :
    hit D j x k 0 ∨ hit D j x k 1 := by
  obtain ⟨i, hi, h⟩ := e
  by_cases b : run j (x+i) % 2 = 0
  · exact .inl ⟨i, hi, h, b⟩
  · exact .inr ⟨i, hi, h, by omega⟩

lemma switches (D j x : ℕ) :
    splitBit D j x ↔
      (hit D j x (upper j x D) 0 ∧ hit D j x (lower j x D) 1) ∨
      (hit D j x (upper j x D) 1 ∧ hit D j x (lower j x D) 0) := by
  constructor
  · rintro ⟨i,k,hi,hk,ui,lk,e⟩
    by_cases p : run j (x+i) % 2 = 0
    · exact .inl ⟨⟨i,hi,ui,p⟩,⟨k,hk,lk,by omega⟩⟩
    · exact .inr ⟨⟨i,hi,ui,by omega⟩,⟨k,hk,lk,by omega⟩⟩
  · rintro (⟨⟨i,hi,ui,p⟩,⟨k,hk,lk,q⟩⟩|⟨⟨i,hi,ui,p⟩,⟨k,hk,lk,q⟩⟩) <;>
      exact ⟨i,k,hi,hk,ui,lk,by omega⟩

lemma child (D j x y a b : ℕ) (hD : 0 < D)
    (ch : ∀ i, (run j (x+i) % 2 = a ↔ oddCount (j+1) (y+i) = oddCount j (x+i)+1) ∧
      (run j (x+i) % 2 = b ↔ oddCount (j+1) (y+i) = oddCount j (x+i)) ∧
      oddCount j (x+i) ≤ oddCount (j+1) (y+i) ∧ oddCount (j+1) (y+i) ≤ oddCount j (x+i)+1) :
    spanJ (j+1) y D + (if hit D j x (lower j x D) b then 0 else 1) =
      spanJ j x D + (if hit D j x (upper j x D) a then 1 else 0) := by
  obtain ⟨⟨i,hi,ei⟩,⟨k,hk,ek⟩,htu⟩ := extreme j x D hD
  obtain ⟨⟨u,hu,eu⟩,⟨l,hl,el⟩,huv⟩ := extreme (j+1) y D hD
  have uo := (inside j x D u hu).2
  have lo := (inside j x D l hl).1
  have iu := (inside (j+1) y D i hi).2
  have kl := (inside (j+1) y D k hk).1
  have eU : upper (j+1) y D = upper j x D + if hit D j x (upper j x D) a then 1 else 0 := by
    have nu := ch u
    split
    · rename_i he
      obtain ⟨m,hm,em,pm⟩ := he
      have := (ch m).1.mp pm
      have := (inside (j+1) y D m hm).2
      omega
    · rename_i he
      have h := (ch i).2.2
      by_contra z
      exact he ⟨u,hu,by omega,nu.1.mpr (by omega)⟩
  have eL : lower (j+1) y D = lower j x D + if hit D j x (lower j x D) b then 0 else 1 := by
    have nl := ch l
    split
    · rename_i he
      obtain ⟨m,hm,em,pm⟩ := he
      have := (ch m).2.1.mp pm
      have := (inside (j+1) y D m hm).1
      omega
    · rename_i he
      have h := (ch k).2.2
      by_contra z
      exact he ⟨l,hl,by omega,nl.2.1.mpr (by omega)⟩
  change upper (j+1) y D - lower (j+1) y D + _ = upper j x D - lower j x D + _
  omega

lemma binary (p q u v : Prop) (a z r : ℕ)
    (h : p ∨ q) (e : u ∨ v)
    (f : a + (if u then 0 else 1) = r + (if q then 1 else 0))
    (g : z + (if v then 0 else 1) = r + (if p then 1 else 0)) :
    let s := (if p ∧ q then 1 else 0) + (if u ∧ v then 1 else 0)
    let i := if s = 0 ∧ (p ∧ v ∨ q ∧ u) then 1 else 0
    a^2 + z^2 = 2*r^2 + ((2*r+1)*s + 2*i) ∧ a+z = 2*r+s ∧ a ≤ r+1 ∧ z ≤ r+1 := by
  dsimp only
  by_cases hp : p <;> by_cases hq : q <;> by_cases hu : u <;> by_cases hv : v <;>
    simp [hp,hq,hu,hv] at h e f g ⊢ <;> try contradiction
  all_goals
    repeat' apply And.intro
  all_goals first | omega | nlinarith [congrArg (fun x : ℕ => x^2) f, congrArg (fun x : ℕ => x^2) g]

lemma law (D j x : ℕ) (hD : 0 < D) :
    let a := spanJ (j+1) x D
    let z := spanJ (j+1) (2^j+x) D
    let r := spanJ j x D
    a^2 + z^2 = 2*r^2 + ((2*r+1)*mix D j x + 2*extra D j x) ∧
    a+z = 2*r + mix D j x ∧ a ≤ r+1 ∧ z ≤ r+1 := by
  have f := child D j x x 1 0 hD (by
    intro i
    rw [add_one]
    split <;> omega)
  have g := child D j x (2^j+x) 0 1 hD (by
    intro i
    obtain ⟨e,o⟩ := translate j (x+i) 1
    obtain ⟨b,hb⟩ := (by decide : Odd (3:ℕ)).pow (n := oddCount j (x+i))
    rw [add_one, show 2^j+x+i=x+i+1*2^j by omega, e, o, hb]
    split <;> omega)
  obtain ⟨hu,hl,_⟩ := extreme j x D hD
  have eu := alt_hit D j x _ hu
  have el := alt_hit D j x _ hl
  have B := binary _ _ _ _ _ _ _ eu el f g
  simp only [extra, switches, mix, both]
  convert B using 1 <;> congr! <;> congr 1 <;> apply Subsingleton.elim

def live (D b j x : ℕ) := ∀ i, i ≤ j → spanJ i x D < b
def stopped (D b j x : ℕ) := if live D b j x then spanJ j x D else b

lemma shift (D j x i : ℕ) (hi : i ≤ j) :
    spanJ i (2^j+x) D = spanJ i x D := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
  have key (u : ℕ) : oddCount i (2^(i+m)+x+u) = oddCount i (x+u) := by
    rw [show 2^(i+m)+x+u=x+u+2^m*2^i by rw [pow_add]; ring]
    exact (translate i (x+u) (2^m)).2
  simp only [spanJ, peak, key]

lemma live_prefix (D b j x : ℕ) : live D b j (2^j+x) ↔ live D b j x := by
  exact forall_congr' fun i => forall_congr' fun hi => by rw [shift D j x i hi]

lemma step_stopped (D b j x : ℕ) :
    stopped D b (j+1) x = if live D b j x then min (spanJ (j+1) x D) b else b := by
  have e : live D b (j+1) x ↔ live D b j x ∧ spanJ (j+1) x D < b := by
    constructor
    · exact fun h => ⟨fun i hi => h i (by omega), h _ le_rfl⟩
    · rintro ⟨h,c⟩ i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|he
      · exact c
      · exact h i (by omega)
  simp only [stopped, e]
  by_cases H : live D b j x
  · simp only [H, true_and, if_true]
    split <;> omega
  · simp [H]

def amount (D j x : ℕ) := (2*spanJ j x D + 1) * mix D j x + 2*extra D j x

lemma pair_eq (D b j x : ℕ) (hd : 0 < D) :
    stopped D b (j+1) x ^ 2 + stopped D b (j+1) (2^j+x) ^ 2 =
      2 * stopped D b j x ^ 2 + if live D b j x then amount D j x else 0 := by
  obtain ⟨hsq,_,hu,hv⟩ := law D j x hd
  rw [step_stopped, step_stopped, live_prefix]
  by_cases h : live D b j x
  · have he := h j le_rfl
    have a : spanJ (j+1) x D ≤ b := by omega
    have z : spanJ (j+1) (2^j+x) D ≤ b := by omega
    simp only [h, if_true, min_eq_left a, min_eq_left z, stopped, amount]
    exact hsq
  · simp [h, stopped, two_mul]

lemma pair_le (D b j x : ℕ) (hd : 0 < D) :
    stopped D b (j+1) x + stopped D b (j+1) (2^j+x) + 2*spanJ j x D ≤
      spanJ (j+1) x D + spanJ (j+1) (2^j+x) D + 2*stopped D b j x := by
  obtain ⟨_,hsum,_,_⟩ := law D j x hd
  rw [step_stopped, step_stopped, live_prefix]
  by_cases h : live D b j x
  · simp only [h, if_true, stopped]
    omega
  · simp only [h, if_false, stopped]
    omega

lemma zeroStop (D b x : ℕ) (hb : 0 < b) : stopped D b 0 x = 0 := by
  have e : spanJ 0 x D = 0 := Nat.eq_zero_of_le_zero (span_bound 0 x D)
  have h : live D b 0 x := by
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi, e]
    exact hb
  simp only [stopped, h, if_true, e]

def energy (D b j : ℕ) := ∑ x ∈ range (2^j), stopped D b j x ^ 2
def changeE (D b j : ℕ) := ∑ x ∈ (range (2^j)).filter (live D b j), amount D j x

lemma energy_step (D b j : ℕ) (hd : 0 < D) :
    energy D b (j+1) = 2 * energy D b j + changeE D b j := by
  unfold energy changeE
  rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib, mul_sum, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => pair_eq D b j x hd

lemma energy_eq (D b H : ℕ) (hd : 0 < D) (hb : 0 < b) :
    energy D b H = ∑ j ∈ range H, 2 ^ (H - 1 - j) * changeE D b j := by
  induction H with
  | zero => simp [energy, zeroStop _ _ _ hb]
  | succ H ih =>
    rw [energy_step D b H hd, ih, sum_range_succ, mul_sum, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, one_mul]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [← mul_assoc, ← pow_succ', show H-1-j+1 = H-j by omega]

lemma average (D b H : ℕ) (hd : 0 < D) (hb : 0 < b) :
    (∑ x ∈ range (2^H), stopped D b H x) ≤ ∑ x ∈ range (2^H), spanJ H x D := by
  induction H with
  | zero => simp [zeroStop _ _ _ hb]
  | succ j ih =>
    have hp := sum_le_sum (s := range (2^j)) (fun x _ => pair_le D b j x hd)
    simp only [sum_add_distrib, ← mul_sum] at hp
    rw [pow_succ, mul_two, sum_range_add, sum_range_add]
    omega

lemma maximum_bound (D b H : ℕ) (hd : 0 < D) (hb : 0 < b) :
    b * ((range (2^H)).filter fun x => ¬live D b H x).card ≤
      ∑ x ∈ range (2^H), spanJ H x D := by
  refine le_trans ?_ (average D b H hd hb)
  rw [card_filter, mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases h : live D b H x <;> simp [stopped, h]
end CollatzEnergyLaws
end

open CollatzEnergyLaws

theorem Conjectures.Collatz.ImageStoppedEnergy : (
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let U : ℕ → ℕ → ℕ → ℕ := fun h x D => (Finset.range D).sup (fun i => J h (x + i)); let L : ℕ → ℕ → ℕ → ℕ := fun h x D => h - (Finset.range D).sup (fun i => h - J h (x + i)); let R : ℕ → ℕ → ℕ → ℕ := fun h x D => U h x D - L h x D; ∀ H D b : ℕ, 0 < D → 0 < b → (let M : ℕ → ℕ → ℕ → Prop := fun j x k => (∃ i : ℕ, i < D ∧ J j (x+i) = k ∧ V j (x+i) % 2 = 0) ∧ (∃ i : ℕ, i < D ∧ J j (x+i) = k ∧ V j (x+i) % 2 = 1); let s : ℕ → ℕ → ℕ := fun j x => (if M j x (U j x D) then 1 else 0) + (if M j x (L j x D) then 1 else 0); let I : ℕ → ℕ → ℕ := fun j x => if s j x = 0 ∧ (∃ i k : ℕ, i < D ∧ k < D ∧ J j (x+i) = U j x D ∧ J j (x+k) = L j x D ∧ V j (x+i) % 2 ≠ V j (x+k) % 2) then 1 else 0; let A : ℕ → ℕ → Prop := fun j x => ∀ i : ℕ, i ≤ j → R i x D < b; let Z : ℕ → ℕ := fun x => if A H x then R H x D else b; ((∑ x ∈ Finset.range (2 ^ H), (Z x) ^ 2) = ∑ j ∈ Finset.range H, 2 ^ (H - 1 - j) * (∑ x ∈ (Finset.range (2 ^ j)).filter (A j), ((2 * R j x D + 1) * s j x + 2 * I j x))) ∧ (b * ((Finset.range (2 ^ H)).filter (fun x => ¬ A H x)).card ≤ ∑ x ∈ Finset.range (2 ^ H), R H x D)))
) := by
  classical
  intro T V J U L R H D b hd hb M s I A Z
  constructor
  · convert energy_eq D b H hd hb using 1 <;> congr!
    all_goals
      simp only [energy, stopped, changeE, amount, extra, splitBit, mix, both, hit, live,
        Z, A, I, s, M]
      congr! <;> try (congr 1 <;> first | rfl | apply Subsingleton.elim)
    all_goals
      congr 1
      congr! <;> congr 1 <;> first | rfl | apply Subsingleton.elim
  · convert maximum_bound D b H hd hb using 1 <;> congr!
