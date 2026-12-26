import Conjectures.Collatz.ScaleProfile
import Conjectures.Collatz.CensusPrefixTransfer
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private def ctT (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def ctN (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => ctT y) k
private def ctI (n : ℕ) := Finset.Ico (2^n : ℕ) (2^(n+1))
private def ctW (n x : ℕ) := (Finset.range n).filter (fun i => ctN i x % 2 = 1)
private def ctK (n x : ℕ) := (ctW n x).card
private def ctP (r y : ℕ) : Bool := decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => ctN a y = y)).card)
private def ctY (r y : ℕ) : Bool := ctP r (ctN 2 y) && !(ctP r (ctT y))
private def ctC (n h b r : ℕ) := ((ctI n).filter (fun x => x % 2^h = b ∧ ctY r (ctN n x) = true)).card
private def ctJ (t : ℕ) := (9:ℕ)^t
private def ctH (t : ℕ) := ctJ t - 3^(t+1)
private def ctV (t b : ℕ) := b < 2^(ctH t) ∧ b % 2 = 1 ∧ ctK (ctH t) b = t
private def ctR (t b : ℕ) := ctC (ctJ t) (ctH t) b (ctJ t)
private def ctF (t b : ℕ) := (t+2)*((3:ℕ)^t)^(t+1)*(1+ctR t b)
private def ctPeak (r : ℕ) := ((Finset.Icc 3 (6 ^ r)).filter (fun z => ctP r z = true)).sup (fun z => z)
private def ctD (r : ℕ) := Nat.log 3 (4 * ctPeak r)

private theorem ctSucc (k x : ℕ) : ctN (k+1) x = ctN k (ctT x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg ctT ih

private theorem ctAdd (a b x : ℕ) : ctN (a+b) x = ctN a (ctN b x) := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, ctSucc, ih, ctSucc b]

private theorem ctPiff (r y : ℕ) : ctP r y = true ↔ 0 < y ∧ ∃ a : ℕ, 1 ≤ a ∧ a ≤ r ∧ ctN a y = y := by
  simp [ctP,Finset.card_pos,Finset.Nonempty,and_assoc]

private theorem ctYmono {r u x : ℕ} (h : r ≤ u) (hy : ctY r x = true) : ctY u x = true := by
  simp only [ctY,Bool.and_eq_true,Bool.not_eq_true',ctPiff] at hy ⊢
  obtain ⟨⟨hp,a,ha,har,hx⟩,hn⟩ := hy
  refine ⟨⟨hp,a,ha,har.trans h,hx⟩,?_⟩
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨h0,b,hb,_,ht⟩ := (ctPiff _ _).mp he
  apply Bool.eq_false_iff.mp hn
  rw [ctPiff]
  refine ⟨h0,a,ha,har,?_⟩
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  calc
    _ = ctN a (ctN (c+1) (ctT x)) := by rw [ht]
    _ = ctN c (ctN a (ctT (ctT x))) := by rw [ctSucc c,← ctAdd, Nat.add_comm a c,ctAdd]
    _ = ctT x := by change ctN a (ctT (ctT x)) = ctT (ctT x) at hx; rw [hx,← ctSucc,ht]

private theorem ctDiff (n x y : ℕ) (h : ∀ i < n, ctN i x % 2 = ctN i y % 2) :
    2 ^ n ∣ y - x := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have h' := ih (ctT x) (ctT y) (fun i hi => by rw [← ctSucc,← ctSucc]; exact h (i+1) (by omega))
    have he : x % 2 = y % 2 := h 0 (by omega)
    have hm := Nat.mul_dvd_mul_left 2 h'
    rw [pow_succ']
    dsimp only [ctT] at hm
    by_cases hx : x % 2 = 0
    · rw [ite_eq_left hx,ite_eq_left (he.symm.trans hx)] at hm
      rwa [show 2 * (y / 2 - x / 2) = y - x by omega] at hm
    rw [ite_eq_right hx,ite_eq_right (show y % 2 ≠ 0 by omega)] at hm
    rw [show 2 * ((3*y+1)/2-(3*x+1)/2) = 3*(y-x) by omega] at hm
    rw [← pow_succ'] at hm ⊢
    exact ((show Nat.Coprime 2 3 by decide).pow_left (n+1)).dvd_of_dvd_mul_left hm

private theorem ctInj (n : ℕ) : Set.InjOn (ctW n) ↑(ctI n) := by
  intro x hx y hy e
  have hxy : ∀ i < n, ctN i x % 2 = ctN i y % 2 := by
    intro i hi
    have h : i ∈ ctW n x ↔ i ∈ ctW n y := by rw [e]
    simp [ctW,hi] at h
    omega
  have hx' := Finset.mem_Ico.mp hx
  have hy' := Finset.mem_Ico.mp hy
  rw [pow_succ] at hx' hy'
  have a := ctDiff n x y hxy
  have b := ctDiff n y x (fun i hi => (hxy i hi).symm)
  by_cases h : x < y
  · have := Nat.le_of_dvd (show 0 < y-x by omega) a
    omega
  by_cases h' : y < x
  · have := Nat.le_of_dvd (show 0 < x-y by omega) b
    omega
  omega

private theorem ctLow (n t : ℕ) (hn : 1 ≤ n) :
    ((ctI n).filter (fun x => ctK n x ≤ t)).card ≤ (t+1)*n^(t+1) := by
  let A := (ctI n).filter (fun x => ctK n x ≤ t)
  have he (x) (hx : x ∈ A) : ctK n x ∈ Finset.range (t+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)
  change A.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise he]
  calc
    _ ≤ ∑ _k ∈ Finset.range (t+1), n^(t+1) := by
      refine Finset.sum_le_sum fun k hk => ?_
      let X := A.filter fun x => ctK n x = k
      have hsub : X.image (ctW n) ⊆ (Finset.range n).powersetCard k := by
        intro w hw
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,(Finset.mem_filter.mp hx).2⟩
      have hi : Set.InjOn (ctW n) ↑X := (ctInj n).mono (fun x hx =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
      have h := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hi, Finset.card_powersetCard, Finset.card_range] at h
      exact h.trans ((Nat.choose_le_pow _ _).trans
        (Nat.pow_le_pow_right hn (Finset.mem_range.mp hk).le))
    _ = _ := by simp

private def ctCount (n r : ℕ) := ((ctI n).filter (fun x => ctY r (ctN n x) = true)).card

private theorem ctBoundAux (transfer : ∀ n h b : ℕ, b < 2 ^ h → ∀ w : ℕ → ℕ,
    let l := ctK h b
    let N := n + h + 2 * 3 ^ l
    (∑ x ∈ (ctI n).filter (fun x => l < ctK n x), w (ctN n x)) ≤ Nat.choose n (l+1) *
      (∑ z ∈ (ctI N).filter (fun z => z % (2^h) = b), w (ctN N z)))
    (t b r : ℕ) (ht : 2 ≤ t) (hb : ctV t b) (hr : r ≤ ctJ t) :
    ctCount (3^t) r + 1 ≤ ctF t b := by
  let n := (3:ℕ)^t
  have hn : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
  have hN : n + ctH t + 2*3^t = ctJ t := by
    have he : 3^(t+1) ≤ ctJ t := by
      dsimp only [ctJ]
      rw [show (9:ℕ)=3^2 by decide, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [ctH,n]
    rw [pow_succ] at he ⊢
    omega
  let w := fun y => if ctY (ctJ t) y = true then (1:ℕ) else 0
  have hu := transfer n (ctH t) b hb.1 w
  dsimp only at hu
  rw [hb.2.2, hN] at hu
  have hsum : (∑ z ∈ (ctI (ctJ t)).filter (fun z => z % (2^(ctH t)) = b), w (ctN (ctJ t) z)) = ctR t b := by
    dsimp only [w,ctR,ctC]
    rw [← Finset.sum_filter, Finset.filter_filter]
    simp
  rw [hsum] at hu
  let X := (ctI n).filter (fun x => ctK n x ≤ t)
  let Y := ((ctI n).filter (fun x => t < ctK n x)).filter (fun x => ctY (ctJ t) (ctN n x) = true)
  have hy : Y.card ≤ n.choose (t+1) * ctR t b := by
    refine le_trans (le_of_eq ?_) hu
    dsimp only [w,Y]
    rw [← Finset.sum_filter]
    simp
  have he : (ctI n).filter (fun x => ctY r (ctN n x) = true) ⊆ X ∪ Y := by
    intro x hx
    obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_union.mpr
    rcases le_or_gt (ctK n x) t with h|h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi,h⟩)
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi,h⟩,ctYmono hr hh⟩)
  have h0 := (Finset.card_le_card he).trans (Finset.card_union_le X Y)
  refine (Nat.add_le_add_right (h0.trans (Nat.add_le_add (ctLow n t hn)
    (hy.trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))))) 1).trans ?_
  change (t+1) * n^(t+1) + n^(t+1) * ctR t b + 1 ≤ (t+2)*n^(t+1)*(1+ctR t b)
  rw [mul_add, mul_one, Nat.add_right_comm]
  have h₁ : (t+1)*n^(t+1) + 1 ≤ (t+2)*n^(t+1) := by
    rw [show t+2=t+1+1 by omega, add_mul (t+1),one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ hn) _
  exact Nat.add_le_add h₁
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega)))

private theorem ctHeight (r : ℕ) : ctD r ≤ 2*r+1 := by
  have hH : ctPeak r ≤ 6^r :=
    Finset.sup_le fun z hz => (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).2
  have h1 : 4*ctPeak r < 3^(2*r+2) := by
    rw [pow_add,pow_mul,mul_comm _ (3^2)]
    exact (Nat.mul_le_mul_left _ (hH.trans (Nat.pow_le_pow_left (show (6:ℕ) ≤ 3^2 by decide) r))).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow' (by omega) h1)

private theorem ctLater (t s : ℕ) (ht : 2 ≤ t) (hs : 2*t+3 ≤ s) :
    12 * ctD (ctJ t) ≤ 3^s := by
  have h₁ : 4 ≤ ctJ t := (show 4 ≤ 9^2 by decide).trans
    (Nat.pow_le_pow_right (by decide) ht)
  have h₂ : ctJ t * 27 ≤ 3^s := by
    dsimp only [ctJ]
    rw [show (9 : ℕ) = 3^2 by decide, show (27 : ℕ) = 3^3 by decide,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) hs
  have h₃ := ctHeight (ctJ t)
  omega

private theorem ctFinish (recover : ∀ n r : ℕ, 12 * ctD r ≤ n →
      n ^ ctD r ≤ (ctCount n r + 1) * (4 * ctD r)^ctD r)
    (transfer : ∀ n h b : ℕ, b < 2 ^ h → ∀ w : ℕ → ℕ,
    let l := ctK h b
    let N := n + h + 2 * 3 ^ l
    (∑ x ∈ (ctI n).filter (fun x => l < ctK n x), w (ctN n x)) ≤ Nat.choose n (l+1) *
      (∑ z ∈ (ctI N).filter (fun z => z % (2^h) = b), w (ctN N z)))
    (t s b c : ℕ) (ht : 2 ≤ t) (hs : 2*t+3 ≤ s) (hb : ctV t b) (hc : ctV s c) :
    let d := ctD (ctJ t)
    let E := Nat.log 3 (ctF s c)
    d ≤ E ∧ (12 * E ≤ 3^t → (3^t)^d ≤ ctF t b * (4*d)^d) := by
  let d := ctD (ctJ t)
  have hcount (v j : ℕ) (hv : t ≤ v) (hj : ctV v j) (hd : 12*d ≤ 3^v) :
      (3^v)^d ≤ ctF v j * (4*d)^d := by
    have hu := ctBoundAux transfer v j (ctJ t) (ht.trans hv) hj
      (Nat.pow_le_pow_right (by decide) hv)
    exact (recover (3^v) (ctJ t) hd).trans (Nat.mul_le_mul_right _ hu)
  have hle : d ≤ Nat.log 3 (ctF s c) := by
    by_cases h : d = 0
    · rw [h]; exact Nat.zero_le _
    have h₁ : 12*d ≤ 3^s := ctLater t s ht hs
    have h₂ : 3^d * (4*d)^d ≤ (3^s)^d := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) d
    have h₃ := h₂.trans (hcount s c (by omega) hc h₁)
    exact Nat.le_log_of_pow_le (by decide)
      (Nat.le_of_mul_le_mul_right h₃ (by positivity))
  exact ⟨hle,fun he => hcount t b le_rfl hb ((Nat.mul_le_mul_left 12 hle).trans he)⟩

theorem Conjectures.Collatz.CensusTwoRows : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun n h b r => ((I n).filter (fun x => x % (2 ^ h) = b ∧ Y r (Tn n x) = true)).card; let J : ℕ → ℕ := fun t => 9 ^ t; let h : ℕ → ℕ := fun t => J t - 3 ^ (t + 1); let V : ℕ → ℕ → Prop := fun t b => b < 2 ^ (h t) ∧ b % 2 = 1 ∧ K (h t) b = t; let R : ℕ → ℕ → ℕ := fun t b => C (J t) (h t) b (J t); let H : ℕ → ℕ := fun r => ((Finset.Icc 3 (6 ^ r)).filter (fun z => P r z = true)).sup (fun z => z); let D : ℕ → ℕ := fun r => Nat.log 3 (4 * H r); let F : ℕ → ℕ → ℕ := fun t b => (t + 2) * (3 ^ t) ^ (t + 1) * (1 + R t b); ∀ t s b c : ℕ, 2 ≤ t → 2 * t + 3 ≤ s → V t b → V s c → let d := D (J t); let E := Nat.log 3 (F s c); d ≤ E ∧ (12 * E ≤ 3 ^ t → (3 ^ t) ^ d ≤ F t b * (4 * d) ^ d))) := by
  classical
  intro T Tn I W K P Y C J h V R H D F t s b c ht hs hb hc
  refine ctFinish ?_ Conjectures.Collatz.CensusPrefixTransfer t s b c ht hs hb hc
  intro n j hj
  by_cases he : ctD j = 0
  · simp only [he, pow_zero, mul_one]
    exact Nat.succ_pos _
  have z : n ^ ctD j ≤ ctCount n j * (4 * ctD j)^ctD j :=
    (Conjectures.Collatz.ScaleProfile n j).2.2 (Nat.pos_of_ne_zero he) hj
  exact z.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
