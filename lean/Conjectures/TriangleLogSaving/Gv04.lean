import Conjectures.TriangleLogSaving.Gv04.Many
import Conjectures.TriangleLogSaving.Gv04.Energy
import Conjectures.TriangleLogSaving.Gv04.Near
import Conjectures.TriangleLogSaving.Gv04.Prices

theorem Conjectures.TriangleLogSaving.Gv04 : (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Z := (n : ℝ) / L^2
let Y := Z * n / (Nat.totient n : ℝ)
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let m := (Finset.range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt L) then (2:ℕ)^j else 0
let hist := fun (S T : Finset ℕ) => ∀ i ∈ Finset.range (2*m),
   (S.filter fun x => x % (2*m)=i).card = (T.filter fun x => x % (2*m)=i).card
let good := fun (l : ℝ) (C : Finset ℕ) =>
   C ⊆ I ∧ ∀ x ∈ C, l < Real.log (n-x).minFac
let count := fun (X S : Finset ℕ) (d : ℤ) =>
    ((X ×ˢ S).filter fun p => (p.2:ℤ)-(p.1:ℤ)=d).card
let agree := fun (X S T : Finset ℕ) =>
   ∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*m ≤ n) →
     count X S (j*m) = count X T (j*m)
let admissible := fun (C : Finset ℕ) =>
  good (Real.sqrt L) C ∧ hist B C ∧ agree A B C ∧
  (∀ x ∈ A, (x+m ∈ B ↔ x+m ∈ C) ∧ (x-m ∈ B ↔ x-m ∈ C))
∀ C : Finset ℕ, admissible C →
 ε*Y ≤ |((A ∩ B).card : ℝ)-((A ∩ C).card : ℝ)| →
let liftSum := fun (S : Finset ℕ) (r : ℕ) =>
   ∑ x ∈ S, if x % (2*m) = r then ((x/(2*m) : ℕ) : ℝ) else 0
c*L*Y ≤ ∑ r ∈ Finset.range (2*m), (liftSum C r - liftSum B r)^2) := by
  intro ε he
  obtain ⟨α,hα,hnear⟩ := LiftM.near ε he
  obtain ⟨k,hk⟩ := LiftM.twins
  refine ⟨ε/2*α^2,by positivity,?_⟩
  apply Filter.eventually_atTop.mp
  filter_upwards [hnear,Filter.eventually_ge_atTop k,LiftM.prices ε he] with n h1 h2 h3
  intro hn _ L Z Y I A B m hist good count agree adm C hc ht liftSum
  obtain ⟨hl,hmx⟩ := h3 hn
  obtain ⟨mp,mj,ml⟩ := SiftU3.mLevel n hn hl
  obtain ⟨h4,h5⟩ := hk n h2 hn
  have lp : 0 < L := zero_lt_one.trans_le hl
  let H := ⌈α * Real.sqrt L⌉₊
  have hclose : ((LiftM.close n m H).card:ℝ) ≤ ε/4 * Y := h1 hn m mp mj
  have hm : ((LiftM.many n m).card:ℝ) ≤ ε/4 * Y := by
    refine le_trans (LiftM.manyBound hn mp ml (n/L^((11:ℝ)/4)) (n/L^((13:ℝ)/4))
      (by positivity) (by positivity) ?_ ?_) hmx
    · exact fun d hd => (le_div_iff₀ (by positivity)).mpr (h4 d hd)
    · exact fun d e hd he' hde => (le_div_iff₀ (by positivity)).mpr (h5 d e hd he' hde)
  have sub : C ⊆ LiftM.SS n := fun x hx => Finset.mem_filter.mpr ⟨hc.1.1 hx,hc.1.2 x hx⟩
  have hY : 0 ≤ Y := by unfold Y Z; positivity
  have hsq : α^2 * L ≤ (H:ℝ)^2 := by
    have hx := pow_le_pow_left₀ (by positivity) (Nat.le_ceil (α * Real.sqrt L)) 2
    rwa [mul_pow,Real.sq_sqrt lp.le] at hx
  apply le_trans _ (LiftM.energy n m H hn mp C sub hc.2.1)
  change ε/2*α^2*L*Y ≤
    (|((A ∩ B).card:ℝ) - ((A ∩ C).card:ℝ)| - (LiftM.close n m H).card -
      (LiftM.many n m).card) * (H:ℝ)^2
  rw [show ε/2*α^2*L*Y = ε/2*Y*(α^2 * L) by ring]
  exact mul_le_mul (by linarith only [ht,hclose,hm]) hsq (by positivity)
    (by linarith only [ht,hclose,hm,mul_nonneg he.le hY])
