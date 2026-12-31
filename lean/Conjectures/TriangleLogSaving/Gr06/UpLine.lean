import Conjectures.TriangleLogSaving.Gr06.BLineSieve
import Conjectures.TriangleLogSaving.Gr05.MomentAux

-- Upper-bound adaptation of our GQ05 and GL06 LineSieve, using our GR05
-- Bank, Slice and MomentAux and kamyururi's SiftGU cost from Gu01 and Gf05.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV
open Crown EngineV SiftGU
open EngineV.LineAux

private theorem prodCost {I : Type} [DecidableEq I] (s : Finset I) (d : I → ℕ)
    (hd : ∀ i ∈ s, 0 < d i) (b : ℝ) (hb : 1 ≤ b) (hc : ∀ i ∈ s, cost (d i) ≤ b) :
    cost (∏ i ∈ s, d i) ≤ b^s.card := by
  induction s using Finset.induction_on with
  | empty => simp [cost]
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    have hs := subset_insert i s
    exact (cost_mul_le (hd i (mem_insert_self _ _)) (prod_pos fun j hj => hd j (hs hj))).trans
      (mul_le_mul (hc i (mem_insert_self _ _))
        (ih (fun j hj => hd j (hs hj)) (fun j hj => hc j (hs hj)))
        (zero_le_one.trans (one_le_cost _)) (zero_le_one.trans hb))

private theorem discCost (F : ℕ) (hf : 0 < F) (hf0 : ∀ p : ℕ, p.Prime → p ≤ 300 → p ∣ F) {J : Type} [DecidableEq J] (R : Finset J) (a : J → ℤ)
    (hm : R.card ≤ 130) (hd : ∀ j ∈ R, ∀ k ∈ R, j ≠ k → a j ≠ a k) :
    ∃ D : ℕ, 0 < D ∧
      (∀ p : ℕ, p.Prime → p ≤ 300 → p ∣ D) ∧
      (∀ j ∈ R, ∀ k ∈ R, j ≠ k → (a j-a k).natAbs ∣ D) ∧
      cost D ^ R.card ≤ cost F^130 *
        (1 + ∑ j ∈ R, ∑ k ∈ R, cost (a j-a k).natAbs ^ (130^3)) := by
  let d := fun i : J × J => (a i.1-a i.2).natAbs
  let s := R.offDiag
  have hp (i : J × J) (hi : i ∈ s) : 0 < d i := by
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hi
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (hd _ hx _ hy hn))
  have hD := prod_pos hp
  refine ⟨_, Nat.mul_pos hf hD, fun p pp h => dvd_mul_of_dvd_left (hf0 p pp h) _,
    fun j hj k hk h => dvd_mul_of_dvd_right (dvd_prod_of_mem d
      (show (j,k) ∈ s from mem_offDiag.mpr ⟨hj,hk,h⟩)) _, ?_⟩
  let f := fun i => cost (d i)
  let S := insert 1 (s.image f)
  obtain ⟨b,hb,hmx⟩ := exists_max_image S id ⟨1,mem_insert_self _ _⟩
  have hb1 : 1 ≤ b := hmx 1 (mem_insert_self _ _)
  have hc := prodCost s d hp b hb1 (fun i hi => hmx _ (mem_insert_of_mem (mem_image_of_mem f hi)))
  have ht : s.card*R.card ≤ 130^3 := by
    have hs : s ⊆ R ×ˢ R := fun i hi => mem_product.mpr
      ⟨(mem_offDiag.mp hi).1,(mem_offDiag.mp hi).2.1⟩
    have hu := card_le_card hs
    rw [card_product] at hu
    exact (Nat.mul_le_mul (hu.trans (Nat.mul_le_mul hm hm)) hm).trans (by decide)
  have hn (i : J × J) : 0 ≤ f i ^ (130^3) := pow_nonneg (zero_le_one.trans (one_le_cost _)) _
  refine (pow_le_pow_left₀ (zero_le_one.trans (one_le_cost _))
    ((cost_mul_le hf hD).trans (mul_le_mul_of_nonneg_left hc
      (zero_le_one.trans (one_le_cost _)))) R.card).trans ?_
  rw [mul_pow, ← pow_mul]
  refine mul_le_mul (pow_le_pow_right₀ (one_le_cost _) hm)
    ((pow_le_pow_right₀ hb1 ht).trans ?_) (pow_nonneg (zero_le_one.trans hb1) _)
    (pow_nonneg (zero_le_one.trans (one_le_cost _)) _)
  rw [← sum_product']
  have sub : s ⊆ R ×ˢ R := fun i hi => mem_product.mpr
    ⟨(mem_offDiag.mp hi).1,(mem_offDiag.mp hi).2.1⟩
  rcases mem_insert.mp hb with rfl | hb
  · rw [one_pow]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => hn i)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  exact (single_le_sum (f := fun j => f j ^ (130^3)) (fun j _ => hn j) (sub hi)).trans
    (le_add_of_nonneg_left zero_le_one)

private theorem upperDensity {N m D : ℕ} (hd : 0 < D) (hm : m ≤ 130)
    (P : Finset ℕ) (hp : P ⊆ (Y N).primesLE) (hb : ∀ p ∈ P, 300 < p)
    (ho : ∀ p ∈ (Y N).primesLE, p ∉ P → p ∣ D) :
    (∏ p ∈ P, (1-(m:ℝ)/p)) * cash N^m ≤ cost D^m := by
  let b := fun p : ℕ => (p:ℝ)/(p-1)
  have hb1 (p : ℕ) (h : p.Prime) : 1 ≤ b p := by
    have : 1 < (p:ℝ) := by exact_mod_cast h.one_lt
    unfold b
    rw [one_le_div (by linarith)]
    linarith
  have hcost : cost D = ∏ p ∈ D.primeFactors, b p := by
    refine prod_congr rfl fun p h => ?_
    have : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt
    unfold b
    rw [show 1 - (p:ℝ)⁻¹ = ((p:ℝ)-1)/p by
      have : 0 < (p:ℝ) := by linarith
      field_simp, inv_div]
  have hsub : (Y N).primesLE \ P ⊆ D.primeFactors := by
    intro p h
    obtain ⟨ha,hc⟩ := mem_sdiff.mp h
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE ha, ho p ha hc,hd.ne'⟩
  have hc : (∏ p ∈ (Y N).primesLE \ P, b p) ≤ cost D := by
    rw [hcost]
    exact prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p h => zero_le_one.trans (hb1 p (Nat.prime_of_mem_primeFactors (hsub h))))
      (fun p h _ => hb1 p (Nat.prime_of_mem_primeFactors h))
  have h0 : 0 ≤ ∏ p ∈ (Y N).primesLE \ P, b p :=
    prod_nonneg fun p h => zero_le_one.trans (hb1 p (Nat.prime_of_mem_primeFactors (hsub h)))
  have ht : (∏ p ∈ P, (1-(m:ℝ)/p)) * (∏ p ∈ P, b p)^m ≤ 1 := by
    rw [← prod_pow, ← prod_mul_distrib]
    apply prod_le_one₀
    · intro p h
      have h1 := hb p h
      exact mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀
        (by exact_mod_cast (show m ≤ p by omega)) (by positivity)))
        (pow_nonneg (zero_le_one.trans (hb1 p (Nat.prime_of_mem_primesLE (hp h)))) _)
    intro p h
    have h1 : 300 < (p:ℝ) := by exact_mod_cast hb p h
    have h2 : (1 + -(1/(p:ℝ))) * b p = 1 := by
      unfold b
      have : 0 < (p:ℝ)-1 := by linarith
      field_simp
      ring
    have h3 := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/(p:ℝ)) by
      have : 0 < (p:ℝ) := by linarith
      linarith [(div_le_iff₀ this).mpr (show (1:ℝ) ≤ 2*p by linarith)]) m
    rw [mul_neg, ← div_eq_mul_one_div, ← sub_eq_add_neg] at h3
    refine (mul_le_mul_of_nonneg_right h3 (pow_nonneg
      (zero_le_one.trans (hb1 p (Nat.prime_of_mem_primesLE (hp h)))) m)).trans ?_
    rw [← mul_pow,h2,one_pow]
  rw [show cash N = (∏ p ∈ P, b p) * ∏ p ∈ (Y N).primesLE \ P, b p by
    rw [mul_comm,prod_sdiff hp]; rfl, mul_pow, ← mul_assoc]
  exact (mul_le_of_le_one_left (pow_nonneg h0 _) ht).trans (pow_le_pow_left₀ h0 hc _)
private theorem err {N k n m : ℕ} (g : Bank N k) (cut : (level N)^4102 ≤ (2:ℝ)^k)
    (hn : n ≤ N) (hm : m ≤ 130) :
    (2*(n:ℝ)/2^k*(level N)^260 + rack N*rack N) * cash N^m ≤ 3*N/level N := by
  have hl := g.lp
  have hr := g.rp
  have hc := g.price.1
  have hp : cash N ^ m ≤ level N ^ 130 :=
    (pow_le_pow_left₀ hc.le g.price.2 m).trans (pow_le_pow_right₀ g.l hm)
  rw [le_div_iff₀ hl, mul_assoc]
  have hx : cash N ^ m * level N ≤ level N ^ 131 := by
    rw [show (131:ℕ) = 130 + 1 by decide,pow_succ]
    gcongr
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  rw [add_mul]
  have ha : 2*(n:ℝ)/2^k*(level N)^260*level N^131 ≤ 2*N := by
    rw [mul_assoc,← pow_add,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul (by gcongr) ((pow_le_pow_right₀ g.l (by decide)).trans cut)
      (by positivity) (by positivity)
  have hb : rack N*rack N*level N^131 ≤ N := by
    have hh : level N^131 ≤ rack N := (pow_le_pow_right₀ g.l (by decide)).trans g.room
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    rw [← sq, ← pow_succ]
    exact g.budget (by decide)
  linarith only [ha,hb]

private theorem upperSift {N k n m : ℕ} (g : Bank N k) (cut : (level N)^4102 ≤ (2:ℝ)^k)
    (hn : n ≤ N) (hm : m ≤ 130)
    (P : Finset ℕ) (hp : P ⊆ (Y N).primesLE) (hb : ∀ p ∈ P, 300 < p)
    (B : ∀ p : ℕ, Finset (ZMod p)) (hc : ∀ p ∈ P, (B p).card = m)
    {D : ℕ} (hd : 0 < D) (ho : ∀ p ∈ (Y N).primesLE, p ∉ P → p ∣ D) :
    (((range n).filter (fun z => ∀ p ∈ P, (z:ZMod p) ∉ B p)).card:ℝ) *
      cash N^m ≤ n * cost D^m + 3*N/level N := by
  let r := fun p : ℕ => (B p).card/(p:ℝ)
  have hr (p : ℕ) (_ : p ∈ P) : 0 ≤ r p := by unfold r; positivity
  have hm' (p : ℕ) (h : p ∈ P) : r p ≤ m/(p:ℝ) :=
    div_le_div_of_nonneg_right (by rw [hc p h]) (by positivity)
  have hw := weighted (range n) P (fun z p => (z:ZMod p) ∈ B p) k g.pos
    (fun _ => 1) n n 0 (rack N) (abs_of_nonneg (by positivity)).le le_rfl g.rp.le r hr
    (by
      intro s hs J
      obtain ⟨_,hqr,hpr⟩ := g.shrunk hp hs
      have ht := (crt s (fun p h => Nat.prime_of_mem_primesLE (hpr h)) B n).trans hqr
      have hj : J = (range n).filter (fun z => ∀ p ∈ s, (z:ZMod p) ∈ B p) := by
        ext; simp [J]
      rw [zero_mul,zero_add,hj]
      unfold r
      exact ⟨ht,by simp only [abs_one]; linarith only [(abs_le.mp ht).2]⟩)
  simp only [sum_const,nsmul_eq_mul,mul_one,zero_add] at hw
  have hcost : (∏ p ∈ P, (1+2*r p)) ≤ level N ^ 260 := by
    refine le_trans ?_ (fee g P hp)
    refine prod_le_prod₀ (fun p h => by have := hr p h; positivity) fun p h => ?_
    have : r p ≤ 130/(p:ℝ) := (hm' p h).trans (by gcongr; exact_mod_cast hm)
    linarith only [this]
  have he := (abs_le.mp hw).2
  have hh := add_le_add (mul_le_mul_of_nonneg_left hcost
    (show (0:ℝ) ≤ 2*n/2^k by positivity)) (mul_le_mul_of_nonneg_right (g.bill hp) g.rp.le)
  have hx : (∏ p ∈ P, (1-r p)) * cash N^m ≤ cost D^m := by
    have hpr : (∏ p ∈ P, (1-r p)) = ∏ p ∈ P, (1-(m:ℝ)/p) := by
      refine prod_congr rfl fun p h => ?_
      unfold r
      rw [hc p h]
    rw [hpr]
    exact upperDensity hd hm P hp hb ho
  have hu := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mp he) (pow_nonneg g.price.1.le m)
  rw [add_mul,mul_assoc] at hu
  refine le_trans ?_ (hu.trans (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    ((mul_le_mul_of_nonneg_right hh (pow_nonneg g.price.1.le m)).trans (err g cut hn hm))))
  apply le_of_eq
  congr 3
  ext
  simp only [mem_filter]

private theorem upLineAux (F : ℕ) (hf : 0 < F) (hf0 : ∀ p : ℕ, p.Prime → p ≤ 300 → p ∣ F) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (J : Type) [DecidableEq J] (R : Finset J) (a : J → ℤ), R.card ≤ 130 →
    (∀ j ∈ R, ∀ k ∈ R, j ≠ k → a j ≠ a k) →
    ((((range N).filter (fun (x : ℕ) => ∀ j ∈ R, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a j)).card:ℝ) *
       cash N^R.card ≤ C*N*(1 + ∑ j ∈ R, ∑ k ∈ R, cost (a j-a k).natAbs ^ (130^3))) := by
  have hh (d k : ℕ) : ∃ C : ℝ, 0 < C ∧ cost d ^ k ≤ C :=
    ⟨_,pow_pos (lt_of_lt_of_le zero_lt_one (one_le_cost d)) k,le_rfl⟩
  obtain ⟨C,hc,hC⟩ := hh F 130
  refine ⟨C+3,add_pos hc (by norm_num),?_⟩
  filter_upwards [LineAux.ready] with N h
  obtain ⟨k,g,cut⟩ := h
  intro J inst R a hm ha
  obtain ⟨D,hd,hs,hdv,hcD⟩ := discCost F hf hf0 R a hm ha
  let P := (Y N).primesLE.filter (fun p => ¬p ∣ D)
  have hp : P ⊆ (Y N).primesLE := filter_subset _ _
  have hb (p : ℕ) (h : p ∈ P) : 300 < p :=
    lt_of_not_ge fun e => (mem_filter.mp h).2 (hs p (Nat.prime_of_mem_primesLE (hp h)) e)
  have ho (p : ℕ) (h : p ∈ (Y N).primesLE) (hn : p ∉ P) : p ∣ D :=
    Classical.byContradiction fun he => hn (mem_filter.mpr ⟨h,he⟩)
  let B := fun p : ℕ => R.image (fun j => -(a j : ZMod p))
  have hB (p : ℕ) (h : p ∈ P) : (B p).card = R.card := by
    apply card_image_of_injOn
    intro j hj i hi e
    by_contra hji
    have hz : ((a j-a i:ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]
      exact neg_injective e
    have hh := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    rw [Int.natAbs_natCast] at hh
    exact (mem_filter.mp h).2 (dvd_trans hh (hdv j hj i hi hji))
  refine le_trans ?_ ((upperSift g cut le_rfl hm P hp hb B hB hd ho).trans ?_)
  · apply mul_le_mul_of_nonneg_right _ (pow_nonneg g.price.1.le _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hx,hj⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    intro p h e
    obtain ⟨j,hj',he⟩ := mem_image.mp e
    apply hj j hj' p (hp h)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_add,Int.cast_natCast, ← he, neg_add_cancel]
  let W := 1 + ∑ j ∈ R, ∑ i ∈ R, cost (a j-a i).natAbs ^ (130^3)
  have hw : 1 ≤ W := le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    pow_nonneg (zero_le_one.trans (one_le_cost _)) _)
  calc
    _ ≤ N*(C*W) + 3*(N:ℝ)*W := add_le_add (mul_le_mul_of_nonneg_left (hcD.trans (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hw))) (by positivity))
      ((div_le_self (by positivity) g.l).trans (le_mul_of_one_le_right (by positivity) hw))
    _ = (C+3)*N*W := by ring

theorem upLine : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (J : Type) [DecidableEq J] (R : Finset J) (a : J → ℤ), R.card ≤ 130 →
    (∀ j ∈ R, ∀ k ∈ R, j ≠ k → a j ≠ a k) →
    ((((range N).filter (fun (x : ℕ) => ∀ j ∈ R, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a j)).card:ℝ) *
       cash N^R.card ≤ C*N*(1 + ∑ j ∈ R, ∑ k ∈ R, cost (a j-a k).natAbs ^ (130^3))) := by
  exact upLineAux _ (Nat.factorial_pos 300) (fun _ h l => Nat.dvd_factorial h.pos l)

end PairV
