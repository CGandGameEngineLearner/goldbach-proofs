import Mathlib
import Conjectures.Oeis.A085044.Layers

/- SPDX-License-Identifier: Apache-2.0 -/

/- ConvertCounts -/

namespace Winter.Convert
open Finset Concrete ThreeShifts

variable {I : Type} [Fintype I] {p : I → ℕ}

def valProd (p : I → ℕ) (e : I → ℕ) : ℕ := ∏ i, p i ^ (e i)

theorem product_pos (pr : ∀ i, Nat.Prime (p i)) (e : I → ℕ) :
    0 < valProd p e :=
  prod_pos (fun i _ => pow_pos (pr i).pos _)

theorem product_factors (pin : Function.Injective p) (pr : ∀ i, Nat.Prime (p i))
    (e : I → ℕ) (j : I) : (valProd p e).factorization (p j) = e j := by
  classical
  unfold valProd
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero (e i) (pr i).ne_zero),
    sum_eq_single_of_mem j (mem_univ j), (pr j).factorization_pow,Finsupp.single_eq_same]
  intro i _ ne
  rw [(pr i).factorization_pow]
  simp [mt (@pin i j) ne]

theorem product_support (pr : ∀ i, Nat.Prime (p i)) (e : I → ℕ) :
    (valProd p e).primeFactors ⊆ univ.image p := by
  intro q hq
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨i,hi,hd⟩ := (hq.prime.dvd_finsetProd_iff (fun i => p i ^ (e i))).mp hd
  exact mem_image.mpr ⟨i,hi,((pr i).eq_one_or_self_of_dvd _ (hq.dvd_of_dvd_pow hd)).resolve_left
    hq.ne_one |>.symm⟩

theorem by_index (pin : Function.Injective p)
    {a : ℕ} (ha : a ≠ 0) (hs : a.primeFactors ⊆ univ.image p) :
    tau a = ∏ i : I, (a.factorization (p i) + 1) := by
  change DivisorCounts.tau a = _
  rw [DivisorCounts.pad ha hs,prod_image pin.injOn]

theorem center_count {n : ℕ} (hn : 0 < n) (F : Frame n)
    (pin : Function.Injective p) (pr : ∀ i, Nat.Prime (p i))
    (inc : ∀ r ∈ F.B, ∃ i, p i = r)
    (e b : I → ℕ) (h : ∀ i, p i ∈ F.B → e i = b i + n.factorization (p i) + 1) :
    let c := valProd p (fun i => e i - b i)
    Even c ∧ n ∣ c ∧ tau (n*c^2) =
      tau n * ∏ i, part F (p i) 0 (e i) (b i) := by
  let c := valProd p (fun i => e i - b i)
  have cp : c ≠ 0 := (product_pos pr _).ne'
  have hf (i : I) : c.factorization (p i) = e i - b i := product_factors pin pr _ _
  have sm (i : I) (hi : p i ∈ F.B) : c.factorization (p i) = n.factorization (p i) + 1 := by
    rw [hf,h i hi]; omega
  have hsub : n.primeFactors ⊆ univ.image p := by
    intro r hr
    obtain ⟨i,rfl⟩ := inc r (F.inc hr)
    exact mem_image_of_mem _ (mem_univ i)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := inc 2 F.two
    have t := sm i (hi.symm ▸ F.two)
    rw [hi] at t
    exact even_iff_two_dvd.mpr ((Nat.prime_two.dvd_iff_one_le_factorization cp).mpr
      (by rw [t]; omega))
  · apply (Nat.factorization_le_iff_dvd hn.ne' cp).mp
    intro q
    by_cases hq : q ∈ n.primeFactors
    · obtain ⟨i,rfl⟩ := inc q (F.inc hq)
      rw [sm i (F.inc hq)]
      omega
    · rw [DivisorCounts.outside hq]
      exact Nat.zero_le _
  · have sub : (n*c^2).primeFactors ⊆ univ.image p := by
      rw [Nat.primeFactors_mul hn.ne' (pow_ne_zero _ cp),Nat.primeFactors_pow c (by decide : 2 ≠ 0)]
      exact union_subset hsub (product_support pr _)
    rw [by_index pin (mul_ne_zero hn.ne' (pow_ne_zero _ cp)) sub,
      by_index pin hn.ne' hsub,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [Nat.factorization_mul hn.ne' (pow_ne_zero _ cp),Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    by_cases hB : p i ∈ F.B
    · simp only [part,hB,true_and,ite_true,sm i hB]
      omega
    · have no : p i ∉ n.primeFactors := fun hu => hB (F.inc hu)
      simp [part,hB,fac,DivisorCounts.outside no,hf i]

theorem end_count {n : ℕ} (F : Frame n)
    (pin : Function.Injective p) (pr : ∀ i, Nat.Prime (p i))
    (e b : I → ℕ) (j : Layer) (ne : j ≠ 0) :
    tau (valProd p (fun i => e i - b i)) = ∏ i, part F (p i) j (e i) (b i) := by
  rw [by_index pin (product_pos pr _).ne' (product_support pr _)]
  refine prod_congr rfl fun i _ => ?_
  rw [product_factors pin pr]
  simp [part,fac,ne]

end Winter.Convert

/- Convert -/

namespace Winter
open Finset Concrete FiveBox Simultaneous FiveBridge
open Winter.Convert

private theorem below_sup {α : Type} [Fintype α] (v : α) (f : α → ℕ) :
    f v < univ.sup f + 1 := Nat.lt_succ_of_le (le_sup (f := f) (mem_univ v))

private theorem positions {n : ℕ} (F : Frame n) (g : Word) (d : Bool) :
    F.shift (node g 0) = F.shift (node g (left d)) + step F.r d * F.D g ∧
    F.shift (node g (right d)) = F.shift (node g 0) + step F.r d * F.D g := by
  constructor
  · have h : (height F.r (left d) : ℤ) + step F.r d = F.r := by
      exact_mod_cast (show height F.r (left d) + step F.r d = F.r from heightL F.r F.hr d)
    apply Int.ofNat_inj.mp
    push_cast
    linear_combination -(F.line g (left d)) - (F.D g : ℤ) * h
  · have h : (height F.r (right d) : ℤ) = (F.r : ℤ) + step F.r d := by
      exact_mod_cast (show height F.r (right d) = F.r + step F.r d from heightR F.r d)
    apply Int.ofNat_inj.mp
    push_cast
    linear_combination F.line g (right d) + (F.D g : ℤ) * h

set_option maxHeartbeats 800000 in
theorem convert_data {n : ℕ} (hn : 0 < n) (F : Frame n) (I : Type) [Fintype I]
    (p : I → ℕ) (pin : Function.Injective p) (pr : ∀ t, Nat.Prime (p t))
    (inc : ∀ r ∈ F.B, ∃ t, p t = r) (ir : ∃ t, p t = F.r)
    (iq : ∀ b, ∃ t, p t = F.q b)
    (E : I → Node → ℕ) (C : I → Word → Bool → ℕ)
    (local_e : ∀ t, ∃ a : ℕ, ∀ v, Exact (p t) (E t v) (a + F.shift v))
    (pref : ∀ g d, (∏ t : I, (p t)^(C t g d)) = step F.r d * F.D g)
    (fits : ∀ t g d (i : Layer), i = 0 ∨ i = left d ∨ i = right d →
      C t g d ≤ E t (node g i))
    (orig : ∀ t, p t ∈ F.B → ∀ g d, E t (node g 0) = C t g d + n.factorization (p t) + 1)
    (U W x y : ℕ) (label : Word → Triplet)
    (cen : ∀ g d, amount F p E C g d 0 * 3^(12336+cnt (F.z g)) =
      (U*x) * 3^(eps d+2*(label g).1.val))
    (sides : ∀ g d, amount F p E C g d (left d) * amount F p E C g d (right d) *
      2^(12336+2*cnt (F.z g)) = W*y*2^(gap g d + 2*atEnd (label g) d)) :
    Nonempty (Reduction.LocalData (words F.z) n U W x y label) := by

  classical
  let S := univ.image p
  have mem (i : I) : p i ∈ S := mem_image_of_mem _ (mem_univ i)
  have included (q : ℕ) (hq : q ∈ F.B) : q ∈ S := by
    obtain ⟨t,rfl⟩ := inc q hq
    exact mem t
  have away (q : ℕ) (hq : q.Prime) (notS : q ∉ S) (J : Finset Node) : J.card < q := by
    refine (card_le_univ J).trans_lt (F.away q hq (fun h => notS (included q h)) ?_ ?_)
    · obtain ⟨t,ht⟩ := ir
      exact fun eq => notS ((ht.trans eq.symm) ▸ mem t)
    · intro b
      obtain ⟨t,ht⟩ := iq b
      exact fun eq => notS ((ht.trans eq.symm) ▸ mem t)
  let _ : Nonempty I := ⟨ir.choose⟩
  let inv := Function.invFun p
  have back_p (t : I) : inv (p t) = t := Function.leftInverse_invFun pin t
  choose a ha using local_e
  let target := fun (v : Node) (q : ℕ) => E (inv q) v
  let cutoff := fun q => (univ.sup (fun v => target v q)) + 1
  have exact_at (v : Node) (q : ℕ) (hq : q ∈ S) :
      Exact q (target v q) (a (inv q)+F.shift v) := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp hq
    unfold target
    rw [back_p]
    exact ha t v
  let remain := fun (g : Word) (d : Bool) (j : Layer) =>
    valProd p (fun i => E i (node g j) - C i g d)
  have split_at (g : Word) (d : Bool) (j : Layer)
      (hit : j = 0 ∨ j = left d ∨ j = right d) :
      SieveStart.moduli S (target (node g j)) = step F.r d * F.D g * remain g d j := by
    unfold SieveStart.moduli S remain valProd
    rw [prod_image pin.injOn,← pref,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    unfold target
    rw [back_p,← pow_add,Nat.add_sub_of_le (fits i g d j hit)]
  have middle (g : Word) (d : Bool) :
      Even (remain g d 0) ∧ n ∣ remain g d 0 ∧
      ThreeShifts.tau (n*(remain g d 0)^2) = ThreeShifts.tau n * amount F p E C g d 0 :=
    center_count hn F pin pr inc (fun i => E i (node g 0)) (fun i => C i g d)
      (fun i hi => orig i hi g d)
  have edge (g : Word) (d : Bool) (j : Layer) (nz : j ≠ 0) :
      ThreeShifts.tau (remain g d j) = amount F p E C g d j :=
    end_count F pin pr (fun i => E i (node g j)) (fun i => C i g d) j nz
  refine ⟨{
    shift := F.shift
    different := F.inj
    S := S
    primes := ?_
    contains := fun q hq h => included q (F.inc (Nat.mem_primeFactors.mpr ⟨hq,h,hn.ne'⟩))
    away := away
    m := cutoff
    a := fun q => a (inv q)
    e := target
    bd := fun v q _ => below_sup v (fun u => target u q)
    lo := fun v q hq => (exact_at v q hq).1
    hi := fun v q hq => (exact_at v q hq).2
    D := fun g d => step F.r d * F.D g
    L := fun g d => remain g d (left d)
    C := fun g d => remain g d 0
    R := fun g d => remain g d (right d)
    pd := ?_
    even := fun g d => (middle g d).1
    mult := fun g d => (middle g d).2.1
    xl := ?_
    xr := ?_
    jl := ?_
    jc := ?_
    jr := ?_
    central := ?_
    sides := ?_
  }⟩
  · intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact pr i
  · intro g d
    apply Nat.mul_pos _ (F.pos g)
    cases d
    · exact F.rp.pos
    · exact Nat.one_pos
  · intro g d
    rw [center_eq,left_eq]
    exact (positions F g d).1
  · intro g d
    rw [center_eq,right_eq]
    exact (positions F g d).2
  · intro g d
    rw [left_eq]
    exact split_at g d _ (Or.inr (Or.inl rfl))
  · intro g d
    rw [center_eq]
    exact split_at g d _ (Or.inl rfl)
  · intro g d
    rw [right_eq]
    exact split_at g d _ (Or.inr (Or.inr rfl))
  · intro g d
    rw [(middle g d).2.2,mul_assoc,mul_assoc]
    exact congrArg (ThreeShifts.tau n * ·) (cen g d)
  · intro g d
    rw [edge g d (left d) (by cases d <;> decide),
        edge g d (right d) (by cases d <;> decide),gap_eq]
    exact sides g d

end Winter

/- AssembleBase -/

namespace Winter.Assembly
open Finset Concrete FiveBox Simultaneous FiveBridge

variable {n : ℕ}

abbrev Index (F : Frame n) := ↥F.B ⊕ Unit ⊕ Blocks ⊕ ↥(pool F) ⊕ Node

structure Spare (F : Frame n) where
  s : Node → ℕ
  inj : Function.Injective s
  pr : ∀ v, (s v).Prime
  nB : ∀ v, s v ∉ F.B
  nr : ∀ v, s v ≠ F.r
  nq : ∀ v b, s v ≠ F.q b
  nR : ∀ v (p : ↥(pool F)), p.val ≠ s v
  big : ∀ v u, F.shift u+1 < s v

private theorem below {α : Type} [Fintype α] (f : α → ℕ) (i : α) : f i ≤ univ.sup f :=
  le_sup (f := f) (mem_univ i)

private theorem avoid {p : ℕ} (U V : Finset ℕ) (h : p ∉ U ∪ V) (q : ↥V) : q.val ≠ p := by
  intro e
  exact h (mem_union_right _ (e ▸ q.property))

theorem has_spare (F : Frame n) : Nonempty (Spare F) := by
  let U := F.B ∪ {F.r} ∪ univ.image F.q ∪ pool F
  let N := max (U.sup id) (univ.sup (fun u => F.shift u + 1))
  obtain ⟨s,hi,hp,large⟩ := newPrimes Node N
  have out (v : Node) : s v ∉ U := by
    intro h
    have le : s v ≤ U.sup id := le_sup (f := id) h
    exact not_le_of_gt (large v) (le.trans (le_max_left _ _))
  refine ⟨⟨s,hi,hp,?_,?_,?_,?_,?_⟩⟩
  · intro v h
    exact out v (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
  · intro v h
    exact out v (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_singleton.mpr h))))
  · intro v b h
    exact out v (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨b,mem_univ _,h.symm⟩)))
  · intro v
    exact avoid (F.B ∪ {F.r} ∪ univ.image F.q) (pool F) (out v)
  · intro v u
    exact lt_of_le_of_lt ((below (fun v => F.shift v + 1) u).trans (le_max_right _ _)) (large v)

variable (F : Frame n) (T : Spare F)

def primes : Index F → ℕ :=
  Sum.elim Subtype.val (Sum.elim (fun _ => F.r)
    (Sum.elim F.q (Sum.elim Subtype.val T.s)))

private theorem in_some {α : Type} [Fintype α] (R : α → Finset ℕ)
    (p : ↥(univ.biUnion R)) : ∃ g, p.val ∈ R g := by
  obtain ⟨g,_,h⟩ := mem_biUnion.mp p.property
  exact ⟨g,h⟩

theorem pool_row (p : ↥(pool F)) : ∃ g, p.val ∈ F.R g :=
  in_some F.R p

theorem separates (p : ↥(pool F)) :
    p.val ∉ F.B ∧ p.val ≠ F.r ∧ ∀ b, p.val ≠ F.q b := by
  obtain ⟨g,h⟩ := pool_row F p
  exact F.sep g p h

private theorem combine {α β : Type} {f : α → ℕ} {g : β → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (sep : ∀ a b, f a ≠ g b) : Function.Injective (Sum.elim f g) := by
  rintro (a|b) (c|d) eq
  · exact congrArg Sum.inl (hf eq)
  · exact (sep a d eq).elim
  · exact (sep c b eq.symm).elim
  · exact congrArg Sum.inr (hg eq)

theorem primes_inj : Function.Injective (primes F T) := by
  unfold primes
  refine combine Subtype.val_injective (combine (fun _ _ _ => Subsingleton.elim _ _)
    (combine F.iq (combine Subtype.val_injective T.inj ?_) ?_) ?_) ?_
  · exact fun p v => T.nR v p
  · rintro b (p|v)
    · exact Ne.symm ((separates F p).2.2 b)
    · exact Ne.symm (T.nq v b)
  · rintro _ (b|p|v)
    · exact ne_of_lt (lt_of_le_of_lt (by omega : F.r ≤ 2*F.r) (F.lq b))
    · exact Ne.symm ((separates F p).2.1)
    · exact Ne.symm (T.nr v)
  · rintro p (_|b|q|v) eq
    · exact F.noR ((show p.val = F.r from eq) ▸ p.property)
    · exact F.noQ b ((show p.val = F.q b from eq) ▸ p.property)
    · exact (separates F q).1 ((show p.val = q.val from eq) ▸ p.property)
    · exact T.nB v ((show p.val = T.s v from eq) ▸ p.property)

theorem primes_ok : ∀ i, Nat.Prime (primes F T i) := by
  rintro (p|_|b|q|v)
  · exact F.pr p p.property
  · exact F.rp
  · exact F.pq b
  · obtain ⟨g,h⟩ := pool_row F q
    exact F.rprime g q h
  · exact T.pr v

theorem index_prod (f : Index F → ℕ) :
    (∏ i, f i) = (∏ p : ↥F.B, f (.inl p)) * (f (.inr (.inl ())) *
      ((∏ b : Blocks, f (.inr (.inr (.inl b)))) *
      ((∏ q : ↥(pool F), f (.inr (.inr (.inr (.inl q))))) *
       ∏ v : Node, f (.inr (.inr (.inr (.inr v))))))) := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [Fintype.prod_unique, default]

end Winter.Assembly

/- AssemblePowers -/

namespace Winter.Assembly
open Finset Concrete FiveBox Simultaneous FiveBridge

variable {n : ℕ}

variable (F : Frame n) {H x y : ℕ} {label : Word → Triplet} (G : Budget F H x y label)

def qval (b : Blocks) (v : Node) := F.u b (fill v) + F.bit b (fill v) v.1

theorem q_exact (b : Blocks) (v : Node) : Exact (F.q b) (qval F b v) (F.shift v) := by
  have h := F.localQ b (fill v) v.1
  rw [back] at h
  exact h

private theorem unique_exp {p a b u : ℕ} (ha : Exact p a u) (hb : Exact p b u) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (ha.2 (dvd_trans (pow_dvd_pow p h) hb.1)).elim
  · exact h
  · exact (hb.2 (dvd_trans (pow_dvd_pow p h) ha.1)).elim

theorem q_node (b : Blocks) (g : Word) (i : Layer) :
    qval F b (node g i) = F.u b g + F.bit b g i :=
  unique_exp (q_exact F b (node g i)) (F.localQ b g i)

def powers : Index F → Node → ℕ :=
  Sum.elim (fun p v => if v.1 = 0 then n.factorization p.val + 1 else 0)
    (Sum.elim (fun _ v => rowExtra v.1)
      (Sum.elim (qval F)
        (Sum.elim (fun p => G.E p.val) (fun v u => if u = v then G.f v else 0))))

def charge : Index F → Word → Bool → ℕ :=
  Sum.elim (fun _ _ _ => 0)
    (Sum.elim (fun _ _ d => rCut d)
      (Sum.elim (fun b g _ => F.u b g)
        (Sum.elim (fun p g _ => debit F p.val g) (fun _ _ _ => 0))))

private theorem select_over (S : Finset ℕ) (P : ℕ → Prop) (h : ∀ q ∈ S, P q) (q : ↥S) :
    P q.val := h q.val q.property

theorem local_exp (T : Spare F) : ∀ i, ∃ a : ℕ,
    ∀ v, Exact (primes F T i) (powers F G i v) (a+F.shift v) := by
  rintro (p|_|b|q|v)
  · exact F.localB p p.property
  · exact F.localR
  · refine ⟨0,fun v => ?_⟩
    rw [zero_add]
    exact q_exact F b v
  · exact select_over (pool F) (fun r => ∃ a : ℕ,
      ∀ v, Exact r (G.E r v) (a+F.shift v)) G.high q
  · exact fresh_profile F.shift F.inj v (T.s v) (T.pr v) (T.big v) (G.f v)

theorem origin (T : Spare F) : ∀ t, primes F T t ∈ F.B → ∀ g d,
    powers F G t (node g 0) = charge F t g d + n.factorization (primes F T t) + 1 := by
  rintro (p|_|b|q|v) h
  · intro g d
    change (if (0 : Layer) = 0 then n.factorization p.val + 1 else 0) =
      0 + n.factorization p.val + 1
    rw [ite_eq_left rfl,zero_add]
  · exact (F.noR h).elim
  · exact (F.noQ b h).elim
  · exact ((separates F q).1 h).elim
  · exact (T.nB v h).elim

private theorem rcost (d : Bool) (j : Layer)
    (hit : j = 0 ∨ j = left d ∨ j = right d) : rCut d ≤ rowExtra j := by
  rcases hit with rfl|rfl|rfl <;> cases d <;> decide

theorem charge_fits : ∀ t g d (j : Layer), j = 0 ∨ j = left d ∨ j = right d →
    charge F t g d ≤ powers F G t (node g j) := by
  rintro (p|_|b|q|v) g d j h
  · exact Nat.zero_le _
  · exact rcost d j h
  · change F.u b g ≤ qval F b (node g j)
    rw [q_node]
    exact Nat.le_add_right _ _
  · change debit F q.val g ≤ G.E q.val (node g j)
    unfold debit
    split
    next h => exact G.fits g q.val h j
    next _ => exact Nat.zero_le _
  · exact Nat.zero_le _

end Winter.Assembly

/- AssembleTerms -/

namespace Winter.Assembly
open Finset Concrete FiveBox Simultaneous FiveBridge

variable {n : ℕ}

variable (F : Frame n) {H x y : ℕ} {label : Word → Triplet} (G : Budget F H x y label)

private theorem sump (U : Finset ℕ) (f : ℕ → ℕ) :
    (∏ q : ↥U, f q.val) = ∏ q ∈ U, f q := by
  exact prod_attach U f

private theorem prune (U V : Finset ℕ) (sub : V ⊆ U) :
    (∏ p : ↥U, p.val ^ (if p.val ∈ V then 1 else 0 : ℕ)) = ∏ p ∈ V, p := by
  rw [sump U (fun q => q ^ (if q ∈ V then 1 else 0 : ℕ))]
  have h := prod_subset sub (f := fun q => q ^ (if q ∈ V then 1 else 0 : ℕ))
    (fun q _ hq => by rw [ite_eq_right hq,pow_zero])
  rw [← h]
  exact prod_congr rfl fun p hp => by rw [ite_eq_left hp,pow_one]

private theorem row_sub {α : Type} [Fintype α] (R : α → Finset ℕ) (g : α) :
    R g ⊆ univ.biUnion R :=
  fun _ h => mem_biUnion.mpr ⟨g,mem_univ g,h⟩

theorem prefactor (T : Spare F) (g : Word) (d : Bool) :
    (∏ t : Index F, primes F T t ^ (charge F t g d)) = step F.r d * F.D g := by
  rw [index_prod]
  have rm : (∏ p : ↥(pool F), p.val ^ debit F p.val g) = ∏ p ∈ F.R g, p :=
    prune (pool F) (F.R g) (row_sub F.R g)
  have rs : F.r ^ rCut d = step F.r d := by cases d <;> simp [rCut,step]
  simp only [primes,charge,Sum.elim_inl,Sum.elim_inr,pow_zero,prod_const_one,
    one_mul,mul_one,rm,rs]
  rw [F.decomp]

private theorem focus {α : Type} [Fintype α] [DecidableEq α] (i : Layer) (v : α) (f : α → ℕ) :
    (∏ u, fac i (if v = u then f u else 0)) = fac i (f v) := by
  rw [prod_eq_single_of_mem v (mem_univ _),ite_eq_left rfl]
  intro u _ h
  rw [ite_eq_right h.symm]
  unfold fac
  split <;> rfl

theorem budget_part (T : Spare F) (g : Word) (i : Layer) :
    (∏ p : ↥(pool F), part F p.val i (G.E p.val (node g i)) (debit F p.val g)) *
    (∏ v : Node, part F (T.s v) i (if node g i = v then G.f v else 0) 0) =
    funded F G.E G.f g i := by
  classical
  unfold funded
  apply congrArg₂ (· * ·)
  · refine Eq.trans ?_ (sump (pool F) (fun p => fac i (G.E p (node g i) - debit F p g)))
    refine prod_congr rfl fun p _ => ?_
    exact ite_eq_right (fun h => (separates F p).1 h.1)
  · refine Eq.trans ?_ (focus i (node g i) G.f)
    refine prod_congr rfl fun v _ => ?_
    by_cases h : node g i = v <;> simp only [part,T.nB v,false_and,ite_false,Nat.sub_zero,h,ite_true]

end Winter.Assembly

/- Assemble -/

namespace Winter.Assembly
open Finset Concrete FiveBox Simultaneous FiveBridge

variable {n : ℕ}

variable (F : Frame n) {H x y : ℕ} {label : Word → Triplet} (G : Budget F H x y label)

private theorem base_value (i : Layer) :
    (∏ p : ↥F.B, part F p.val i (if i = 0 then n.factorization p.val + 1 else 0) 0) =
      if i = 0 then 3^F.B.card else 1 := by
  by_cases h : i = 0
  · rw [ite_eq_left h]
    have he : (∏ _ : ↥F.B, (3:ℕ)) = 3^F.B.card := by
      rw [prod_const,card_univ,Fintype.card_coe]
    refine Eq.trans ?_ he
    exact prod_congr rfl (fun p _ => ite_eq_left ⟨p.property,h⟩)
  · simp only [part,h,and_false,ite_false,fac,Nat.sub_zero,zero_add,prod_const_one]

private theorem q_value (g : Word) (i : Layer) :
    (∏ b : Blocks, part F (F.q b) i (qval F b (node g i)) (F.u b g)) =
      ∏ b : Blocks, fac i (F.bit b g i) := by
  refine prod_congr rfl fun b _ => ?_
  simp only [q_node,part,F.noQ b,false_and,ite_false,Nat.add_sub_cancel_left]

theorem pieces (T : Spare F) (g : Word) (d : Bool) (i : Layer) :
    amount F (primes F T) (powers F G) (charge F) g d i =
    (if i = 0 then 3^F.B.card else 1) * (fac i (rowExtra i - rCut d) *
      ((∏ b : Blocks, fac i (F.bit b g i)) * funded F G.E G.f g i)) := by
  have fst : (node g i).1 = i := rfl
  unfold amount
  rw [index_prod]
  simp only [primes,powers,charge,Sum.elim_inl,Sum.elim_inr,fst]
  rw [base_value,q_value,budget_part]
  rw [part,ite_eq_right (show ¬(F.r ∈ F.B ∧ i = 0) from fun h => F.noR h.1)]

theorem middle (T : Spare F) (g : Word) (d : Bool) :
    amount F (primes F T) (powers F G) (charge F) g d 0 =
    3^F.B.card * 3^(eps d) * funded F G.E G.f g 0 := by
  have r : fac 0 (rowExtra 0 - rCut d) = 3^(eps d) := by cases d <;> decide
  have q : (∏ b : Blocks, fac 0 (F.bit b g 0)) = 1 := by
    exact prod_eq_one (fun b _ => by rw [F.zero]; rfl)
  rw [pieces,ite_eq_left rfl,r,q,one_mul,mul_assoc]

private theorem outer (T : Spare F) (g : Word) (d : Bool) (i : Layer) (ne : i ≠ 0)
    (diff : rowExtra i = rCut d) :
    amount F (primes F T) (powers F G) (charge F) g d i =
      (∏ b : Blocks, (F.bit b g i+1)) * funded F G.E G.f g i := by
  rw [pieces,ite_eq_right ne,diff,Nat.sub_self]
  simp only [fac,ne,ite_false,zero_add,one_mul]

theorem margins (T : Spare F) (g : Word) (d : Bool) :
    amount F (primes F T) (powers F G) (charge F) g d (left d) *
    amount F (primes F T) (powers F G) (charge F) g d (right d) =
      funded F G.E G.f g (left d) * funded F G.E G.f g (right d) *
        (∏ b : Blocks, qb g b d) := by
  rw [outer F G T g d (left d) (by cases d <;> decide) (by cases d <;> decide),
      outer F G T g d (right d) (by cases d <;> decide) (by cases d <;> decide)]
  have q : (∏ b : Blocks, (F.bit b g (left d)+1)) * (∏ b : Blocks, (F.bit b g (right d)+1)) =
      ∏ b : Blocks, qb g b d := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun b _ => F.bits b g d
  rw [← q,mul_mul_mul_comm,mul_comm]

end Winter.Assembly

namespace Winter
open Finset Concrete FiveBox Simultaneous FiveBridge Assembly

theorem use_budget {n : ℕ} (hn : 0 < n) (F : Frame n) {H x y : ℕ}
    {label : Word → Triplet} (G : Budget F H x y label) :
    Nonempty (Reduction.LocalData (words F.z) n (u0 F.B.card H 113072 12336)
      (w0 H 113072 12336 512) x y label) := by
  obtain ⟨T⟩ := has_spare F
  refine convert_data hn F (Index F) (primes F T) (primes_inj F T) (primes_ok F T)
    (fun p hp => ⟨.inl ⟨p,hp⟩,rfl⟩) ⟨.inr (.inl ()),rfl⟩
    (fun b => ⟨.inr (.inr (.inl b)),rfl⟩)
    (powers F G) (charge F) (local_exp F G T) (prefactor F T)
    (charge_fits F G) (origin F G T)
    (u0 F.B.card H 113072 12336) (w0 H 113072 12336 512) x y label ?_ ?_
  · intro g d
    rw [Assembly.middle]
    exact G.cen g d
  · intro g d
    rw [margins]
    exact G.ends g d

end Winter
