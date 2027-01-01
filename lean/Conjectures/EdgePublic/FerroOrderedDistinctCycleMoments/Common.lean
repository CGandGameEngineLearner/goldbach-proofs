import Mathlib

/-
Foundational definitions and identities for the spin-1/2 Heisenberg ferromagnet
on the 3D periodic torus, matching the statement of
Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.
Adapted from the random-loop formulation in EDGE-Public
(quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

lemma g_one_zpow {G : Type*} [Group G] (n : ℤ) : (1 : G) ^ n = 1 := one_zpow n
lemma g_zpow_mul {G : Type*} [Group G] (a : G) (m n : ℤ) : a ^ (m * n) = (a ^ m) ^ n := zpow_mul a m n
lemma g_zpow_add {G : Type*} [Group G] (a : G) (m n : ℤ) : a ^ (m + n) = a ^ m * a ^ n := zpow_add a m n
lemma g_zpow_add_one {G : Type*} [Group G] (a : G) (n : ℤ) : a ^ (n + 1) = a ^ n * a := zpow_add_one a n
lemma g_zpow_sub_one {G : Type*} [Group G] (a : G) (n : ℤ) : a ^ (n - 1) = a ^ n * a⁻¹ := zpow_sub_one a n
lemma r_zpow_neg (a : ℝ) (n : ℤ) : a ^ (-n) = (a ^ n)⁻¹ := zpow_neg a n
lemma r_zpow_neg_one (a : ℝ) : a ^ (-1 : ℤ) = a⁻¹ := zpow_neg_one a

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

abbrev Tor (l : ℕ) := Fin 3 → ZMod (l + 3)
abbrev Edge (l : ℕ) := Tor l × Fin 3

def Vol (l : ℕ) : ℕ := (l + 3) ^ 3

def tip {l : ℕ} (e : Edge l) : Tor l :=
  fun i => e.1 i + if i = e.2 then 1 else 0

def edgeSwap {l : ℕ} (e : Edge l) : Perm (Tor l) :=
  Equiv.swap e.1 (tip e)

def net {l n : ℕ} (e : Fin n → Edge l) : Perm (Tor l) :=
  (List.finRange n).foldl (fun (a : Perm (Tor l)) i => a.trans (edgeSwap (e i))) 1

def len {l : ℕ} (σ : Perm (Tor l)) (x : Tor l) : ℕ :=
  ((List.range (Vol l + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x))).headD 0

def wt {l : ℕ} (h : ℝ) (σ : Perm (Tor l)) : ℝ :=
  ∏ x : Tor l, (2 * Real.cosh (h * (len σ x : ℝ) / 2)) ^ ((1 : ℝ) / len σ x)

def tot (l : ℕ) (β : ℝ) (f : Perm (Tor l) → ℝ) : ℝ :=
  ∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) * (∑ e : Fin n → Edge l, f (net e))

def av (l : ℕ) (β h : ℝ) (f : Perm (Tor l) → ℝ) : ℝ :=
  tot l β (fun σ => wt h σ * f σ) / tot l β (wt h)

def press (β h : ℝ) (l : ℕ) : ℝ :=
  Real.log (tot l β (wt h)) / (Vol l : ℝ) - 3 * β / 2

def mag (β m : ℝ) : Prop :=
  ∃ P : ℝ → ℝ,
    (∀ h, Tendsto (press β h) atTop (nhds (P h))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d → |(P h - P 0) / h - m| < ε)

def same {l : ℕ} (σ : Perm (Tor l)) (x y : Tor l) : Prop :=
  ∃ j : ℕ, (σ ^ j) x = y

lemma card_tor (l : ℕ) : Fintype.card (Tor l) = Vol l := by
  simp [Tor, Vol, ZMod.card]

lemma vol_pos (l : ℕ) : 0 < Vol l := by
  unfold Vol; positivity

lemma card_edge (l : ℕ) : Fintype.card (Edge l) = 3 * Vol l := by
  rw [Fintype.card_prod, card_tor, Fintype.card_fin]; ring

lemma tip_ne {l : ℕ} (e : Edge l) : tip e ≠ e.1 := by
  intro h
  have hi := congrFun h e.2
  simp [tip] at hi
  have : (1 : ZMod (l + 3)) ≠ 0 := by
    have : Fact (1 < l + 3) := ⟨by omega⟩
    exact one_ne_zero
  exact this hi

lemma net_zero {l : ℕ} (e : Fin 0 → Edge l) : net e = 1 := by
  simp [net]

lemma net_snoc {l n : ℕ} (e : Fin n → Edge l) (a : Edge l) :
    net (Fin.snoc e a) = (net e).trans (edgeSwap a) := by
  unfold net
  have h : List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
    rw [List.finRange_succ_last]
  rw [h, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma net_cons {l n : ℕ} (a : Edge l) (e : Fin n → Edge l) :
    net (Fin.cons a e) = (edgeSwap a).trans (net e) := by
  unfold net
  have h : List.finRange (n + 1) = 0 :: (List.finRange n).map Fin.succ := by
    rw [List.finRange_succ]
  rw [h, List.foldl_cons, List.foldl_map]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hf : ∀ (xs : List (Fin n)) (p q : Perm (Tor l)),
      xs.foldl (fun acc i => acc.trans (edgeSwap (e i))) (p.trans q) =
      p.trans (xs.foldl (fun acc i => acc.trans (edgeSwap (e i))) q) := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons x xs ih =>
      intro p q
      simp only [List.foldl_cons]
      rw [show (p.trans q).trans (edgeSwap (e x)) = p.trans (q.trans (edgeSwap (e x))) by
        ext z; rfl]
      exact ih p _
  exact hf (List.finRange n) ((1 : Perm (Tor l)).trans (edgeSwap a)) 1

lemma net_rev {l n : ℕ} (e : Fin n → Edge l) :
    net (fun i => e i.rev) = (net e)⁻¹ := by
  induction n with
  | zero => simp [net]
  | succ n ih =>
    have h1 : (fun i : Fin (n + 1) => e i.rev) =
        Fin.snoc (fun j : Fin n => e j.rev.succ) (e 0) := by
      funext i
      cases i using Fin.lastCases with
      | last => simp
      | cast j => simp [Fin.rev_castSucc]
    have h2 : e = Fin.cons (e 0) (fun k : Fin n => e k.succ) := by
      funext i; cases i using Fin.cases <;> simp
    have hsub := ih (fun k : Fin n => e k.succ)
    rw [h1, net_snoc, show (fun j : Fin n => e j.rev.succ) = (fun j : Fin n => (fun k : Fin n => e k.succ) j.rev) from rfl,
      hsub, h2, net_cons]
    ext x
    simp [Equiv.trans_apply, Perm.inv_def, edgeSwap]

lemma net_eq_prod {l n : ℕ} (e : Fin n → Edge l) :
    net e = ((List.finRange n).map (fun i => edgeSwap (e i))).reverse.prod := by
  induction n with
  | zero => simp [net]
  | succ n ih =>
    have h : e = Fin.snoc (Fin.init e) (e (Fin.last n)) := (Fin.snoc_init_self e).symm
    conv_lhs => rw [h, net_snoc]
    conv_rhs => rw [List.finRange_succ_last, List.map_append, List.map_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.prod_cons]
    rw [List.map_map, ih (Fin.init e)]
    ext x
    simp only [Equiv.trans_apply, Perm.mul_apply, Fin.init]
    rfl

lemma same_iff_sameCycle {l : ℕ} (σ : Perm (Tor l)) (x y : Tor l) :
    same σ x y ↔ σ.SameCycle x y := by
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, by simp⟩
  · rintro ⟨j, rfl⟩
    have hord := isOfFinOrder_of_finite σ
    have ho : 0 < orderOf σ := hord.orderOf_pos
    let m : ℕ := (j % (orderOf σ : ℤ)).toNat
    refine ⟨m, ?_⟩
    have hm : (m : ℤ) = j % (orderOf σ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg j (by exact_mod_cast ho.ne'))
    have hq : σ ^ (m : ℤ) = σ ^ j := by
      rw [hm]
      have hd := Int.emod_add_mul_ediv j (orderOf σ : ℤ)
      calc σ ^ (j % (orderOf σ : ℤ))
          = σ ^ (j % (orderOf σ : ℤ)) * (σ ^ orderOf σ) ^ (j / (orderOf σ : ℤ)) := by
              rw [pow_orderOf_eq_one, g_one_zpow, mul_one]
        _ = σ ^ (j % (orderOf σ : ℤ) + (orderOf σ : ℤ) * (j / (orderOf σ : ℤ))) := by
              rw [← zpow_natCast, ← g_zpow_mul, ← g_zpow_add]
        _ = σ ^ j := by rw [hd]
    rw [← zpow_natCast, hq]

lemma minimalPeriod_pos_le {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) (x : X) :
    0 < Function.minimalPeriod σ x ∧ Function.minimalPeriod σ x ≤ Fintype.card X := by
  have hfin : IsPeriodicPt σ (orderOf σ) x := by
    simp [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow, pow_orderOf_eq_one]
  have hpos : 0 < Function.minimalPeriod σ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf σ, (isOfFinOrder_of_finite σ).orderOf_pos, hfin⟩
  have hle : Function.minimalPeriod σ x ≤ Fintype.card X := by
    let f : Fin (Function.minimalPeriod σ x) → X := fun i => (σ ^ i.val) x
    have hinj : Function.Injective f := by
      intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · have hp : (σ ^ (j.val - i.val)) x = x := by
          apply (σ ^ i.val).injective
          rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
          exact hij.symm
        have hper : IsPeriodicPt σ (j.val - i.val) x := by
          simpa [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow] using hp
        have hd := Nat.le_of_dvd (by omega) hper.minimalPeriod_dvd
        omega
      · have hp : (σ ^ (i.val - j.val)) x = x := by
          apply (σ ^ j.val).injective
          rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
          exact hij
        have hper : IsPeriodicPt σ (i.val - j.val) x := by
          simpa [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow] using hp
        have hd := Nat.le_of_dvd (by omega) hper.minimalPeriod_dvd
        omega
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  exact ⟨hpos, hle⟩

lemma minimalPeriod_pow_apply {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) (x : X) (m : ℕ) :
    Function.minimalPeriod σ ((σ ^ m) x) = Function.minimalPeriod σ x := by
  have he : ∀ n : ℕ, IsPeriodicPt σ n ((σ ^ m) x) ↔ IsPeriodicPt σ n x := by
    intro n
    simp only [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow]
    constructor
    · intro h
      apply (σ ^ m).injective
      rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply]
      exact h
    · intro h
      rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, h]
  have h1 := Function.isPeriodicPt_minimalPeriod σ x
  have h2 := Function.isPeriodicPt_minimalPeriod σ ((σ ^ m) x)
  have hpos1 := (minimalPeriod_pos_le σ x).1
  have hpos2 := (minimalPeriod_pos_le σ ((σ ^ m) x)).1
  exact Nat.le_antisymm
    (Nat.le_of_dvd hpos1 ((he _).mpr h1).minimalPeriod_dvd)
    (Nat.le_of_dvd hpos2 ((he _).mp h2).minimalPeriod_dvd)

lemma len_eq_minimalPeriod {l : ℕ} (σ : Perm (Tor l)) (x : Tor l) :
    len σ x = Function.minimalPeriod σ x := by
  have ⟨hpos, hle⟩ := minimalPeriod_pos_le σ x
  rw [card_tor] at hle
  set p := Function.minimalPeriod σ x
  unfold len
  have hmem : p ∈ (List.range (Vol l + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x)) := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨by omega, hpos, ?_⟩
    have hp := Function.isPeriodicPt_minimalPeriod σ x
    rw [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow] at hp
    exact hp
  cases hf : (List.range (Vol l + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x)) with
  | nil => rw [hf] at hmem; cases hmem
  | cons a t =>
    simp only [List.headD_cons]
    have ha : a ∈ (List.range (Vol l + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x)) := by
      rw [hf]; exact List.mem_cons_self
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
    have hge : p ≤ a := Nat.le_of_dvd ha.2.1
      ((by simpa [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow] using ha.2.2 : IsPeriodicPt σ a x).minimalPeriod_dvd)
    have hsort : ((List.range (Vol l + 1)).filter
        (fun j => decide (0 < j ∧ (σ ^ j) x = x))).Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    rw [hf, List.pairwise_cons] at hsort
    have hle' : a ≤ p := by
      rw [hf, List.mem_cons] at hmem
      rcases hmem with rfl | hmt
      · exact le_rfl
      · exact (hsort.1 p hmt).le
    omega

lemma len_pos {l : ℕ} (σ : Perm (Tor l)) (x : Tor l) : 0 < len σ x := by
  rw [len_eq_minimalPeriod]; exact (minimalPeriod_pos_le σ x).1

lemma len_le {l : ℕ} (σ : Perm (Tor l)) (x : Tor l) : len σ x ≤ Vol l := by
  rw [len_eq_minimalPeriod, ← card_tor]; exact (minimalPeriod_pos_le σ x).2

lemma len_same {l : ℕ} {σ : Perm (Tor l)} {x y : Tor l} (h : σ.SameCycle x y) :
    len σ x = len σ y := by
  rw [len_eq_minimalPeriod, len_eq_minimalPeriod]
  obtain ⟨m, hm⟩ := (same_iff_sameCycle σ x y).mpr h
  rw [← hm, minimalPeriod_pow_apply]

def cycSet {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) (x : X) : Finset X :=
  univ.filter (fun y => σ.SameCycle x y)

lemma mem_cycSet {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) (x y : X) :
    y ∈ cycSet σ x ↔ σ.SameCycle x y := by
  simp [cycSet]

lemma cycSet_eq_of_sameCycle {X : Type*} [Fintype X] [DecidableEq X] {σ : Perm X} {x y : X}
    (h : σ.SameCycle x y) : cycSet σ x = cycSet σ y := by
  ext z; simp only [mem_cycSet]
  exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

lemma card_cycSet {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) (x : X) :
    (cycSet σ x).card = Function.minimalPeriod σ x := by
  set p := Function.minimalPeriod σ x
  have ⟨hpos, _⟩ := minimalPeriod_pos_le σ x
  let f : Fin p → X := fun i => (σ ^ i.val) x
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have hp : (σ ^ (j.val - i.val)) x = x := by
        apply (σ ^ i.val).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
        exact hij.symm
      have hd := Nat.le_of_dvd (by omega)
        ((by simpa [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow] using hp : IsPeriodicPt σ (j.val - i.val) x).minimalPeriod_dvd)
      omega
    · have hp : (σ ^ (i.val - j.val)) x = x := by
        apply (σ ^ j.val).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
        exact hij
      have hd := Nat.le_of_dvd (by omega)
        ((by simpa [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow] using hp : IsPeriodicPt σ (i.val - j.val) x).minimalPeriod_dvd)
      omega
  have himg : univ.image f = cycSet σ x := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_cycSet]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.val, by simp [f]⟩
    · rintro ⟨k, rfl⟩
      have hord := (isOfFinOrder_of_finite σ).orderOf_pos
      let m : ℕ := (k % (orderOf σ : ℤ)).toNat
      have hm : (m : ℤ) = k % (orderOf σ : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast hord.ne'))
      have hqm : (σ ^ m) x = (σ ^ k) x := by
        rw [← zpow_natCast, hm]
        have hd := Int.emod_add_mul_ediv k (orderOf σ : ℤ)
        have he : σ ^ (k % (orderOf σ : ℤ)) = σ ^ k := by
          calc σ ^ (k % (orderOf σ : ℤ))
              = σ ^ (k % (orderOf σ : ℤ)) * (σ ^ orderOf σ) ^ (k / (orderOf σ : ℤ)) := by
                  rw [pow_orderOf_eq_one, g_one_zpow, mul_one]
            _ = σ ^ (k % (orderOf σ : ℤ) + (orderOf σ : ℤ) * (k / (orderOf σ : ℤ))) := by
                  rw [← zpow_natCast, ← g_zpow_mul, ← g_zpow_add]
            _ = σ ^ k := by rw [hd]
        rw [he]
      refine ⟨⟨m % p, Nat.mod_lt m hpos⟩, ?_⟩
      change (σ ^ (m % p)) x = (σ ^ k) x
      rw [← hqm]
      have hpp : (σ ^ p) x = x := by
        have hp := Function.isPeriodicPt_minimalPeriod σ x
        rw [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow] at hp
        exact hp
      have hiter : ∀ q : ℕ, (σ ^ (p * q + m % p)) x = (σ ^ (m % p)) x := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show p * (q + 1) + m % p = (p * q + m % p) + p by ring, pow_add, Perm.mul_apply, hpp]
          exact ih
      have hdm : p * (m / p) + m % p = m := Nat.div_add_mod m p
      conv_rhs => rw [← hdm, hiter (m / p)]
  rw [← himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

def cycRep {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) : Finset (Finset X) :=
  univ.image (cycSet σ)

lemma cycRep_disjoint {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X)
    {C₁ C₂ : Finset X} (h1 : C₁ ∈ cycRep σ) (h2 : C₂ ∈ cycRep σ) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  obtain ⟨x, -, rfl⟩ := mem_image.mp h1
  obtain ⟨y, -, rfl⟩ := mem_image.mp h2
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [mem_cycSet] at hz1 hz2
  exact hne (cycSet_eq_of_sameCycle (hz1.trans hz2.symm))

lemma sum_by_cycRep {X : Type*} [Fintype X] [DecidableEq X] {M : Type*} [AddCommMonoid M]
    (σ : Perm X) (f : X → M) :
    ∑ x : X, f x = ∑ C ∈ cycRep σ, ∑ x ∈ C, f x := by
  have hun : (cycRep σ).biUnion (fun C => C) = univ := by
    ext x
    simp only [mem_biUnion, mem_univ, iff_true]
    exact ⟨cycSet σ x, mem_image_of_mem _ (mem_univ x), (mem_cycSet σ x x).mpr (SameCycle.rfl)⟩
  rw [← sum_biUnion (fun C1 h1 C2 h2 hne => cycRep_disjoint σ h1 h2 hne), hun]

lemma prod_by_cycRep {X : Type*} [Fintype X] [DecidableEq X] {M : Type*} [CommMonoid M]
    (σ : Perm X) (f : X → M) :
    ∏ x : X, f x = ∏ C ∈ cycRep σ, ∏ x ∈ C, f x := by
  have hun : (cycRep σ).biUnion (fun C => C) = univ := by
    ext x
    simp only [mem_biUnion, mem_univ, iff_true]
    exact ⟨cycSet σ x, mem_image_of_mem _ (mem_univ x), (mem_cycSet σ x x).mpr (SameCycle.rfl)⟩
  rw [← prod_biUnion (fun C1 h1 C2 h2 hne => cycRep_disjoint σ h1 h2 hne), hun]

lemma cycRep_card_pos {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X)
    {C : Finset X} (hC : C ∈ cycRep σ) : 0 < C.card := by
  obtain ⟨x, -, rfl⟩ := mem_image.mp hC
  rw [card_cycSet]
  exact (minimalPeriod_pos_le σ x).1

def numCyc {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) : ℕ :=
  (cycRep σ).card

lemma numCyc_eq_sum {l : ℕ} (σ : Perm (Tor l)) :
    (numCyc σ : ℝ) = ∑ x : Tor l, (1 : ℝ) / len σ x := by
  rw [sum_by_cycRep σ]
  unfold numCyc
  rw [← nsmul_one (cycRep σ).card, ← Finset.sum_const]
  symm
  refine Finset.sum_congr rfl fun C hC => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.mp hC
  have hlen : ∀ y ∈ cycSet σ x, len σ y = (cycSet σ x).card := by
    intro y hy
    rw [mem_cycSet] at hy
    rw [← len_same hy, len_eq_minimalPeriod, card_cycSet]
  have hpos : (0 : ℝ) < (cycSet σ x).card := by
    exact_mod_cast cycRep_card_pos σ (mem_image_of_mem _ (mem_univ x))
  calc ∑ y ∈ cycSet σ x, (1 : ℝ) / len σ y
      = ∑ _y ∈ cycSet σ x, (1 : ℝ) / (cycSet σ x).card :=
          Finset.sum_congr rfl fun y hy => by rw [hlen y hy]
    _ = ((cycSet σ x).card : ℝ) * ((1 : ℝ) / (cycSet σ x).card) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := by field_simp

lemma wt_eq_prod_cycRep {l : ℕ} (h : ℝ) (σ : Perm (Tor l)) :
    wt h σ = ∏ C ∈ cycRep σ, (2 * Real.cosh (h * (C.card : ℝ) / 2)) := by
  unfold wt
  rw [prod_by_cycRep σ]
  refine Finset.prod_congr rfl fun C hC => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.mp hC
  have hpos : (0 : ℝ) < (cycSet σ x).card := by
    exact_mod_cast cycRep_card_pos σ (mem_image_of_mem _ (mem_univ x))
  have hbase : 0 < 2 * Real.cosh (h * ((cycSet σ x).card : ℝ) / 2) := by
    linarith [Real.one_le_cosh (h * ((cycSet σ x).card : ℝ) / 2)]
  calc ∏ y ∈ cycSet σ x, (2 * Real.cosh (h * (len σ y : ℝ) / 2)) ^ ((1 : ℝ) / len σ y)
      = ∏ _y ∈ cycSet σ x, (2 * Real.cosh (h * ((cycSet σ x).card : ℝ) / 2)) ^
          ((1 : ℝ) / (cycSet σ x).card) := by
          refine Finset.prod_congr rfl fun y hy => ?_
          rw [mem_cycSet] at hy
          rw [← len_same hy, len_eq_minimalPeriod, card_cycSet]
    _ = ((2 * Real.cosh (h * ((cycSet σ x).card : ℝ) / 2)) ^
          ((1 : ℝ) / (cycSet σ x).card)) ^ (cycSet σ x).card := by
          rw [Finset.prod_const]
    _ = (2 * Real.cosh (h * ((cycSet σ x).card : ℝ) / 2)) ^
          (((1 : ℝ) / (cycSet σ x).card) * (cycSet σ x).card) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
    _ = 2 * Real.cosh (h * ((cycSet σ x).card : ℝ) / 2) := by
          rw [one_div_mul_cancel hpos.ne', Real.rpow_one]

lemma wt_zero_eq_pow {l : ℕ} (σ : Perm (Tor l)) :
    wt 0 σ = (2 : ℝ) ^ numCyc σ := by
  rw [wt_eq_prod_cycRep, numCyc]
  simp [Real.cosh_zero]

lemma wt_pos {l : ℕ} (h : ℝ) (σ : Perm (Tor l)) : 0 < wt h σ := by
  rw [wt_eq_prod_cycRep]
  refine Finset.prod_pos fun C _ => ?_
  linarith [Real.one_le_cosh (h * (C.card : ℝ) / 2)]

lemma wt_le_exp_wt_zero {l : ℕ} {h : ℝ} (hh : 0 ≤ h) (σ : Perm (Tor l)) :
    wt h σ ≤ Real.exp (h * (Vol l : ℝ) / 2) * wt 0 σ := by
  rw [wt_eq_prod_cycRep, wt_zero_eq_pow, numCyc]
  have hsum : ∑ C ∈ cycRep σ, (C.card : ℝ) = (Vol l : ℝ) := by
    have h1 : ∑ x : Tor l, (1 : ℝ) = ∑ C ∈ cycRep σ, ∑ _x ∈ C, (1 : ℝ) := sum_by_cycRep σ _
    simpa [card_tor, Vol] using h1.symm
  rw [← hsum, Finset.mul_sum, Finset.sum_div, Real.exp_sum, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  have hle_pt : ∀ C ∈ cycRep σ,
      2 * Real.cosh (h * (C.card : ℝ) / 2) ≤ Real.exp (h * (C.card : ℝ) / 2) * 2 := by
    intro C _
    have hx : 0 ≤ h * (C.card : ℝ) / 2 := by positivity
    rw [Real.cosh_eq]
    have h1 : Real.exp (-(h * (C.card : ℝ) / 2)) ≤ Real.exp (h * (C.card : ℝ) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hgen : ∀ (s : Finset (Finset (Tor l))) (f g : Finset (Tor l) → ℝ),
      (∀ C ∈ s, 0 ≤ f C) → (∀ C ∈ s, f C ≤ g C) → ∏ C ∈ s, f C ≤ ∏ C ∈ s, g C := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (mem_insert_self a s))
        (ih (fun C hC => hf C (mem_insert_of_mem hC)) (fun C hC => hfg C (mem_insert_of_mem hC)))
        (Finset.prod_nonneg fun C hC => hf C (mem_insert_of_mem hC))
        ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))
  exact hgen _ _ _ (fun C _ => by linarith [Real.one_le_cosh (h * (C.card : ℝ) / 2)]) hle_pt

def magZ {X : Type*} [Fintype X] (w : X → Bool) : ℝ :=
  ∑ x : X, if w x then (1 / 2 : ℝ) else (-1 / 2)

lemma inv_cycRep_iff {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) (w : X → Bool) :
    w ∘ σ = w ↔ ∀ C ∈ cycRep σ, ∀ x ∈ C, ∀ y ∈ C, w x = w y := by
  constructor
  · intro hw C hC x hx y hy
    obtain ⟨z, -, rfl⟩ := mem_image.mp hC
    rw [mem_cycSet] at hx hy
    have hxy : σ.SameCycle x y := hx.symm.trans hy
    have he : ∀ k : ℕ, w ((σ ^ k) x) = w x := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        exact (congrFun hw _).trans ih
    have hord := (isOfFinOrder_of_finite σ).orderOf_pos
    obtain ⟨k, hk⟩ := hxy
    let m : ℕ := (k % (orderOf σ : ℤ)).toNat
    have hm : (m : ℤ) = k % (orderOf σ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast hord.ne'))
    have hqm : (σ ^ m) x = y := by
      rw [← hk, ← zpow_natCast, hm]
      have hd := Int.emod_add_mul_ediv k (orderOf σ : ℤ)
      have heq : σ ^ (k % (orderOf σ : ℤ)) = σ ^ k := by
        calc σ ^ (k % (orderOf σ : ℤ))
            = σ ^ (k % (orderOf σ : ℤ)) * (σ ^ orderOf σ) ^ (k / (orderOf σ : ℤ)) := by
                rw [pow_orderOf_eq_one, g_one_zpow, mul_one]
          _ = σ ^ (k % (orderOf σ : ℤ) + (orderOf σ : ℤ) * (k / (orderOf σ : ℤ))) := by
                rw [← zpow_natCast, ← g_zpow_mul, ← g_zpow_add]
          _ = σ ^ k := by rw [hd]
      rw [heq]
    rw [← hqm, he m]
  · intro h
    funext x
    change w (σ x) = w x
    exact h (cycSet σ x) (mem_image_of_mem _ (mem_univ x)) (σ x)
      ((mem_cycSet σ x (σ x)).mpr ⟨1, by simp⟩) x ((mem_cycSet σ x x).mpr SameCycle.rfl)

lemma wt_eq_color_sum {l : ℕ} (h : ℝ) (σ : Perm (Tor l)) :
    wt h σ = ∑ w : Tor l → Bool, if w ∘ σ = w then Real.exp (h * magZ w) else 0 := by
  rw [wt_eq_prod_cycRep]
  let e : (cycRep σ → Bool) ≃ {w : Tor l → Bool // w ∘ σ = w} := {
    toFun := fun f =>
      ⟨fun x => f ⟨cycSet σ x, mem_image_of_mem _ (mem_univ x)⟩, by
        rw [inv_cycRep_iff]
        intro C hC x hx y hy
        obtain ⟨z, -, rfl⟩ := mem_image.mp hC
        rw [mem_cycSet] at hx hy
        congr 1; ext1
        exact (cycSet_eq_of_sameCycle hx).symm.trans (cycSet_eq_of_sameCycle hy)⟩
    invFun := fun w C =>
      w.1 (Classical.choose (mem_image.mp C.2))
    left_inv := fun f => by
      funext C
      have hz := (Classical.choose_spec (mem_image.mp C.2)).2
      exact congrArg f (Subtype.ext hz)
    right_inv := fun w => by
      apply Subtype.ext; funext x
      set z := Classical.choose (mem_image.mp (mem_image_of_mem (cycSet σ) (mem_univ x)))
      have hz : cycSet σ z = cycSet σ x :=
        (Classical.choose_spec (mem_image.mp (mem_image_of_mem (cycSet σ) (mem_univ x)))).2
      have hzm : z ∈ cycSet σ x := by
        rw [← hz]; exact (mem_cycSet σ z z).mpr SameCycle.rfl
      exact (inv_cycRep_iff σ w.1).mp w.2 (cycSet σ x) (mem_image_of_mem _ (mem_univ x))
        z hzm x ((mem_cycSet σ x x).mpr SameCycle.rfl)
  }
  have hr : (∑ w : Tor l → Bool, if w ∘ σ = w then Real.exp (h * magZ w) else 0) =
      ∑ f : cycRep σ → Bool, Real.exp (h * magZ (e f).1) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun f _ => (e f).1)
      (fun f _ => mem_filter.mpr ⟨mem_univ _, (e f).2⟩)
      (fun f1 _ f2 _ hf => e.injective (Subtype.ext hf))
      (fun w hw => ⟨e.symm ⟨w, (mem_filter.mp hw).2⟩, mem_univ _,
        congrArg Subtype.val (e.apply_symm_apply _)⟩)
      (fun _ _ => rfl)
  rw [hr]
  have hprod : ∏ C ∈ cycRep σ, (2 * Real.cosh (h * (C.card : ℝ) / 2)) =
      ∑ f : cycRep σ → Bool, ∏ C : cycRep σ,
        Real.exp (h * (if f C then (C.1.card : ℝ) / 2 else -(C.1.card : ℝ) / 2)) := by
    rw [← Finset.prod_coe_sort]
    have h1 : ∀ C : cycRep σ, 2 * Real.cosh (h * (C.1.card : ℝ) / 2) =
        ∑ b : Bool, Real.exp (h * (if b then (C.1.card : ℝ) / 2 else -(C.1.card : ℝ) / 2)) := by
      intro C; rw [Fintype.sum_bool, Real.cosh_eq]; simp; ring_nf
    simp_rw [h1]
    exact Fintype.prod_sum _
  rw [hprod]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Real.exp_sum, ← Finset.mul_sum]
  congr 2
  unfold magZ
  rw [sum_by_cycRep σ, ← Finset.sum_coe_sort (cycRep σ)]
  refine Finset.sum_congr rfl fun C _ => ?_
  have hval : ∀ x ∈ C.1, (e f).1 x = f C := by
    intro x hx
    obtain ⟨z, -, hz⟩ := mem_image.mp C.2
    change f ⟨cycSet σ x, _⟩ = f C
    congr 1; ext1
    rw [← hz] at hx ⊢
    exact (cycSet_eq_of_sameCycle ((mem_cycSet σ z x).mp hx)).symm
  have hs : ∑ x ∈ C.1, (if (e f).1 x then (1 / 2 : ℝ) else -1 / 2) =
      ∑ _x ∈ C.1, (if f C then (1 / 2 : ℝ) else -1 / 2) :=
    Finset.sum_congr rfl fun x hx => by rw [hval x hx]
  rw [hs, Finset.sum_const, nsmul_eq_mul]
  cases f C <;> simp <;> ring

lemma tot_summable (l : ℕ) (β : ℝ) (f : Perm (Tor l) → ℝ) :
    Summable (fun n : ℕ => (β / 2) ^ n / (n.factorial : ℝ) *
      (∑ e : Fin n → Edge l, f (net e))) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ σ : Perm (Tor l), |f σ| ≤ M := by
    refine ⟨∑ σ : Perm (Tor l), |f σ|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun σ => ?_⟩
    exact Finset.single_le_sum (f := fun τ => |f τ|) (fun _ _ => abs_nonneg _) (mem_univ σ)
  refine Summable.of_norm_bounded (g := fun n : ℕ => M * (|β / 2| * (3 * Vol l)) ^ n / n.factorial)
    (((Real.summable_pow_div_factorial (|β / 2| * (3 * Vol l))).mul_left M).congr fun n => by ring) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_pos (show (0 : ℝ) < n.factorial by exact_mod_cast Nat.factorial_pos n)]
  have hsum : |∑ e : Fin n → Edge l, f (net e)| ≤ ((3 * Vol l : ℕ) : ℝ) ^ n * M := by
    calc |∑ e : Fin n → Edge l, f (net e)|
        ≤ ∑ e : Fin n → Edge l, |f (net e)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : Fin n → Edge l, M := Finset.sum_le_sum fun e _ => hM.2 _
      _ = ((3 * Vol l : ℕ) : ℝ) ^ n * M := by
          rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, card_edge,
            nsmul_eq_mul, Nat.cast_pow]
  calc |β / 2| ^ n / (n.factorial : ℝ) * |∑ e : Fin n → Edge l, f (net e)|
      ≤ |β / 2| ^ n / (n.factorial : ℝ) * (((3 * Vol l : ℕ) : ℝ) ^ n * M) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = M * (|β / 2| * (3 * Vol l)) ^ n / (n.factorial : ℝ) := by
          push_cast; rw [mul_pow]; ring

def ww (l : ℕ) (β : ℝ) (σ : Perm (Tor l)) : ℝ :=
  tot l β (fun τ => if τ = σ then 1 else 0)

lemma ww_nonneg {l : ℕ} {β : ℝ} (hβ : 0 ≤ β) (σ : Perm (Tor l)) : 0 ≤ ww l β σ := by
  unfold ww tot
  refine tsum_nonneg fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
  dsimp only
  split_ifs <;> norm_num

lemma tot_eq_sum_ww (l : ℕ) (β : ℝ) (f : Perm (Tor l) → ℝ) :
    tot l β f = ∑ σ : Perm (Tor l), ww l β σ * f σ := by
  unfold tot ww
  calc ∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) * (∑ e : Fin n → Edge l, f (net e))
      = ∑' n : ℕ, ∑ σ : Perm (Tor l),
          ((β / 2) ^ n / (n.factorial : ℝ) *
            (∑ e : Fin n → Edge l, if net e = σ then (1 : ℝ) else 0)) * f σ := by
          refine tsum_congr fun n => ?_
          rw [show (∑ σ : Perm (Tor l),
              ((β / 2) ^ n / (n.factorial : ℝ) *
                (∑ e : Fin n → Edge l, if net e = σ then (1 : ℝ) else 0)) * f σ) =
            (β / 2) ^ n / (n.factorial : ℝ) *
              ∑ σ : Perm (Tor l), (∑ e : Fin n → Edge l, if net e = σ then (1 : ℝ) else 0) * f σ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring]
          congr 1
          calc ∑ e : Fin n → Edge l, f (net e)
              = ∑ e : Fin n → Edge l, ∑ σ : Perm (Tor l), (if net e = σ then (1 : ℝ) else 0) * f σ := by
                  refine Finset.sum_congr rfl fun e _ => by simp
            _ = ∑ σ : Perm (Tor l), ∑ e : Fin n → Edge l, (if net e = σ then (1 : ℝ) else 0) * f σ :=
                  Finset.sum_comm
            _ = ∑ σ : Perm (Tor l), (∑ e : Fin n → Edge l, if net e = σ then (1 : ℝ) else 0) * f σ := by
                  refine Finset.sum_congr rfl fun σ _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ σ : Perm (Tor l),
          ∑' n : ℕ, ((β / 2) ^ n / (n.factorial : ℝ) *
            (∑ e : Fin n → Edge l, if net e = σ then (1 : ℝ) else 0)) * f σ :=
          Summable.tsum_finsetSum fun σ _ => (tot_summable l β (fun τ => if τ = σ then 1 else 0)).mul_right _
    _ = ∑ σ : Perm (Tor l),
          (∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) *
            (∑ e : Fin n → Edge l, if net e = σ then (1 : ℝ) else 0)) * f σ := by
          refine Finset.sum_congr rfl fun σ _ => tsum_mul_right

lemma tot_pos {l : ℕ} {β : ℝ} (hβ : 0 ≤ β) : 0 < tot l β (wt 0) := by
  rw [tot_eq_sum_ww]
  have h1 : ww l β 1 ≥ 1 := by
    unfold ww tot
    have hs := tot_summable l β (fun τ => if τ = (1 : Perm (Tor l)) then 1 else 0)
    have h0 := hs.le_tsum 0 (fun n _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
    simpa [net] using h0
  calc (0 : ℝ) < ww l β 1 * wt 0 1 := mul_pos (by linarith) (wt_pos 0 1)
    _ ≤ ∑ σ : Perm (Tor l), ww l β σ * wt 0 σ :=
        Finset.single_le_sum (fun σ _ => mul_nonneg (ww_nonneg hβ σ) (wt_pos 0 σ).le) (mem_univ 1)

lemma tot_wt_pos {l : ℕ} {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) : 0 < tot l β (wt h) := by
  rw [tot_eq_sum_ww]
  have h1 : ww l β 1 ≥ 1 := by
    unfold ww tot
    have hs := tot_summable l β (fun τ => if τ = (1 : Perm (Tor l)) then 1 else 0)
    have h0 := hs.le_tsum 0 (fun n _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
    simpa [net] using h0
  calc (0 : ℝ) < ww l β 1 * wt h 1 := mul_pos (by linarith) (wt_pos h 1)
    _ ≤ ∑ σ : Perm (Tor l), ww l β σ * wt h σ :=
        Finset.single_le_sum (fun σ _ => mul_nonneg (ww_nonneg hβ σ) (wt_pos h σ).le) (mem_univ 1)

lemma prob_wt_sum_one {l : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    ∑ σ : Perm (Tor l), ww l β σ * wt 0 σ / tot l β (wt 0) = 1 := by
  rw [← Finset.sum_div, ← tot_eq_sum_ww, div_self (tot_pos hβ).ne']

def prob (l : ℕ) (β : ℝ) (σ : Perm (Tor l)) : ℝ :=
  ww l β σ * wt 0 σ / tot l β (wt 0)

lemma prob_nonneg {l : ℕ} {β : ℝ} (hβ : 0 ≤ β) (σ : Perm (Tor l)) : 0 ≤ prob l β σ :=
  div_nonneg (mul_nonneg (ww_nonneg hβ σ) (wt_pos 0 σ).le) (tot_pos hβ).le

lemma prob_sum_one {l : ℕ} {β : ℝ} (hβ : 0 ≤ β) : ∑ σ : Perm (Tor l), prob l β σ = 1 :=
  prob_wt_sum_one hβ

lemma av_eq_sum_prob (l : ℕ) (β : ℝ) (f : Perm (Tor l) → ℝ) :
    av l β 0 f = ∑ σ : Perm (Tor l), prob l β σ * f σ := by
  unfold av prob
  rw [tot_eq_sum_ww, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => by ring

lemma eta_le_one {β m : ℝ} (hβ : 0 < β) (hm : mag β m) : 2 * m ≤ 1 := by
  obtain ⟨P, hP, hderiv⟩ := hm
  have hdiff : ∀ h : ℝ, 0 < h → P h - P 0 ≤ h / 2 := by
    intro h hh
    have hle : ∀ l : ℕ, press β h l - press β 0 l ≤ h / 2 := by
      intro l
      unfold press
      have ht : tot l β (wt h) ≤ Real.exp (h * (Vol l : ℝ) / 2) * tot l β (wt 0) := by
        rw [tot_eq_sum_ww, tot_eq_sum_ww, Finset.mul_sum]
        refine Finset.sum_le_sum fun σ _ => ?_
        have h1 := wt_le_exp_wt_zero hh.le σ
        have h2 := ww_nonneg hβ.le σ
        nlinarith
      have hlog := Real.log_le_log (tot_wt_pos hβ.le h) ht
      rw [Real.log_mul (Real.exp_pos _).ne' (tot_pos hβ.le).ne', Real.log_exp] at hlog
      have hv : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
      have hdiv : (Real.log (tot l β (wt h)) - Real.log (tot l β (wt 0))) / (Vol l : ℝ) ≤ h / 2 := by
        rw [div_le_iff₀ hv]
        linarith
      rw [sub_div] at hdiv
      linarith
    have htend := (hP h).sub (hP 0)
    exact le_of_tendsto htend (Eventually.of_forall hle)
  by_contra hgt
  push Not at hgt
  set ε := m - 1 / 2 with hε
  have hεpos : 0 < ε := by linarith
  obtain ⟨d, hd, hbd⟩ := hderiv ε hεpos
  have hh := hdiff (d / 2) (by linarith)
  have hb := (abs_lt.mp (hbd (d / 2) (by linarith) (by linarith))).1
  have : (P (d / 2) - P 0) / (d / 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/- Permutation representation on spin configurations (X → Bool). -/
def permMat {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) :
    Matrix (X → Bool) (X → Bool) ℝ :=
  fun w v => if w ∘ σ = v then 1 else 0

lemma permMat_one {X : Type*} [Fintype X] [DecidableEq X] :
    permMat (1 : Perm X) = 1 := by
  ext w v; simp [permMat, Matrix.one_apply]

lemma permMat_mul {X : Type*} [Fintype X] [DecidableEq X] (σ τ : Perm X) :
    permMat σ * permMat τ = permMat (σ * τ) := by
  ext w v
  simp only [Matrix.mul_apply, permMat, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rfl

lemma permMat_trans {X : Type*} [Fintype X] [DecidableEq X] (σ τ : Perm X) :
    permMat (σ.trans τ) = permMat τ * permMat σ := by
  rw [permMat_mul]; rfl

lemma permMat_transpose {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) :
    (permMat σ)ᵀ = permMat σ⁻¹ := by
  ext w v
  have h : v ∘ σ = w ↔ w ∘ σ.symm = v :=
    ⟨fun he => by rw [← he]; funext x; simp, fun he => by rw [← he]; funext x; simp⟩
  simp [Matrix.transpose_apply, permMat, h, Perm.inv_def]

lemma permMat_net {l n : ℕ} :
    ∑ e : Fin n → Edge l, permMat (net e) = (∑ a : Edge l, permMat (edgeSwap a)) ^ n := by
  induction n with
  | zero =>
    simp [net, permMat_one]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Edge l)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, net_snoc, permMat_trans,
      ← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']

def spinHam {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] (τ : I → Perm X) :
    Matrix (X → Bool) (X → Bool) ℝ :=
  ((Fintype.card I : ℝ) / 2) • (1 : Matrix (X → Bool) (X → Bool) ℝ) -
    (1 / 2 : ℝ) • ∑ i : I, permMat (τ i)

def magMat {X : Type*} [Fintype X] [DecidableEq X] :
    Matrix (X → Bool) (X → Bool) ℝ :=
  Matrix.diagonal (fun w : X → Bool => magZ w)

lemma magZ_comp {X : Type*} [Fintype X] (w : X → Bool) (σ : Perm X) :
    magZ (w ∘ σ) = magZ w := by
  unfold magZ
  exact Equiv.sum_comp σ (fun x => if w x then (1 / 2 : ℝ) else -1 / 2)

lemma permMat_comm_magMat {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) :
    permMat σ * magMat = magMat * permMat σ := by
  ext w v
  simp only [magMat, Matrix.mul_diagonal, Matrix.diagonal_mul, permMat]
  split_ifs with h
  · rw [← h, magZ_comp]; ring
  · simp

lemma spinHam_comm_magMat {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] (τ : I → Perm X) :
    spinHam τ * magMat = magMat * spinHam τ := by
  simp only [spinHam, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    Finset.sum_mul, Finset.mul_sum, permMat_comm_magMat]

lemma spinHam_symm {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    (τ : I → Perm X) (hinv : ∀ i, (τ i)⁻¹ = τ i) :
    (spinHam τ)ᵀ = spinHam τ := by
  simp only [spinHam, transpose_sub, transpose_smul, transpose_one, transpose_sum,
    permMat_transpose, hinv]

lemma magMat_symm {X : Type*} [Fintype X] [DecidableEq X] :
    (magMat (X := X))ᵀ = magMat :=
  Matrix.diagonal_transpose _

open scoped Matrix.Norms.L2Operator in
lemma exp_spinHam_eq_sum {l : ℕ} (β : ℝ) :
    NormedSpace.exp ((-β) • spinHam (fun a : Edge l => edgeSwap a)) =
      Real.exp (-3 * (Vol l : ℝ) * β / 2) •
        ∑ σ : Perm (Tor l), ww l β σ • permMat σ := by
  set S : Matrix (Tor l → Bool) (Tor l → Bool) ℝ := ∑ a : Edge l, permMat (edgeSwap a)
  have he : (-β) • spinHam (fun a : Edge l => edgeSwap a) =
      (-3 * (Vol l : ℝ) * β / 2) • (1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) + (β / 2) • S := by
    unfold spinHam
    rw [card_edge]
    push_cast
    module
  rw [he, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _)]
  have h1 : NormedSpace.exp ((-3 * (Vol l : ℝ) * β / 2) • (1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ)) =
      Real.exp (-3 * (Vol l : ℝ) * β / 2) • (1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal, ← Matrix.diagonal_smul]
    congr 1; funext w; simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  rw [h1, smul_mul_assoc, one_mul]
  congr 1
  have hhs : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ((β / 2) • S) ^ n)
      (NormedSpace.exp ((β / 2) • S)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) ((β / 2) • S)).hasSum
  ext w v
  have hpt : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • ((β / 2) • S) ^ n) w v)
      (NormedSpace.exp ((β / 2) • S) w v) :=
    Pi.hasSum.mp (Pi.hasSum.mp hhs w) v
  rw [← hpt.tsum_eq]
  have hr : (∑ σ : Perm (Tor l), ww l β σ • permMat σ) w v =
      ∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) *
        (∑ e : Fin n → Edge l, permMat (net e) w v) := by
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
    have ht := tot_eq_sum_ww l β (fun σ => permMat σ w v)
    rw [← ht]
    rfl
  rw [hr]
  refine tsum_congr fun n => ?_
  rw [Matrix.smul_apply, smul_eq_mul, smul_pow, Matrix.smul_apply, smul_eq_mul, ← permMat_net,
    Matrix.sum_apply]
  ring

lemma trace_exp_tor {l : ℕ} (β h : ℝ) :
    Matrix.trace (NormedSpace.exp ((-β) • spinHam (fun a : Edge l => edgeSwap a) + h • magMat)) =
      Real.exp (-3 * (Vol l : ℝ) * β / 2) * tot l β (wt h) := by
  have hc : Commute ((-β) • spinHam (fun a : Edge l => edgeSwap a)) (h • magMat) :=
    (Commute.smul_left (Commute.smul_right (spinHam_comm_magMat _) h) (-β))
  rw [Matrix.exp_add_of_commute _ _ hc, exp_spinHam_eq_sum]
  have hm : NormedSpace.exp (h • (magMat (X := Tor l))) =
      Matrix.diagonal (fun w : Tor l → Bool => Real.exp (h * magZ w)) := by
    unfold magMat
    rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1; funext w; simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  rw [hm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.sum_mul, Matrix.trace_sum, tot_eq_sum_ww]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [wt_eq_color_sum]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, permMat]

end FerroODCM
end
