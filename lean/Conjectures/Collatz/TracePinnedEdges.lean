import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Clock26
open Finset

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def V (n : ℕ) := Finset.Icc 3 (6*n+2)
def E (n : ℕ) := (V n).filter (fun x => T x ≤ 6*n+2)
def I (n : ℕ) := (E n).powerset.filter (fun s => s.image T = s)
def C (n : ℕ) := (I n).filter (fun s => s.Nonempty ∧ ∀ t ∈ I n, t.Nonempty → t ⊆ s → t = s)
def q (n d : ℕ) := ((V n).filter (fun x => T^[d] x = x ∧ ∀ i : ℕ, i < d → T^[i] x ∈ V n)).card

end Clock26



namespace Color26

open Finset
open scoped symmDiff

noncomputable def sign (s : Finset ℕ) (x : ℕ) : ℝ := if x ∈ s then -1 else 1

noncomputable def phi (T : ℕ → ℕ) (s A : Finset ℕ) : ℝ :=
  ∏ x ∈ A, sign s x * sign s (T x)

theorem orth (T : ℕ → ℕ) (V A : Finset ℕ) (h : A ⊆ V) :
    (∑ s ∈ V.powerset, phi T s A) = if A.image T = A then (2 : ℝ)^V.card else 0 := by
  split_ifs with heq
  · have hinj : Set.InjOn T A := card_image_iff.mp (congrArg Finset.card heq)
    have hp (s : Finset ℕ) : phi T s A = 1 := by
      unfold phi
      rw [prod_mul_distrib, ← prod_image hinj, heq, ← prod_mul_distrib]
      apply prod_eq_one
      intro x _
      by_cases hx : x ∈ s <;> simp [sign, hx]
    simp [hp, card_powerset]
  · have hmiss : ¬ A ⊆ A.image T := fun hs =>
      heq (eq_of_subset_of_card_le hs card_image_le).symm
    obtain ⟨x, hx, htx⟩ := Finset.not_subset.mp hmiss
    have flip (s : Finset ℕ) : x ∈ s ∆ {x} ↔ x ∉ s := by simp [mem_symmDiff]
    refine sum_involution (fun s _ => s ∆ {x}) ?_ ?_ ?_ ?_
    · intro s _
      have same (y : ℕ) (hy : y ≠ x) : sign (s ∆ {x}) y = sign s y := by
        simp [sign, mem_symmDiff, hy]
      have neg : sign (s ∆ {x}) x = - sign s x := by
        by_cases hm : x ∈ s <;> simp [sign, flip, hm]
      have fixed : (∏ y ∈ A, sign (s ∆ {x}) (T y)) = ∏ y ∈ A, sign s (T y) := by
        refine prod_congr rfl fun y hy => same (T y) ?_
        exact fun e => htx (mem_image.mpr ⟨y, hy, e⟩)
      have rest : (∏ y ∈ A.erase x, sign (s ∆ {x}) y) = ∏ y ∈ A.erase x, sign s y :=
        prod_congr rfl fun y hy => same y (mem_erase.mp hy).1
      unfold phi
      rw [prod_mul_distrib, prod_mul_distrib, fixed, ← mul_prod_erase A (sign s) hx,
        ← mul_prod_erase A (sign (s ∆ {x})) hx, rest, neg, neg_mul, neg_mul, add_neg_cancel]
    · intro s _ _ he
      have bad := flip s
      rw [he] at bad
      exact iff_not_self bad
    · intro s hs
      exact mem_powerset.mpr (symmDiff_subset_union.trans
        (union_subset (mem_powerset.mp hs) (singleton_subset_iff.mpr (h hx))))
    · intro s _
      exact symmDiff_symmDiff_cancel_right {x} s

end Color26



namespace Color26
open Finset

theorem dual (T : ℕ → ℕ) (E s R : Finset ℕ) (h : R ⊆ E) :
    (∑ A ∈ E.powerset, phi T s A * (-1:ℝ)^(A ∩ R).card) =
      if E.filter (fun x => ¬ (x ∈ s ↔ T x ∈ s)) = R then (2:ℝ)^E.card else 0 := by
  let f := fun x => sign s x * sign s (T x) * sign R x
  have p (A : Finset ℕ) : phi T s A * (-1:ℝ)^(A ∩ R).card = ∏ x ∈ A, f x := by
    have e : A ∩ R = A.filter (fun x => x ∈ R) := by ext; simp
    unfold f phi
    rw [e,← prod_const,prod_filter,← prod_mul_distrib]
    rfl
  simp_rw [p]
  rw [← prod_one_add]
  let D := E.filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))
  have val (x) (hx : x ∈ E) : 1 + f x = if (x ∈ D ↔ x ∈ R) then (2:ℝ) else 0 := by
    by_cases hs : x ∈ s <;> by_cases ht : T x ∈ s <;> by_cases hr : x ∈ R <;>
      simp [D, f, sign, hx, hs, ht, hr, one_add_one_eq_two]
  change (∏ x ∈ E, (1 + f x)) = if D = R then (2:ℝ)^E.card else 0
  split
  · next eq =>
      rw [← prod_const]
      exact prod_congr rfl fun x hx => by rw [val x hx,eq,ite_eq_left Iff.rfl]
  · next ne =>
      have witness : ∃ x ∈ E, ¬(x ∈ D ↔ x ∈ R) := by
        by_contra! all
        apply ne
        ext x
        by_cases hx : x ∈ E
        · exact all x hx
        · exact iff_of_false (fun a => hx (mem_filter.mp a).1) (fun b => hx (h b))
      obtain ⟨x,hx,fail⟩ := witness
      exact prod_eq_zero hx (by rw [val x hx,ite_eq_right fail])

end Color26


namespace Pin26
open Finset Clock26
def path (J A : Finset ℕ) (a i : ℕ) := a ∈ A ∧ ∀ t : ℕ, t < i → T^[t] a ∈ J
def bit (R F : Finset ℕ) (a i : ℕ) := ((if a ∈ F then 1 else 0) + ((range i).filter (fun t => T^[t] a ∈ R)).card) % 2
def reach (J A : Finset ℕ) (x : ℕ) := ∃ a i, path J A a i ∧ T^[i] a = x
noncomputable def U (n : ℕ) (J A : Finset ℕ) := by
  classical
  exact (V n).filter (reach J A)
def good (J R A F : Finset ℕ) := ∀ a b i j, path J A a i → path J A b j →
    T^[i] a = T^[j] b → bit R F a i = bit R F b j
def cut (J s : Finset ℕ) := J.filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))
def forced (J R A F s : Finset ℕ) := ∀ a i, path J A a i → (T^[i] a ∈ s ↔ bit R F a i = 1)
noncomputable def B (n : ℕ) (J R A F : Finset ℕ) := by
  classical
  exact (U n J A).filter (fun x => ∃ a i, path J A a i ∧ T^[i] a = x ∧ bit R F a i = 1)
end Pin26


namespace Color26
open Finset

theorem phiInvariant {T : ℕ → ℕ} {A : Finset ℕ} (inv : A.image T = A) (s : Finset ℕ) :
    phi T s A = 1 := by
  have hinj : Set.InjOn T A := card_image_iff.mp (congrArg Finset.card inv)
  unfold phi
  rw [prod_mul_distrib, ← prod_image hinj, inv, ← prod_mul_distrib]
  refine prod_eq_one fun x _ => ?_
  by_cases hx : x ∈ s <;> simp [sign, hx]

theorem orthPin (T : ℕ → ℕ) (V A F : Finset ℕ) (h : A ⊆ V) (dis : Disjoint V F) :
    (∑ s ∈ V.powerset, phi T (s ∪ F) A) = if A.image T = A then (2:ℝ)^V.card else 0 := by
  have fac (s : Finset ℕ) (hs : s ∈ V.powerset) :
      phi T (s ∪ F) A = phi T s A * phi T F A := by
    have signfac (x : ℕ) : sign (s ∪ F) x = sign s x * sign F x := by
      by_cases hx : x ∈ s
      · have hf := disjoint_left.mp dis (mem_powerset.mp hs hx)
        simp [sign, hx, hf]
      · simp [sign, hx]
    unfold phi
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun x _ => ?_
    rw [signfac, signfac, mul_mul_mul_comm]
  rw [sum_congr rfl fac, ← sum_mul, orth T V A h]
  split
  · next he => rw [phiInvariant he, mul_one]
  · exact zero_mul _

theorem evenOf (T : ℕ → ℕ) (J R s : Finset ℕ)
    (e : J.filter (fun x => ¬ (x ∈ s ↔ T x ∈ s)) = R) (A : Finset ℕ)
    (ha : A ⊆ J) (inv : A.image T = A) : Even (A ∩ R).card := by
  have hne : (-1 : ℝ) ≠ 1 := ne_of_lt (lt_trans neg_one_lt_zero zero_lt_one)
  apply (neg_one_pow_eq_one_iff_even hne).mp
  have h : A ∩ R = A.filter (fun x => x ∈ R) := by ext; simp
  refine Eq.trans ?_ (phiInvariant inv s)
  rw [h, ← prod_const, prod_filter]
  refine prod_congr rfl fun x hx => ?_
  rw [← e]
  by_cases hs : x ∈ s <;> by_cases ht : T x ∈ s <;> simp [sign, ha hx, hs, ht]

end Color26

namespace Pin26
open Finset Clock26

theorem choose (V U B : Finset ℕ) (h : U ⊆ V) (hb : B ⊆ U)
    (p q : Finset ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (hp : ∀ s, s ⊆ V → (p s ↔ s ∩ U = B ∧ q s)) :
    (V.powerset.filter p).card =
    ((V \ U).powerset.filter (fun t => q (t ∪ B))).card := by
  refine card_bij' (fun s _ => s \ U) (fun t _ => t ∪ B) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs,ps⟩ := mem_filter.mp hs
    have sub := mem_powerset.mp hs
    obtain ⟨e,ok⟩ := (hp s sub).mp ps
    refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff sub (Subset.refl U)),?_⟩
    rwa [← e, sdiff_union_inter]
  · intro t ht
    obtain ⟨ht,qt⟩ := mem_filter.mp ht
    have sub := mem_powerset.mp ht
    have v := union_subset (sub.trans sdiff_subset) (hb.trans h)
    refine mem_filter.mpr ⟨mem_powerset.mpr v,(hp _ v).mpr ⟨?_,qt⟩⟩
    ext x
    simp only [mem_inter, mem_union]
    exact ⟨fun e => e.1.resolve_left (fun hx => (mem_sdiff.mp (sub hx)).2 e.2),
      fun hx => ⟨Or.inr hx, hb hx⟩⟩
  · intro s hs
    obtain ⟨hs,ps⟩ := mem_filter.mp hs
    rw [← ((hp s (mem_powerset.mp hs)).mp ps).1, sdiff_union_inter]
  · intro t ht
    have ht := mem_powerset.mp (mem_filter.mp ht).1
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun e => e.1.resolve_right (fun hx => e.2 (hb hx)),
      fun hx => ⟨Or.inl hx,(mem_sdiff.mp (ht hx)).2⟩⟩

theorem restrict (J U s : Finset ℕ) : cut (J \ U) s = cut J s \ U := by
  ext x
  simp only [cut,mem_filter,mem_sdiff]
  exact and_right_comm

end Pin26


namespace Pin26
open Finset Clock26 Color26

theorem free (V J R B : Finset ℕ) (hj : J ⊆ V) (hr : R ⊆ J) (hd : Disjoint V B)
    (ev : ∀ S : Finset ℕ, S ⊆ J → S.image Clock26.T = S → Even (S ∩ R).card) :
    (V.powerset.filter fun s => cut J (s ∪ B) = R).card =
      2^(V \ J).card * (J.powerset.filter (fun S => S.image Clock26.T = S)).card := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply mul_right_cancel₀ (pow_ne_zero J.card (show (2 : ℝ) ≠ 0 by simp))
  calc
    _ = ∑ s ∈ V.powerset, ∑ S ∈ J.powerset,
        phi T (s ∪ B) S * (-1:ℝ)^(S ∩ R).card := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      exact sum_congr rfl fun s _ => (dual T J (s ∪ B) R hr).symm
    _ = ((J.powerset.filter (fun S => S.image T = S)).card : ℝ) * 2^V.card := by
      rw [sum_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun S hs => ?_
      have hS := mem_powerset.mp hs
      rw [← sum_mul, orthPin T V S B (hS.trans hj) hd]
      split
      · next he => rw [(ev S hS he).neg_one_pow, mul_one]
      · exact zero_mul _
    _ = _ := by
      have hc : V.card = (V \ J).card + J.card := by
        rw [card_sdiff_of_subset hj, Nat.sub_add_cancel (card_le_card hj)]
      rw [hc, pow_add, ← mul_assoc, mul_comm _ ((2:ℝ)^(V \ J).card)]

end Pin26

namespace Pin26
open Finset Clock26

private theorem pathBound {n a i : ℕ} {J A : Finset ℕ}
    (hj : J ⊆ E n) (ha : A ⊆ insert 2 (V n)) (hp : path J A a i) :
    T^[i] a ∈ insert 2 (V n) := by
  cases i with
  | zero => exact ha hp.1
  | succ i =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hv, ht⟩ := mem_filter.mp (hj (hp.2 i (Nat.lt_succ_self i)))
    have hlo : 3 ≤ T^[i] a := (mem_Icc.mp hv).1
    have h2 : 2 ≤ T (T^[i] a) := by
      rw [T]
      split <;> omega
    rw [mem_insert, V, mem_Icc]
    exact or_iff_not_imp_left.mpr fun hne => ⟨by omega, ht⟩

theorem fixed {n : ℕ} {J R A F s : Finset ℕ} (hj : J ⊆ E n)
    (h2 : 2 ∈ A) (ha : A ⊆ insert 2 (V n)) (hn : 2 ∉ F)
    (g : good J R A F) (hs : s ⊆ V n) :
    forced J R A F s ↔ s ∩ U n J A = B n J R A F := by
  classical
  constructor
  · intro h
    ext x
    rw [mem_inter, B, mem_filter]
    constructor
    · rintro ⟨hx, hu⟩
      obtain ⟨a,i,hp,he⟩ := (mem_filter.mp hu).2
      exact ⟨hu,a,i,hp,he,(h a i hp).mp (he.symm ▸ hx)⟩
    · rintro ⟨hu,a,i,hp,rfl,hb⟩
      exact ⟨(h a i hp).mpr hb, hu⟩
  · intro h a i hp
    rcases mem_insert.mp (pathBound hj ha hp) with he | hv
    · have hp0 : path J A 2 0 := ⟨h2, by simp⟩
      have hb : bit R F a i = bit R F 2 0 := g a 2 i 0 hp hp0 he
      have h2s : 2 ∉ s := fun hx => by
        have := (mem_Icc.mp (hs hx)).1
        omega
      rw [he, hb]
      simp [h2s, bit, hn]
    · have hu : T^[i] a ∈ U n J A := mem_filter.mpr ⟨hv, a, i, hp, rfl⟩
      constructor
      · intro hx
        have hxB : T^[i] a ∈ B n J R A F := h ▸ mem_inter.mpr ⟨hx, hu⟩
        obtain ⟨b,j,hq,he,hb⟩ := (mem_filter.mp hxB).2
        exact (g a b i j hp hq he.symm).trans hb
      · intro hb
        have hxB : T^[i] a ∈ B n J R A F :=
          mem_filter.mpr ⟨hu, a, i, hp, rfl, hb⟩
        rw [← h] at hxB
        exact (mem_inter.mp hxB).1

end Pin26


namespace Pin26
open Finset Clock26

private theorem bit_step (R F : Finset ℕ) (a i : ℕ) :
    (¬ (bit R F a i = 1 ↔ bit R F a (i+1) = 1)) ↔ T^[i] a ∈ R := by
  unfold bit
  rw [range_add_one, filter_insert]
  have hi : i ∉ (range i).filter (fun t => T^[t] a ∈ R) := by simp
  by_cases h : T^[i] a ∈ R
  · rw [ite_eq_left h, card_insert_of_notMem hi]
    exact iff_of_true (by omega) h
  · simp [h]

private theorem flip_cancel {p q t : Prop} (h : (¬ (p ↔ q)) ↔ (¬ (p ↔ t))) : q ↔ t := by
  by_cases hp : p
  · exact not_iff_not.mp (by simpa [hp] using h)
  · simpa [hp] using h

theorem toForce {J R A F s : Finset ℕ} (ha : s ∩ A = F) (he : cut J s = R) :
    forced J R A F s := by
  intro a i
  induction i with
  | zero =>
    intro p
    have hf : a ∈ F ↔ a ∈ s := by rw [← ha]; simp [p.1]
    by_cases hx : a ∈ s <;> simp [bit,hf,hx]
  | succ i ih =>
    intro p
    have pi : path J A a i := ⟨p.1, fun t ht => p.2 t (by omega)⟩
    have hj : T^[i] a ∈ J := p.2 i (Nat.lt_succ_self _)
    have h : (¬ (T^[i] a ∈ s ↔ T (T^[i] a) ∈ s)) ↔ T^[i] a ∈ R := by
      rw [← he]
      simp [cut,hj]
    have g := bit_step R F a i
    rw [← ih pi] at g
    rw [Function.iterate_succ_apply']
    exact flip_cancel (h.trans g.symm)

theorem toGood {J R A F s : Finset ℕ} (hs : forced J R A F s) :
    good J R A F := by
  intro a b i j hp hq heq
  have e : bit R F a i = 1 ↔ bit R F b j = 1 := by
    rw [← hs a i hp, ← hs b j hq, heq]
  unfold bit at e ⊢
  omega

theorem fromForce {J R A F s : Finset ℕ} {n : ℕ} (hj : J ⊆ E n) (hr : R ⊆ J) (hf : F ⊆ A)
    (hs : forced J R A F s) (he : cut (J \ U n J A) s = R \ U n J A) :
    s ∩ A = F ∧ cut J s = R := by
  constructor
  · ext x
    by_cases hx : x ∈ A
    · have h := hs x 0 ⟨hx,by simp⟩
      by_cases hfx : x ∈ F <;> simp [bit, hfx] at h <;> simp [hx,hfx,h]
    · simp [hx, show x ∉ F from fun h => hx (hf h)]
  · ext x
    by_cases hx : x ∈ J
    · have hv : x ∈ V n := (mem_filter.mp (hj hx)).1
      have hu : x ∈ U n J A ↔ reach J A x := by simp [U, hv]
      by_cases hux : x ∈ U n J A
      · obtain ⟨a,i,hp,rfl⟩ := hu.mp hux
        have hq : path J A a (i+1) := by
          refine ⟨hp.1,fun t ht => ?_⟩
          by_cases e : t = i
          · exact e.symm ▸ hx
          · exact hp.2 t (by omega)
        have hz := hs a (i+1) hq
        rw [Function.iterate_succ_apply'] at hz
        rw [cut, mem_filter, and_iff_right hx, hs a i hp, hz]
        exact bit_step R F a i
      · have h : x ∈ cut (J \ U n J A) s ↔ x ∈ R \ U n J A := by rw [he]
        simpa [cut,hux] using h
    · simp [cut,hx,show x ∉ R from fun h => hx (hr h)]

end Pin26


open Clock26 Pin26 Finset
theorem Conjectures.Collatz.TracePinnedEdges : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); ∀ (n : ℕ) (J R A F : Finset ℕ), J ⊆ E n → R ⊆ J → 2 ∈ A → A ⊆ insert 2 (V n) → F ⊆ A → 2 ∉ F →
    let P : ℕ → ℕ → Prop := fun a i => a ∈ A ∧ ∀ t : ℕ, t < i → T^[t] a ∈ J
    let c : ℕ → ℕ → ℕ := fun a i => ((if a ∈ F then 1 else 0) + ((Finset.range i).filter (fun t => T^[t] a ∈ R)).card) % 2
    let U := (V n).filter (fun x => ∃ a i : ℕ, P a i ∧ T^[i] a = x)
    let G : Prop := (∀ S : Finset ℕ, S ⊆ J → S.image T = S → Even (S ∩ R).card) ∧
      (∀ a b i j : ℕ, P a i → P b j → T^[i] a = T^[j] b → c a i = c b j)
    let L := ((V n).powerset.filter (fun s => s ∩ A = F ∧ J.filter (fun x => ¬ (x ∈ s ↔ T x ∈ s)) = R)).card
    L = if G then 2 ^ ((V n) \ (J ∪ U)).card * (((J \ U).powerset.filter (fun S => S.image T = S)).card) else 0)) := by
  classical
  dsimp only
  intro n J R A F hj hr h2 ha hf hn
  let u := U n J A
  let b := B n J R A F
  let ok : Prop := (∀ S : Finset ℕ, S ⊆ J → S.image T = S → Even (S ∩ R).card) ∧ good J R A F
  let p (s : Finset ℕ) := s ∩ A = F ∧ cut J s = R
  let q (s : Finset ℕ) := cut (J \ u) s = R \ u
  change ((V n).powerset.filter p).card = if ok then
    2^((V n) \ (J ∪ u)).card * (((J \ u).powerset.filter (fun S => S.image T = S)).card) else 0
  split
  · next g =>
      have sub : u ⊆ V n := filter_subset _ _
      have su : b ⊆ u := filter_subset _ _
      have equiv (s : Finset ℕ) (hs : s ⊆ V n) : p s ↔ s ∩ u = b ∧ q s := by
        rw [show s ∩ u = b ↔ forced J R A F s from (fixed hj h2 ha hn g.2 hs).symm]
        constructor
        · rintro ⟨e,cs⟩
          exact ⟨toForce e cs, by unfold q; rw [Pin26.restrict,cs]⟩
        rintro ⟨f,r⟩
        exact fromForce hj hr hf f r
      rw [Pin26.choose (V n) u b sub su p q equiv]
      have jv : J ⊆ V n := hj.trans (filter_subset _ _)
      have hd : Disjoint (V n \ u) b := disjoint_left.mpr
        (fun _ hx hy => (mem_sdiff.mp hx).2 (su hy))
      have ev (S : Finset ℕ) (h : S ⊆ J \ u) (inv : S.image T = S) :
          Even (S ∩ (R \ u)).card := by
        have hS : S ∩ (R \ u) = S ∩ R := by
          ext x
          simp only [mem_inter, mem_sdiff]
          exact ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,(mem_sdiff.mp (h e.1)).2⟩⟩
        rw [hS]
        exact g.1 S (h.trans sdiff_subset) inv
      have e := Pin26.free (V n \ u) (J \ u) (R \ u) b
        (sdiff_subset_sdiff jv (Subset.refl u)) (sdiff_subset_sdiff hr (Subset.refl u)) hd ev
      have eq : (V n \ u) \ (J \ u) = V n \ (J ∪ u) := by
        ext x
        simp only [mem_sdiff,mem_union]
        by_cases hx : x ∈ u <;> simp [hx]
      rw [eq] at e
      exact e
  · next bad =>
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro s hs
      obtain ⟨_,a,c⟩ := mem_filter.mp hs
      exact bad ⟨Color26.evenOf T J R s c,toGood (toForce a c)⟩
