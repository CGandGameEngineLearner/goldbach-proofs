import Mathlib
import Conjectures.TriangleLogSaving.Lc07

/-!
# Exact costs of the two-colour correlation parity test

Use the five switches of LC07. A directed cyclic edge contributes one
to the monochromatic count unless it crosses the cut. Modulo two, the
crossing count is the sum of the degrees on the selected side. Thus each
readout, in sign coordinates, is a signed Walsh character.

The 32 shifts below realize every character. Each shift carries a packed
certificate of membership or nonmembership at the two neighbours of each
switch column. Fixed columns only affect the constant sign. Walsh expansion
then reduces degree-d interpolation to coverage by sums of at most d words.
For degree two the obstruction with eight readings is proved by comparing
two characters on the five excess subsets.
-/


noncomputable section
namespace QC8
open Finset

abbrev Word := Finset (Fin 5)
def chi (w b : Word) : ℝ := ∏ i ∈ w, if i ∈ b then (-1:ℝ) else 1
def mix {n : ℕ} (p : Fin n → Word) (I : Finset (Fin n)) : Word :=
  univ.filter fun i => (I.filter fun j => i ∈ p j).card % 2 = 1
def Can (n d : ℕ) : Prop :=
  ∃ p : Fin n → Word, ∀ w : Word, ∃ I : Finset (Fin n), I.card ≤ d ∧ mix p I = w

def Reads (f : Word → ℕ) (w : Word) : Prop :=
  ∃ c : ℝ, c^2 = 1 ∧ ∀ b, (if f b = 1 then (-1:ℝ) else 1) = c * chi w b
def Test (H : Finset ℕ) (f : Word → ℕ → ℕ) (n d : ℕ) : Prop :=
  ∃ (h : Fin n → ℕ) (a : Finset (Fin n) → ℝ),
    (∀ i, h i ∈ H) ∧ (∀ I, a I ≠ 0 → I.card ≤ d) ∧
    ∀ b : Word, let T := Finset.univ.filter fun i => f b (h i) = 1
                (∑ I ∈ T.powerset, a I) = (if b = Finset.univ then (1:ℝ) else 0)

open scoped Classical


namespace Cost

lemma mono {n N d D : ℕ} (hn : n ≤ N) (hd : d ≤ D) (h : Can n d) : Can N D := by
  obtain ⟨p,hp⟩ := h
  let e : Fin n ↪ Fin N := Fin.castLEEmb hn
  let q : Fin N → Word := Function.extend e p (fun _ => ∅)
  have he (i : Fin n) : q (e i) = p i := e.injective.extend_apply _ _ _
  refine ⟨q,?_⟩
  intro w
  obtain ⟨I,hI,rfl⟩ := hp w
  refine ⟨I.map e, by rw [card_map]; exact hI.trans hd, ?_⟩
  ext i
  simp [mix, filter_map, he]

lemma five : Can 5 5 := by
  refine ⟨fun i => {i},fun w => ⟨w, card_finset_fin_le w, ?_⟩⟩
  ext i
  by_cases hi : i ∈ w <;> simp [mix, Finset.filter_eq, hi]

def col6 : Fin 6 → Word := ![{0},{1},{2},{3},{4},univ]
def col9 : Fin 9 → Word := ![{0},{1},{2},{3},{4},{0,1},{0,2},{1,2},univ]
def bits (a b c d e : Bool) : Word := univ.filter fun i => ![a,b,c,d,e] i = true

lemma showBits (w : Word) :
    bits (decide (0∈w)) (decide (1∈w)) (decide (2∈w)) (decide (3∈w)) (decide (4∈w)) = w := by
  ext j
  fin_cases j <;> simp [bits]

lemma cert (a b c d e : Bool) :
    (∃ I : Finset (Fin 6), I.card ≤ 3 ∧ mix col6 I = bits a b c d e) ∧
    (∃ I : Finset (Fin 9), I.card ≤ 2 ∧ mix col9 I = bits a b c d e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · exact ⟨⟨∅, by decide, by decide +kernel⟩, ⟨∅, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{4}, by decide, by decide +kernel⟩, ⟨{4}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{3}, by decide, by decide +kernel⟩, ⟨{3}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{3,4}, by decide, by decide +kernel⟩, ⟨{3,4}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{2}, by decide, by decide +kernel⟩, ⟨{2}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{2,4}, by decide, by decide +kernel⟩, ⟨{2,4}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{2,3}, by decide, by decide +kernel⟩, ⟨{2,3}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,1,5}, by decide, by decide +kernel⟩, ⟨{5,8}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{1}, by decide, by decide +kernel⟩, ⟨{1}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{1,4}, by decide, by decide +kernel⟩, ⟨{1,4}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{1,3}, by decide, by decide +kernel⟩, ⟨{1,3}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,2,5}, by decide, by decide +kernel⟩, ⟨{6,8}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{1,2}, by decide, by decide +kernel⟩, ⟨{7}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,3,5}, by decide, by decide +kernel⟩, ⟨{4,7}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,4,5}, by decide, by decide +kernel⟩, ⟨{3,7}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,5}, by decide, by decide +kernel⟩, ⟨{0,8}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0}, by decide, by decide +kernel⟩, ⟨{0}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,4}, by decide, by decide +kernel⟩, ⟨{0,4}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,3}, by decide, by decide +kernel⟩, ⟨{0,3}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,3,4}, by decide, by decide +kernel⟩, ⟨{7,8}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,2}, by decide, by decide +kernel⟩, ⟨{6}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,2,4}, by decide, by decide +kernel⟩, ⟨{4,6}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,2,3}, by decide, by decide +kernel⟩, ⟨{3,6}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{1,5}, by decide, by decide +kernel⟩, ⟨{1,8}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,1}, by decide, by decide +kernel⟩, ⟨{5}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,1,4}, by decide, by decide +kernel⟩, ⟨{4,5}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,1,3}, by decide, by decide +kernel⟩, ⟨{3,5}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{2,5}, by decide, by decide +kernel⟩, ⟨{2,8}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{0,1,2}, by decide, by decide +kernel⟩, ⟨{0,7}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{3,5}, by decide, by decide +kernel⟩, ⟨{3,8}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{4,5}, by decide, by decide +kernel⟩, ⟨{4,8}, by decide, by decide +kernel⟩⟩
  · exact ⟨⟨{5}, by decide, by decide +kernel⟩, ⟨{8}, by decide, by decide +kernel⟩⟩

lemma six : Can 6 3 := by
  refine ⟨col6,fun w => ?_⟩
  rw [← showBits w]
  exact (cert _ _ _ _ _).1

lemma nine : Can 9 2 := by
  refine ⟨col9,fun w => ?_⟩
  rw [← showBits w]
  exact (cert _ _ _ _ _).2

lemma single {n : ℕ} (p : Fin n → Word) (j : Fin n) : mix p {j} = p j := by
  ext i
  by_cases hi : i ∈ p j <;> simp [mix,filter_singleton,hi]

lemma one : Can 31 1 := by
  let U := (univ : Finset Word).erase ∅
  have hsize : Fintype.card ↥U = 31 := by
    dsimp [U]
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ _), card_univ]
    norm_num [Word,Fintype.card_finset]
  let e : Fin 31 ≃ ↥U := (Fintype.equivFinOfCardEq hsize).symm
  refine ⟨fun i => (e i).val,fun w => ?_⟩
  by_cases hw : w = ∅
  · exact ⟨∅,by simp, by simp [mix,hw]⟩
  · have hu : w ∈ U := mem_erase.mpr ⟨hw,mem_univ _⟩
    obtain ⟨j,hj⟩ := e.surjective ⟨w,hu⟩
    refine ⟨{j},by simp,?_⟩
    rw [single]
    exact congrArg Subtype.val hj

lemma lowerOne {n : ℕ} (h : Can n 1) : 31 ≤ n := by
  obtain ⟨p,hp⟩ := h
  have cov : (univ : Finset Word) ⊆ insert ∅ (univ.image p) := by
    intro w _
    obtain ⟨I,hI,rfl⟩ := hp w
    by_cases h : I = ∅
    · subst I
      simp [mix]
    · have ho : I.card = 1 := le_antisymm hI (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
      obtain ⟨j,rfl⟩ := card_eq_one.mp ho
      rw [single]
      exact mem_insert_of_mem (mem_image_of_mem p (mem_univ _))
  have hs : (univ : Finset Word).card ≤ (univ : Finset (Fin n)).card + 1 :=
    (card_le_card cov).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  norm_num [Word,Fintype.card_finset] at hs
  omega

lemma lowFour : ¬ Can 5 4 := by
  rintro ⟨p,hp⟩
  let U := (univ : Finset Word).erase univ
  have cov : (univ : Finset Word) ⊆ U.image (mix p) := by
    intro w _
    obtain ⟨I,hI,hIw⟩ := hp w
    refine mem_image.mpr ⟨I,mem_erase.mpr ⟨?_, mem_univ _⟩,hIw⟩
    rintro rfl
    simp at hI
  have hs : (univ : Finset Word).card ≤ U.card := (card_le_card cov).trans card_image_le
  dsimp [U] at hs
  rw [card_erase_of_mem (mem_univ _)] at hs
  norm_num [Word,Fintype.card_finset] at hs

lemma lowFive : ¬ Can 4 5 := by
  rintro ⟨p,hp⟩
  have hs : Function.Surjective (mix p) := by
    intro w
    obtain ⟨I,_,hw⟩ := hp w
    exact ⟨I,hw⟩
  have h := Fintype.card_le_of_surjective _ hs
  norm_num [Word,Fintype.card_finset] at h

lemma exactCost {k d : ℕ} (up : Can (k+1) d) (low : ¬ Can k d) :
    ∀ n, Can n d ↔ k+1 ≤ n := by
  intro n
  refine ⟨fun h => ?_,fun h => mono h le_rfl up⟩
  by_contra! hn
  exact low (mono (by omega) le_rfl h)

end Cost

theorem costs (h8 : ¬ Can 8 2) :
    (∀ n, Can n 1 ↔ 31 ≤ n) ∧ (∀ n, Can n 2 ↔ 9 ≤ n) ∧
    (∀ n, Can n 3 ↔ 6 ≤ n) ∧ (∀ n, Can n 4 ↔ 6 ≤ n) ∧
    (∀ n, Can n 5 ↔ 5 ≤ n) := by
  exact ⟨fun _ => ⟨Cost.lowerOne,fun h => Cost.mono h le_rfl Cost.one⟩,
    Cost.exactCost Cost.nine h8,
    Cost.exactCost Cost.six (fun h => Cost.lowFour (Cost.mono le_rfl (by decide) h)),
    Cost.exactCost (Cost.mono le_rfl (by decide) Cost.six) Cost.lowFour,
    Cost.exactCost Cost.five Cost.lowFive⟩


namespace Eight

abbrev Index := Finset (Fin 8)

def bit (b : Word) (i : Fin 5) : ℤ := if i ∈ b then -1 else 1
def sign (b w : Word) : ℤ := ∏ i ∈ b, bit w i

lemma sign_val (b w : Word) : sign b w = 1 ∨ sign b w = -1 := by
  unfold sign bit
  rw [← prod_filter, prod_const]
  exact neg_one_pow_eq_or ..

lemma swap (b w : Word) : sign b w = sign w b := by
  unfold sign bit
  rw [← prod_filter, ← prod_filter, filter_mem_eq_inter, filter_mem_eq_inter, inter_comm]

lemma orthogonal {b c : Word} (ne : b ≠ c) :
    ∑ w : Word, sign b w * sign c w = 0 := by
  have diff : ∃ i, ¬ (i ∈ b ↔ i ∈ c) := by
    by_contra! h
    exact ne (Finset.ext h)
  obtain ⟨i, hi⟩ := diff
  calc
    _ = ∑ w ∈ (univ : Word).powerset, ∏ j ∈ w, (bit b j * bit c j) := by
      rw [powerset_univ]
      refine sum_congr rfl fun w _ => ?_
      rw [swap b w, swap c w, prod_mul_distrib]
      rfl
    _ = ∏ j : Fin 5, (1 + bit b j * bit c j) := (prod_one_add _).symm
    _ = 0 := by
      apply prod_eq_zero (mem_univ i)
      unfold bit
      split_ifs <;> norm_num <;> tauto

lemma sign_mix (p : Fin 8 → Word) (b : Word) (I : Index) :
    sign b (mix p I) = ∏ j ∈ I, sign b (p j) := by
  unfold sign
  rw [prod_comm (s := I)]
  refine prod_congr rfl fun i _ => ?_
  unfold bit
  rw [← prod_filter, prod_const, neg_one_pow_eq_ite]
  simp only [mix, mem_filter, mem_univ, true_and, Nat.even_iff]
  split_ifs <;> first | rfl | omega

lemma sum_pairs (s : Index) (f : Fin 8 → ℤ) (hf : ∀ j, f j ^ 2 = 1) :
    2 * (∑ I ∈ s.powersetCard 2, ∏ j ∈ I, f j) = (∑ j ∈ s, f j)^2 - s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show (∅ : Index).powersetCard 2 = ∅ from powersetCard_eq_empty.mpr (by simp)]
    simp
  | @insert i s hi ih =>
    have avoid (I : Index) (hI : I ∈ s.powersetCard 1) : i ∉ I :=
      fun hx => hi ((mem_powersetCard.mp hI).1 hx)
    have inj : Set.InjOn (insert i) (↑(s.powersetCard 1) : Set Index) := by
      intro I hI J hJ e
      have eq := congrArg (fun T : Index => T.erase i) e
      simpa only [erase_insert (avoid I hI), erase_insert (avoid J hJ)] using eq
    have disj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert i)) := by
      refine disjoint_left.mpr ?_
      intro I hI h
      obtain ⟨J, _, rfl⟩ := mem_image.mp h
      exact hi ((mem_powersetCard.mp hI).1 (mem_insert_self _ _))
    have eq : (∑ I ∈ s.powersetCard 1, ∏ j ∈ insert i I, f j) = f i * ∑ j ∈ s, f j := by
      calc
        _ = ∑ I ∈ s.powersetCard 1, f i * ∏ j ∈ I, f j :=
          sum_congr rfl fun I hI => prod_insert (avoid I hI)
        _ = _ := by rw [← mul_sum, powersetCard_one, sum_map]; simp
    rw [powersetCard_succ_insert hi 1, sum_union disj, sum_image inj, eq,
      sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith only [ih, hf i]

def cloud : Finset Index := insert ∅ ((univ : Index).powersetCard 1 ∪ univ.powersetCard 2)

lemma cloud_size : cloud.card = 37 := by
  unfold cloud
  rw [card_insert_of_notMem (by simp),
    card_union_of_disjoint (disjoint_powersetCard_of_ne (by decide : 1 ≠ 2) _ _),
    card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin]
  decide

lemma mem_cloud (I : Index) (h : I.card ≤ 2) : I ∈ cloud := by
  rw [cloud, mem_insert, mem_union, mem_powersetCard_univ, mem_powersetCard_univ,
    ← card_eq_zero]
  omega

lemma sum_cloud (f : Fin 8 → ℤ) (hf : ∀ j, f j ^ 2 = 1) :
    2 * (∑ I ∈ cloud, ∏ j ∈ I, f j) = (1 + ∑ j, f j)^2 - 7 := by
  have eq := sum_pairs univ f hf
  rw [card_univ, Fintype.card_fin] at eq
  norm_num at eq
  rw [cloud, sum_insert (by simp), prod_empty,
    sum_union (disjoint_powersetCard_of_ne (by decide : 1 ≠ 2) _ _),
    powersetCard_one, sum_map]
  simp only [Function.Embedding.coeFn_mk, prod_singleton]
  linarith only [eq]


lemma sign_mul (b c w : Word) :
    sign b w * sign c w = 1 ∨ sign b w * sign c w = -1 := by
  rcases sign_val b w with h|h <;> rcases sign_val c w with g|g <;> simp [h, g]

lemma agree (p : Fin 8 → Word) (S : Finset Index) (hs : S.card = 4) :
    ∃ b c : Word, b ≠ c ∧ ∀ I ∈ S, sign b (mix p I) * sign c (mix p I) = 1 := by
  let code (b : Word) (I : S) := decide (sign b (mix p I) = 1)
  have small : Fintype.card (S → Bool) < Fintype.card Word := by
    rw [Fintype.card_fun, Fintype.card_coe, hs]
    simp [Word]
  obtain ⟨b, c, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code small
  refine ⟨b, c, ne, ?_⟩
  intro I hi
  have same := congrFun eq ⟨I, hi⟩
  change decide (sign b (mix p I) = 1) = decide (sign c (mix p I) = 1) at same
  rcases sign_val b (mix p I) with h|h <;> rcases sign_val c (mix p I) with g|g <;>
    norm_num [h, g] at same <;> norm_num [h, g]

lemma noSquare (x : ℤ) : x ^ 2 ≠ 13 ∧ x ^ 2 ≠ 17 := by
  by_cases lo : -4 ≤ x
  · by_cases hi : x ≤ 4
    · interval_cases x <;> norm_num
    · have b : 5 ≤ x := by omega
      constructor <;> intro h <;> nlinarith
  · have b : x ≤ -5 := by omega
    constructor <;> intro h <;> nlinarith

lemma sum_identity (p : Fin 8 → Word) (b c : Word) :
    2 * (∑ I ∈ cloud, sign b (mix p I) * sign c (mix p I)) =
      (1 + ∑ j, sign b (p j) * sign c (p j))^2 - 7 := by
  have h (j : Fin 8) : (sign b (p j) * sign c (p j))^2 = 1 := by
    rcases sign_mul b c (p j) with h|h <;> rw [h] <;> norm_num
  simpa only [sign_mix, prod_mul_distrib] using
    sum_cloud (fun j => sign b (p j) * sign c (p j)) h

end Eight

open Eight in
theorem noEight : ¬ Can 8 2 := by
  rintro ⟨p, hp⟩
  choose pick size rep using hp
  have inj : Function.Injective pick := Function.LeftInverse.injective (g := mix p) rep
  let P : Finset Index := univ.image pick
  have sub : P ⊆ cloud := by
    intro I h
    obtain ⟨w, _, rfl⟩ := mem_image.mp h
    exact mem_cloud _ (size w)
  have cardP : P.card = 32 := by
    unfold P
    rw [card_image_of_injective _ inj]
    simp [Word]
  let R := cloud \ P
  have cardR : R.card = 5 := by
    rw [show R = cloud \ P from rfl, card_sdiff_of_subset sub, cloud_size, cardP]
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < R.card by omega)
  have four : (R.erase e).card = 4 := by rw [card_erase_of_mem he, cardR]
  obtain ⟨b, c, ne, eq⟩ := agree p _ four
  let score (I : Index) := sign b (mix p I) * sign c (mix p I)
  have orth : ∑ I ∈ P, score I = 0 := by
    unfold P
    rw [sum_image inj.injOn]
    simpa only [score, rep] using orthogonal ne
  have rem : ∑ I ∈ R.erase e, score I = 4 := by
    rw [sum_congr rfl (g := fun _ => (1 : ℤ)) eq, sum_const, four]
    norm_num
  have total : ∑ I ∈ cloud, score I = 4 + score e := by
    calc
      _ = (∑ I ∈ R, score I) + ∑ I ∈ P, score I := (sum_sdiff sub).symm
      _ = _ := by rw [orth, add_zero, ← sum_erase_add _ _ he, rem]
  have h := sum_identity p b c
  change 2 * (∑ I ∈ cloud, score I) = _ at h
  rw [total] at h
  have n := noSquare (1 + ∑ j, sign b (p j) * sign c (p j))
  rcases (show score e = 1 ∨ score e = -1 from sign_mul b c _) with ha|ha
  · exact n.2 (by linarith)
  · exact n.1 (by linarith)

namespace Walsh
variable {n d : ℕ}

lemma parity (m : ℕ) : (if m % 2 = 1 then (-1 : ℝ) else 1) = (-1:ℝ)^m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have he : Even m := Nat.even_iff.mpr h
    simp only [h, zero_ne_one, ite_false, he.neg_one_pow]
  · rw [ite_eq_left h, (Nat.odd_iff.mpr h).neg_one_pow]

lemma symm (w b : Word) : chi w b = chi b w := by
  simp only [chi, ← prod_filter, filter_mem_eq_inter, inter_comm w b]

lemma product (p : Fin n → Word) (I : Finset (Fin n)) (b : Word) :
    (∏ j ∈ I, chi (p j) b) = chi (mix p I) b := by
  calc
    _ = ∏ j ∈ I, chi b (p j) := prod_congr rfl (fun j _ => symm _ _)
    _ = ∏ i ∈ b, ∏ j ∈ I, if i ∈ p j then (-1:ℝ) else 1 := by
      unfold chi
      exact prod_comm
    _ = chi b (mix p I) := by
      refine prod_congr rfl ?_
      intro i _
      simp only [mix, mem_filter, mem_univ, true_and, ← prod_filter, prod_const, parity]
    _ = _ := symm _ _

lemma orth (p q : Word) :
    (∑ w : Word, chi w p * chi w q) = if p = q then (32:ℝ) else 0 := by
  let z := fun i : Fin 5 => (if i ∈ p then (-1:ℝ) else 1) *
    (if i ∈ q then (-1:ℝ) else 1)
  calc
    _ = ∏ i : Fin 5, (z i + 1) := by
      rw [prod_add_one, powerset_univ]
      exact sum_congr rfl (fun w _ => (prod_mul_distrib ..).symm)
    _ = _ := by
      by_cases h : p = q
      · subst q
        have hz (i : Fin 5) : z i + 1 = 2 := by
          unfold z
          split <;> norm_num
        simp only [hz, prod_const, card_univ, Fintype.card_fin, ite_true]
        norm_num
      · rw [ite_eq_right h]
        have hne : ∃ i : Fin 5, ¬ (i ∈ p ↔ i ∈ q) := by
          by_contra! hh
          exact h (Finset.ext hh)
        obtain ⟨i,hi⟩ := hne
        apply prod_eq_zero (mem_univ i)
        unfold z
        split_ifs <;> first | norm_num1; done | tauto

def rep (x : Word → Fin n → ℝ) (d : ℕ) : Prop :=
  ∃ a : Finset (Fin n) → ℝ,
    (∀ I, a I ≠ 0 → I.card ≤ d) ∧
    ∀ b : Word, (∑ I : Finset (Fin n), a I * ∏ i ∈ I, x b i) =
      (if b = univ then (1:ℝ) else 0)

lemma changeBase {x y : Word → Fin n → ℝ} (s t : ℝ)
    (h : ∀ b i, y b i = s*x b i + t) (hy : rep y d) : rep x d := by
  obtain ⟨a,ha,he⟩ := hy
  let k := fun I J : Finset (Fin n) => if J ⊆ I then s ^ J.card * t ^ (I \ J).card else 0
  have expand (I : Finset (Fin n)) (b : Word) :
      (∏ i ∈ I, y b i) = ∑ J : Finset (Fin n), k I J * ∏ i ∈ J, x b i := by
    have hf : I.powerset = univ.filter (fun J => J ⊆ I) := by
      ext J
      simp only [mem_powerset, mem_filter, mem_univ, true_and]
    simp only [h]
    rw [prod_add (fun i => s*x b i) (fun _ => t), hf, sum_filter]
    refine sum_congr rfl ?_
    intro J _
    unfold k
    by_cases hji : J ⊆ I
    · rw [ite_eq_left hji, ite_eq_left hji, prod_mul_distrib, prod_const, prod_const]
      ring
    · rw [ite_eq_right hji, ite_eq_right hji, zero_mul]
  refine ⟨fun J => ∑ I, a I * k I J, ?_, ?_⟩
  · intro J hj
    by_contra hJ
    apply hj
    apply sum_eq_zero
    intro I _
    by_cases hji : J ⊆ I
    · have ha' : a I = 0 := by
        by_contra hn
        exact hJ ((card_le_card hji).trans (ha I hn))
      rw [ha', zero_mul]
    · simp only [k, ite_eq_right hji, mul_zero]
  · intro b
    rw [← he b]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro I _
    rw [expand, mul_sum]
    exact sum_congr rfl (fun J _ => mul_assoc _ _ _)

def bits (f : Word → ℕ → ℕ) (h : Fin n → ℕ) (b : Word) (i : Fin n) : ℝ :=
  if f b (h i) = 1 then 1 else 0

def sign (f : Word → ℕ → ℕ) (h : Fin n → ℕ) (b : Word) (i : Fin n) : ℝ :=
  if f b (h i) = 1 then -1 else 1

lemma bitSum (f : Word → ℕ → ℕ) (h : Fin n → ℕ) (a : Finset (Fin n) → ℝ) (b : Word) :
    (∑ I : Finset (Fin n), a I * ∏ i ∈ I, bits f h b i) =
      ∑ I ∈ (univ.filter fun i => f b (h i) = 1).powerset, a I := by
  let T := univ.filter fun i => f b (h i) = 1
  have hf : T.powerset = univ.filter (fun I => I ⊆ T) := by ext; simp
  rw [hf, sum_filter]
  refine sum_congr rfl ?_
  intro I _
  by_cases hi : I ⊆ T
  · have hp : (∏ i ∈ I, bits f h b i) = 1 := by
      exact prod_eq_one (fun i hI => ite_eq_left (mem_filter.mp (hi hI)).2)
    rw [ite_eq_left hi, hp, mul_one]
  · obtain ⟨i, hI, hn⟩ := not_subset.mp hi
    have hn' : f b (h i) ≠ 1 := fun h' => hn (mem_filter.mpr ⟨mem_univ _, h'⟩)
    have hp : (∏ i ∈ I, bits f h b i) = 0 := prod_eq_zero hI (ite_eq_right hn')
    rw [ite_eq_right hi, hp, mul_zero]

lemma readProd {x : Word → Fin n → ℝ} {p : Fin n → Word} {c : Fin n → ℝ}
    (h : ∀ i b, x b i = c i * chi (p i) b) (I : Finset (Fin n)) (b : Word) :
    (∏ i ∈ I, x b i) = (∏ i ∈ I, c i) * chi (mix p I) b := by
  simp only [h, prod_mul_distrib, product]

lemma necessary {x : Word → Fin n → ℝ} {p : Fin n → Word} {c : Fin n → ℝ}
    (h : ∀ i b, x b i = c i * chi (p i) b) (hx : rep x d) :
    ∀ w : Word, ∃ I : Finset (Fin n), I.card ≤ d ∧ mix p I = w := by
  obtain ⟨a, ha, he⟩ := hx
  intro w
  by_contra! hmiss
  have hz (I : Finset (Fin n)) :
      (∑ b : Word, (a I * ∏ i ∈ I, x b i) * chi w b) = 0 := by
    by_cases hi : a I = 0
    · simp [hi]
    have hd := hmiss I (ha I hi)
    calc
      _ = (a I * ∏ i ∈ I, c i) * ∑ b : Word, chi b (mix p I) * chi b w := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro b _
        rw [readProd h, symm (mix p I) b, symm w b]
        ring
      _ = 0 := by rw [orth, ite_eq_right hd, mul_zero]
  have hv : chi w univ = 0 := by
    calc
      _ = ∑ b : Word, (if b = univ then (1:ℝ) else 0) * chi w b := by simp
      _ = ∑ b : Word, (∑ I : Finset (Fin n), a I * ∏ i ∈ I, x b i) * chi w b := by
        simp only [he]
      _ = 0 := by
        simp only [sum_mul]
        rw [sum_comm]
        exact sum_eq_zero (fun I _ => hz I)
  have hne : chi w univ ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    simp
  exact hne hv

lemma sufficient {x : Word → Fin n → ℝ} {p : Fin n → Word} {c : Fin n → ℝ}
    (hc : ∀ i, c i ^ 2 = 1) (h : ∀ i b, x b i = c i * chi (p i) b)
    (hp : ∀ w : Word, ∃ I : Finset (Fin n), I.card ≤ d ∧ mix p I = w) :
    rep x d := by
  choose I hi hi' using hp
  let v := fun w : Word => chi w univ * (∏ i ∈ I w, c i) / 32
  refine ⟨fun J => ∑ w : Word, if I w = J then v w else 0, ?_, ?_⟩
  · intro J hj
    by_contra hJ
    apply hj
    refine sum_eq_zero (fun w _ => ite_eq_right ?_)
    intro hw
    exact hJ (hw ▸ hi w)
  · intro b
    simp only [sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ w : Word, chi w b * chi w univ / 32 := by
        refine sum_congr rfl ?_
        intro w _
        simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
        rw [readProd h, hi']
        have hs : (∏ i ∈ I w, c i)^2 = 1 := by
          rw [← Finset.prod_pow]
          exact prod_eq_one (fun i _ => hc i)
        unfold v
        calc
          _ = (∏ i ∈ I w, c i)^2 * (chi w b * chi w univ / 32) := by ring
          _ = _ := by rw [hs, one_mul]
      _ = _ := by rw [← sum_div, orth]; split <;> norm_num

end Walsh

theorem criterion {H : Finset ℕ} {f : Word → ℕ → ℕ}
    (hu : ∀ j ∈ H, ∃ w, Reads (fun b => f b j) w)
    (hl : ∀ w, ∃ j ∈ H, Reads (fun b => f b j) w)
    (n d : ℕ) : Test H f n d ↔ Can n d := by
  constructor
  · rintro ⟨h, a, hh, ha, he⟩
    have hr : ∀ i : Fin n, ∃ w : Word, ∃ c : ℝ, c^2 = 1 ∧
        ∀ b, Walsh.sign f h b i = c * chi w b := fun i => hu (h i) (hh i)
    choose p c _hc hs using hr
    refine ⟨p, Walsh.necessary hs ?_⟩
    apply Walsh.changeBase (x := Walsh.sign f h) (y := Walsh.bits f h) (-1/2) (1/2)
    · intro b i
      unfold Walsh.bits Walsh.sign
      split <;> norm_num
    · exact ⟨a, ha, fun b => (Walsh.bitSum f h a b).trans (he b)⟩
  · rintro ⟨p, hp⟩
    have hr : ∀ i : Fin n, ∃ j ∈ H, ∃ c : ℝ, c^2 = 1 ∧
        ∀ b, (if f b j = 1 then (-1:ℝ) else 1) = c * chi (p i) b := fun i => hl (p i)
    choose h hh c hc hs using hr
    have hx : Walsh.rep (Walsh.sign f h) d := Walsh.sufficient hc hs hp
    have hy : Walsh.rep (Walsh.bits f h) d := by
      refine Walsh.changeBase (-2) 1 ?_ hx
      intro b i
      unfold Walsh.sign Walsh.bits
      split <;> norm_num
    obtain ⟨a, ha, he⟩ := hy
    exact ⟨h, a, hh, ha, fun b => (Walsh.bitSum f h a b).symm.trans (he b)⟩

open BandProof

def goF (h j : ℕ) := (j+h) % k
def goB (h j : ℕ) := (j+(k-h)) % k
def hit (j : ℕ) : ℕ := if j ∈ A then 1 else 0
def degH (h j : ℕ) := hit (goF h j) + hit (goB h j)
def adj (S : Finset ℕ) (h : ℕ) := (S.filter fun j => (j+h) % k ∈ S).card
def readBit (b : Word) (h : ℕ) := (adj (LC7.R b) h + adj (A \ LC7.R b) h) % 2

namespace Edge

def count (h : ℕ) (S T : Finset ℕ) : ℕ :=
  ∑ j ∈ S, if goF h j ∈ T then 1 else 0

lemma count_eq (h : ℕ) (S T : Finset ℕ) :
    count h S T = (S.filter fun j => goF h j ∈ T).card := by
  unfold count
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]

lemma splitSrc {S : Finset ℕ} (hs : S ⊆ A) (h : ℕ) (T : Finset ℕ) :
    count h (A \ S) T + count h S T = count h A T := by
  unfold count
  exact sum_sdiff hs

lemma splitDst {S : Finset ℕ} (hs : S ⊆ A) (h : ℕ) (T : Finset ℕ) :
    count h T (A \ S) + count h T S = count h T A := by
  unfold count
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  by_cases hj : goF h j ∈ S
  · simp [hj, hs hj]
  · simp [hj]

lemma lt_of_mem {j : ℕ} (hj : j ∈ A) : j < k := mem_range.mp (mem_filter.mp hj).1

lemma forward {h j : ℕ} (hh : h ≤ k) (hj : j < k) :
    goF h (goB h j) = j := by
  unfold goF goB
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hh, Nat.add_mod_right,
    Nat.mod_eq_of_lt hj]

lemma backward {h j : ℕ} (hh : h ≤ k) (hj : j < k) :
    goB h (goF h j) = j := by
  unfold goB goF
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le hh, Nat.add_mod_right,
    Nat.mod_eq_of_lt hj]

lemma reverseCount {S : Finset ℕ} (hs : S ⊆ A) {h : ℕ} (hh : h ≤ k) :
    (∑ j ∈ S, hit (goB h j)) = count h A S := by
  unfold hit
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one, count_eq]
  refine card_bij (fun j _ => goB h j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hjS,hjA⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hjA, by rwa [forward hh (lt_of_mem (hs hjS))]⟩
  · intro i hi j hj he
    have he' := congrArg (goF h) he
    rw [forward hh (lt_of_mem (hs (mem_filter.mp hi).1)),
      forward hh (lt_of_mem (hs (mem_filter.mp hj).1))] at he'
    exact he'
  · intro j hj
    obtain ⟨hjA, hjS⟩ := mem_filter.mp hj
    have he := backward hh (lt_of_mem hjA)
    exact ⟨goF h j, mem_filter.mpr ⟨hjS, by rwa [he]⟩, he⟩

lemma identity {S : Finset ℕ} (hs : S ⊆ A) {h : ℕ} (hh : h ≤ k) :
    adj S h + adj (A \ S) h + (∑ j ∈ S, degH h j) = adj A h + 2 * adj S h := by
  have diag (T : Finset ℕ) : adj T h = count h T T := (count_eq h T T).symm
  have hF : (∑ j ∈ S, hit (goF h j)) = count h S A := rfl
  simp only [diag, degH, sum_add_distrib, hF, reverseCount hs hh]
  have h₁ := splitSrc hs h A
  have h₂ := splitDst hs h (A \ S)
  have h₃ := splitSrc hs h S
  omega

end Edge

theorem readSign (b : Word) (h : ℕ) (hh : h ∈ Icc 1 (k/2)) :
    (if readBit b h = 1 then (-1:ℝ) else 1) =
      (-1:ℝ)^adj A h * (-1:ℝ)^(∑ j ∈ LC7.R b, degH h j) := by
  have he := Edge.identity (LC7.good.1 b).1 ((mem_Icc.mp hh).2.trans (Nat.div_le_self _ _))
  have hm : readBit b h = (adj A h + ∑ j ∈ LC7.R b, degH h j) % 2 := by
    unfold readBit
    omega
  rw [hm, ← pow_add]
  generalize adj A h + (∑ j ∈ LC7.R b, degH h j) = m
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have hp : Even m := Nat.even_iff.mpr h
    simp only [h, zero_ne_one, ite_false, hp.neg_one_pow]
  · rw [ite_eq_left h, (Nat.odd_iff.mpr h).neg_one_pow]

open BandProof

def ds (h : ℕ) (L : List ℕ) := (L.map (degH h)).sum
def block (i : Fin 5) := LC7.Plus i ++ LC7.Minus i
def mask (h : ℕ) : Word := univ.filter fun i => ds h (block i) % 2 = 1

private lemma maskPick (b c : Word) (i : Fin 5) (j : ℕ) (h : j ∈ LC7.pick b i) :
    j ∈ LC7.sw c ↔ (i ∈ c ↔ i ∈ b) := by
  unfold LC7.pick at h
  split at h
  · rename_i hb
    simpa only [hb, iff_true] using LC7.sw_positive i j h c
  · rename_i hb
    simpa only [hb, iff_false] using LC7.sw_negative i j h c

private lemma maskDisjoint (b : Word) :
    Set.PairwiseDisjoint (↑(univ : Word)) (fun i => (LC7.pick b i).toFinset) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro t ti tj
  have eq (c : Word) : (i ∈ c ↔ i ∈ b) ↔ (j ∈ c ↔ j ∈ b) :=
    (maskPick b c i t (List.mem_toFinset.mp ti)).symm.trans
      (maskPick b c j t (List.mem_toFinset.mp tj))
  have a := eq ∅
  have e := eq {i}
  simp [Ne.symm ne] at a e
  tauto

private lemma maskSum (h : ℕ) (b : Word) :
    (∑ j ∈ LC7.R b, degH h j) =
      (∑ i : Fin 5, ds h (LC7.pick b i)) + (∑ j ∈ LC7.Filler.toFinset, degH h j) := by
  rw [LC7.R, sum_union (LC7.swFillDisjoint b), LC7.sw, sum_biUnion (maskDisjoint b)]
  exact congrArg (· + ∑ j ∈ LC7.Filler.toFinset, degH h j) (sum_congr rfl fun i _ =>
    List.sum_toFinset _ (LC7.swNodup b i))

lemma maskSq (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private lemma maskFactor (h : ℕ) (b : Word) (i : Fin 5) :
    (-1 : ℝ) ^ ds h (LC7.pick b i) =
      (-1 : ℝ) ^ ds h (LC7.pick ∅ i) *
        (if i ∈ mask h then if i ∈ b then (-1 : ℝ) else 1 else 1) := by
  by_cases hi : i ∈ b
  · have parity : (if i ∈ mask h then (-1 : ℝ) else 1) =
        (-1 : ℝ) ^ ds h (block i) := by
      rw [neg_one_pow_eq_ite]
      simp only [mask, mem_filter, mem_univ, true_and, Nat.even_iff]
      split_ifs <;> first | rfl | omega
    have total : ds h (block i) = ds h (LC7.Plus i) + ds h (LC7.Minus i) := by
      rw [block, ds, List.map_append, List.sum_append]
      rfl
    simp only [LC7.pick, hi, ite_true, notMem_empty, ite_false]
    rw [parity, total, pow_add, ← mul_assoc, mul_comm _ ((-1 : ℝ) ^ ds h (LC7.Plus i)),
      mul_assoc, ← sq, maskSq, mul_one]
  · simp [LC7.pick, hi]

theorem maskSign (h : ℕ) : ∃ c : ℝ, c^2 = 1 ∧ ∀ b : Word,
    (-1 : ℝ)^(∑ j ∈ LC7.R b, degH h j) = c * chi (mask h) b := by
  refine ⟨(-1 : ℝ)^(∑ j ∈ LC7.R ∅, degH h j), maskSq _, ?_⟩
  intro b
  rw [maskSum, maskSum, pow_add, pow_add, ← prod_pow_eq_pow_sum univ (fun i => ds h (LC7.pick b i)),
    ← prod_pow_eq_pow_sum univ (fun i => ds h (LC7.pick ∅ i))]
  have eq := prod_congr (s₁ := univ) rfl (fun i _ => maskFactor h b i)
  rw [eq, prod_mul_distrib, ← prod_filter, filter_mem_eq_inter, univ_inter, chi]
  exact mul_right_comm _ _ _

open BandProof
def big : ℕ := 130086063543871112415462779159250002556175955886558279803628036572885802540340290407669389776669932540924811126993162649047650744188592330374757671833471111840989977044662048960596813833426942653787907969651227137134847519914081381033633603106842675317301883589126495356304264408747014320716317162231840225608170000770033713269392926179181895452009064055401582028455748547572085989860655744810984559206224296623321883528498940687966830159694836885234892886970548635890075437851009720534856484388412796404286342022141089103087527589712762990660945957923834573919029932599412493523540630239998859704632222304391425760118188888672496718932259702896097555652544161027613604014456376005936558433914569875739503627229487165878850260280253469364348138387429966349024649458976105608247243635521000025949946058297230517678658962240968412944438162642684618939515799937524176599229060472590820443224307695446781605276810278725861503436572348259666270890780567746129468898754252958909137562334230516733048802001808041289917940517121585276472570364154537312011260006333016031708163728205847709959928616580172519034237664939253077431264434492621758884097126056403798257268846255673274037072053919284212385619307118627165790074323060001615952271399173047484245415290073679897561153104688009640876780930913791163286578754918796610711042053506980747873579767117610339342783276705408550501881603430760250050299848596270868402403931517744595983817247860740993749895578613568403922675662446561977991887204207955261817079307857551896398707507243374362570388683782547930574887326173359231307464808412891959947963296910461410212607067583824660821318038154199101220963856118246374746632885709683596458042366539760805763828566304916021823699148507303186113175085653181420810731053418169968637874722187162346625509080234161362675925041077138258731622234973516224224815758973714251488529858137293946591263303869000632192864146550901854807951067390543445016142742653079706251131922468859352146635598587931549030088548155165746111542933035654201815262861802408182323464796151862751532415430696067205939565030740948667433810833015922179040891142061931033699160803518448388476576632627834379045543635833760596778423735155375932715506927643331823455225937175962379566589956909055665872879935251636896348617551882316921744156048945159140604187322691756286125917237906201430035883278011401703663920462978674893145034802111412360570293427728061526815867650625277875615942014945276235289964257640821376407819439524459672113168009863142505110220905745666018798670015414040091555014831513744355279707775416369
def rough : ℕ := 3935054948897865530948614763623061496586183812530939139520793677104303800606454521794466741508155929952442319141300822494246838872610262234056672846351068753082326996862700134039159219530291154678008338180355145649936516707749999236587122513158980602576666584823372180414955325459003698003144396118944122669105986000593575443153445063865066096365223153610065408646019156565466492464850742061661907678560698441177594573031443612308463481900125578687955631550931238066040348364352375732043222848168745470980743487936258534903731791288649414750854451642154631843694398153007658165663669895986497184246624849437036151192123748151081197241823215924425136651609028802182689971715653773723096515029644608479616516227193612234858078997997348749498391735626088833677961138636993650976402679920303384464003736776355640069419462232582315002478447295974022061146499701892434814540508614153992071220158443034513073325905274386384272929312591492231913306566851039188460061645990148659845464349937341540432866391079562985946032832104294068757537352671108593212001899301546480737082019669169868900399519668247099935104333904956041173292157114623133981971151373944269481279770147089979496416708690805627178761496894203861702642129077934229539803148464846968678071035593530891888265592931158293417418173715991615486776439508947886590517558430139088187709939486296050139167592050253359955997537920231706852335007451848449935609377958996123284208660070317411874900030851820731016598498474564119764020381885460483298779186058572847715730420538683874651735459466053496978710676200418643372674447347025303552156993015054394224733484189167052762372898143667655747198876186306922938897882061155736322553530366226991294885921003305105454868829427699341220039831070121376858877820711029482298152149877661186110184344657528399433914549897264750262252886710906383025792602585718226361592924532094055734535317398888889032729455570095280833982198965799673502543782106958446537067176863995353095030505184382625689725200094644936901292247444797616794574868712695830131827927770269011998712466704236382386679817106760839396242312501335851302674705851347084101273495486680998394423480009667894312232920892196113888760058667394109217101450548777113747753539892968342056185478160102385513118551636337028965268108226495075771194701371301484532515604378635941010477136600816561946222327637918002769565539438696409967830486075008685354755302056859174438140605543832387772567916716101560641596285893702363966195902097745941141299512485431026462782982277093489
theorem bigOK : big.Coprime (sweep 18 0) :=
  (combine (k := 17) (combine (k := 16) (combine (k := 15) (by decide +kernel) (by decide +kernel)) (combine (k := 15) (by decide +kernel) (by decide +kernel))) (combine (k := 16) (combine (k := 15) (by decide +kernel) (by decide +kernel)) (combine (k := 15) (by decide +kernel) (by decide +kernel))))
theorem roughOK : rough.Coprime (sweep 12 265 * sweep 9 0) := by decide +kernel


/- A tag of zero proves membership. The positive tags supply a failing
   bound, or a row and a small divisor of the row or its complement. -/
def entry (z t : ℕ) := N/4+1+2*(z+k*t)
def passRow (x : ℕ) : Bool :=
  N ≤ 4*x && 2*x < N && 2 ≤ N-x && N-x ≤ 2^36 && big % (N-x) == 0 &&
    1 < x && rough % x == 0 && x.sqrt^2 != x

theorem passRow_spec {x : ℕ} (hx : passRow x = true) :
    N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x := by
  simp only [passRow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at hx
  rcases hx with ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hm⟩,hp⟩,hr⟩,hs⟩
  refine ⟨ha,hb,certify (k := 18) hc hd (Nat.dvd_of_mod_eq_zero hm) bigOK,?_,hs⟩
  have hlo : 4361 < x.minFac := by
    by_contra! bad
    have hf := Nat.minFac_prime (show x ≠ 1 by omega)
    apply hf.ne_one
    refine Nat.eq_one_of_dvd_coprimes roughOK
      ((Nat.minFac_dvd x).trans (Nat.dvd_of_mod_eq_zero hr)) ?_
    by_cases h : 265 < x.minFac
    · exact dvd_mul_of_dvd_left (sweep_dvd h (by norm_num; omega)) _
    · exact dvd_mul_of_dvd_right (sweep_dvd hf.pos (by norm_num; omega)) _
  exact lt_of_lt_of_le (show N < 4362^3 from by decide +kernel) (Nat.pow_le_pow_left hlo _)

def valid (z u : ℕ) : Bool :=
  if u == 0 then
    z < k && passRow (entry z 0) && passRow (entry z 1) && passRow (entry z 2)
  else if u == 1 then N ≤ 2 * entry z 2
  else
    let p := u / 3
    let x := entry z (u % 3)
    2 ≤ p && ((p^3 ≤ N && x % p == 0) || (p < N-x && (N-x) % p == 0))

theorem inColumn (z t : ℕ) (ht : t < 3) : entry z t ∈ col z :=
  mem_image.mpr ⟨t,mem_range.mpr ht,rfl⟩


theorem valid_hit {z u : ℕ} (hu : valid z u = true) :
    hit z = (if u = 0 then 1 else 0) := by
  by_cases he : u = 0
  · subst u
    simp only [valid,beq_self_eq_true,ite_true,Bool.and_eq_true,decide_eq_true_eq] at hu
    have hm : z ∈ A := by
      refine mem_filter.mpr ⟨mem_range.mpr hu.1.1.1, ?_⟩
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      apply passRow_spec
      replace ht := mem_range.mp ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl
      · exact hu.1.1.2
      · exact hu.1.2
      · exact hu.2
    simp only [hit,hm,ite_true]
  have hm : z ∉ A := by
    intro hz
    have hall := (mem_filter.mp hz).2
    simp only [valid,beq_iff_eq,he,ite_false] at hu
    by_cases he' : u = 1
    · simp only [he',ite_true,decide_eq_true_eq] at hu
      exact (not_le_of_gt (hall _ (inColumn z 2 (by decide))).2.1) hu
    simp only [he',ite_false,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hu
    have ht := hall _ (inColumn z (u % 3) (Nat.mod_lt _ (by decide)))
    obtain ⟨hp,hh⟩ := hu
    rcases hh with ⟨hsmall,hdiv⟩|⟨hlt,hdiv⟩
    · have hd := Nat.minFac_le_of_dvd hp (Nat.dvd_of_mod_eq_zero hdiv)
      exact (not_le_of_gt ht.2.2.2.1) ((Nat.pow_le_pow_left hd 3).trans hsmall)
    · rcases (Nat.dvd_prime ht.2.2.1).mp (Nat.dvd_of_mod_eq_zero hdiv) with h|h <;> omega
  rw [hit, ite_eq_right hm, ite_eq_right he]


/- Each label occupies twenty bits. A bad label puts the accumulator above
   the cutoff and the remaining summands are nonnegative. -/
def scan (h : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | j::L, t =>
    let u := t % 1048576
    let v := (t / 1048576) % 1048576
    if valid (goF h j) u && valid (goB h j) v then
      ((if u = 0 then 1 else 0) + (if v = 0 then 1 else 0)) + scan h L (t / 1099511627776)
    else 10000

theorem scan_eq (h : ℕ) (L : List ℕ) (t : ℕ) (ht : scan h L t < 10000) :
    ds h L = scan h L t := by
  induction L generalizing t with
  | nil => simp [ds, scan]
  | cons j L ih =>
    rw [scan] at ht ⊢
    split at ht
    · rename_i hc
      rw [ite_eq_left hc]
      obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hc
      have hh := ih (t / 1099511627776) (by omega)
      change degH h j + ds h L = _
      rw [degH, valid_hit hu, valid_hit hv, hh]
    · omega


theorem scanned {h : ℕ} {i : Fin 5} {d : ℕ} (t : ℕ)
    (he : scan h (block i) t = d) (hd : d < 10000) : ds h (block i) = d :=
  (scan_eq _ _ _ (he.symm ▸ hd : scan h (block i) t < 10000)).trans he

theorem mask_eq {h a b c d e : ℕ} (h0 : ds h (block 0) = a)
    (h1 : ds h (block 1) = b) (h2 : ds h (block 2) = c)
    (h3 : ds h (block 3) = d) (h4 : ds h (block 4) = e) :
    mask h = Cost.bits (decide (a % 2=1)) (decide (b % 2=1)) (decide (c % 2=1))
      (decide (d % 2=1)) (decide (e % 2=1)) := by
  ext i
  fin_cases i <;> simp [mask, Cost.bits, h0, h1, h2, h3, h4]
end QC8
end
