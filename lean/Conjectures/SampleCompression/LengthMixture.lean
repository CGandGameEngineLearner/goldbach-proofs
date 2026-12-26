import Mathlib

noncomputable section
namespace MixComplete
open Classical Finset

variable {X : Type} [Fintype X]

private def agrees (S : Finset (X × Bool)) (f : X → Bool) : Prop :=
  ∀ x b, (x, b) ∈ S → f x = b

private def completions (T : Finset (X × Bool)) : Finset (X → Bool) :=
  univ.filter (agrees T)

private lemma mem_completions {S : Finset (X × Bool)} {f : X → Bool} :
    f ∈ completions S ↔ agrees S f := by
  simp [completions]

/-- Record the former values on the new examples before overwriting them. -/
private lemma card_bound {S T : Finset (X × Bool)} {h : X → Bool}
    (hs : agrees S h) (ht : T ⊆ S) :
    (completions T).card ≤ (completions S).card * 2 ^ (S.card - T.card) := by
  let setBits (f : X → Bool) (x : X) := if ∃ b, (x, b) ∈ S then h x else f x
  have ok (f : X → Bool) : setBits f ∈ completions S := by
    refine mem_completions.mpr fun x b hx => ?_
    unfold setBits
    rw [ite_eq_left (show ∃ c, (x, c) ∈ S from ⟨b, hx⟩), hs x b hx]
  let record (f : ↥(completions T)) : ↥(completions S) × (↥(S \ T) → Bool) :=
    (⟨setBits f.val, ok f.val⟩, fun s => f.val s.val.1)
  have hinj : Function.Injective record := by
    intro f g e
    apply Subtype.ext
    funext x
    by_cases hx : ∃ b, (x, b) ∈ S
    · obtain ⟨b, hb⟩ := hx
      by_cases hbt : (x, b) ∈ T
      · exact (mem_completions.mp f.property x b hbt).trans
          (mem_completions.mp g.property x b hbt).symm
      exact congrFun (congrArg Prod.snd e) ⟨(x, b), mem_sdiff.mpr ⟨hb, hbt⟩⟩
    · have he : setBits f.val x = setBits g.val x :=
        congrFun (congrArg (fun u => u.1.val) e) x
      simpa only [setBits, ite_eq_right hx] using he
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, Finset.card_sdiff_of_subset ht] using Fintype.card_le_of_injective record hinj

/-- Sample uniformly among all completions. Inconsistent inputs use the
uniform law on all Boolean functions so that every row is normalized. -/
theorem uniform (X : Type) [Fintype X] :
    ∃ q : Finset (X × Bool) → (X → Bool) → ℝ,
      ((∀ T f, 0 ≤ q T f) ∧ (∀ T, (∑ f, q T f) = 1)) ∧
      ∀ S : Finset (X × Bool), (∃ h : X → Bool, ∀ x b, (x,b) ∈ S → h x = b) →
        ∀ T : Finset (X × Bool), T ⊆ S →
          (1 : ℝ) / 2 ^ (S.card - T.card) ≤
            ∑ f : X → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0 := by
  let rows (T : Finset (X × Bool)) :=
    if (completions T).Nonempty then completions T else univ
  have pos (T : Finset (X × Bool)) : (0 : ℝ) < (rows T).card := by
    apply Nat.cast_pos.mpr
    apply Finset.card_pos.mpr
    unfold rows
    split
    · assumption
    · exact univ_nonempty
  let q (T : Finset (X × Bool)) (f : X → Bool) : ℝ :=
    if f ∈ rows T then 1 / (rows T).card else 0
  refine ⟨q, ⟨?_, ?_⟩, ?_⟩
  · intro T f
    unfold q
    split <;> positivity
  · intro T
    simp only [q, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
      nsmul_eq_mul, one_div, mul_inv_cancel₀ (pos T).ne']
  · rintro S ⟨h, hs⟩ T ht
    have hsub : completions S ⊆ completions T :=
      fun _ hf => mem_completions.mpr fun x b hx => mem_completions.mp hf x b (ht hx)
    have he : rows T = completions T :=
      ite_eq_left ⟨h, hsub (mem_completions.mpr hs)⟩
    have hc : (rows T).card ≤ (completions S).card * 2 ^ (S.card - T.card) := by
      rw [he]
      exact card_bound (h := h) hs ht
    rw [← sum_filter]
    have filt : (univ.filter fun a : X → Bool => ∀ x b, (x,b) ∈ S → a x = b) =
        completions S := by
      ext f
      simp only [mem_filter, mem_univ, true_and, mem_completions, agrees]
    rw [filt]
    have heq (f) (hf : f ∈ completions S) : q T f = 1 / (rows T).card :=
      ite_eq_left (by rw [he]; exact hsub hf)
    rw [sum_congr rfl heq, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one,
      div_le_div_iff₀ (by positivity) (pos T), one_mul]
    exact_mod_cast hc

end MixComplete
end

namespace MixShort
open scoped Classical

private theorem choose_lower {k : ℕ} (hk : 3 ≤ k) (t : ℕ) (ht : 0 < t) (h : t < k) :
    2 ^ (t + 1) ≤ (k + t).choose t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases he : t = 0
    · subst t
      rw [Nat.choose_one_right]
      omega
    have prev := ih (by omega) (by omega)
    apply (Nat.mul_le_mul_right_iff (Nat.succ_pos t)).mp
    rw [← Nat.add_assoc, ← Nat.add_one_mul_choose_eq, pow_succ]
    calc
      _ = (2 * (t + 1)) * 2 ^ (t + 1) := by
        change 2 ^ (t + 1) * 2 * (t + 1) = _
        ring
      _ ≤ _ := Nat.mul_le_mul (by omega) prev

theorem lower (X : Type) [Fintype X] (S : Finset (X × Bool)) (k : ℕ)
    (hk : 3 ≤ k) (hs : S.card < 2*k) (w : Finset (X × Bool) → ℝ)
    (nw : ∀ T, 0 ≤ w T)
    (hw : ∀ T, T ⊆ S → (if T.card < k then (1 : ℝ) else 1/2) / 2 ^ (S.card - T.card) ≤ w T) :
    1 ≤ ∑ T ∈ S.powerset, if T.card ≤ k then w T else 0 := by
  have layer (j : ℕ) (hj : j ≤ k) :
      (S.card.choose j : ℝ) * ((if j < k then (1 : ℝ) else 1/2) / 2 ^ (S.card - j)) ≤
        ∑ T ∈ S.powerset, if T.card ≤ k then w T else 0 := by
    calc
      _ = ∑ _T ∈ S.powersetCard j, (if j < k then (1 : ℝ) else 1/2) / 2 ^ (S.card - j) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ ∑ T ∈ S.powersetCard j, if T.card ≤ k then w T else 0 := by
        refine Finset.sum_le_sum fun T hT => ?_
        obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hT
        rw [ite_eq_left (hcard.trans_le hj), ← hcard]
        exact hw T hsub
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hT => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1)
        (fun T _ _ => by split <;> first | exact nw T | exact le_rfl)
  rcases lt_trichotomy S.card k with h | h | h
  · simpa [h] using layer S.card h.le
  · refine le_trans ?_ (layer (k-1) (by omega))
    rw [h, ite_eq_left (by omega : k-1 < k), Nat.choose_symm (by omega : 1 ≤ k),
      Nat.choose_one_right, show k-(k-1) = 1 by omega]
    have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · refine le_trans ?_ (layer k le_rfl)
    have hl := choose_lower hk (S.card - k) (by omega) (by omega)
    rw [Nat.add_sub_of_le h.le, Nat.choose_symm h.le] at hl
    have hr : (2 : ℝ) ^ (S.card - k + 1) ≤ S.card.choose k := by exact_mod_cast hl
    rw [ite_eq_right (lt_irrefl k), ← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [pow_succ] at hr
    linarith

end MixShort

namespace LengthLaw
noncomputable section
open scoped Classical
variable {X : Type} [Fintype X]

abbrev Kernel (X : Type) := Finset (X × Bool) → (X → Bool) → ℝ
def Law (q : Kernel X) : Prop := (∀ T f, 0 ≤ q T f) ∧ (∀ T, (∑ f, q T f) = 1)
def hit (q : Kernel X) (T S : Finset (X × Bool)) : ℝ :=
  ∑ f : X → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0

lemma scale (S T : Finset (X × Bool)) (q r : Kernel X) (c : ℝ)
    (h : ∀ f, c * q T f ≤ r T f) : c * hit q T S ≤ hit r T S := by
  unfold hit
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  split
  · exact h f
  · simp

def wt (n : ℕ) : ℝ := 1 / (2 * (n+1 : ℝ) * (n+1+1))
lemma reserve (n : ℕ) :
    (∑ i ∈ Finset.range n, wt i) = 1/2 - 1 / (2 * ((n:ℝ)+1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, wt, Nat.cast_succ]
    field_simp
    ring

def mix (k N : ℕ) (p : Kernel X) (q : ℕ → Kernel X) : Kernel X := fun T f =>
  if T.card < k then p T f else
    (1 - ∑ i ∈ Finset.range N, wt i) * p T f +
      ∑ i ∈ Finset.range N, wt i * q (i+1) T f

lemma rem (N : ℕ) : 1/2 ≤ 1 - ∑ i ∈ Finset.range N, wt i := by
  rw [reserve]
  linarith [show 0 ≤ (1:ℝ) / (2 * ((N:ℝ)+1)) by positivity]

lemma mix_law (k N : ℕ) {p : Kernel X} {q : ℕ → Kernel X} (hp : Law p)
    (hq : ∀ m, Law (q m)) : Law (mix k N p q) := by
  have hw : 0 ≤ 1 - ∑ i ∈ Finset.range N, wt i := le_trans (by norm_num) (rem N)
  constructor
  · intro T f
    unfold mix
    split
    · exact hp.1 T f
    · exact add_nonneg (mul_nonneg hw (hp.1 T f))
        (Finset.sum_nonneg (fun i _ => mul_nonneg (by unfold wt; positivity) ((hq _).1 _ _)))
  · intro T
    by_cases h : T.card < k
    · simpa only [mix, if_pos h] using hp.2 T
    simp only [mix, if_neg h, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hp.2, Finset.sum_comm]
    have hsum (i) : ∑ f, wt i * q (i+1) T f = wt i := by
      rw [← Finset.mul_sum, (hq (i+1)).2, mul_one]
    simp only [hsum]
    ring

lemma all_lengths (H : Set (X → Bool)) (k : ℕ) (hk : 3 ≤ k)
    (h : ∀ m : ℕ, 2*k ≤ m → ∃ q : Kernel X, Law q ∧
      ∀ S : Finset (X × Bool), (∃ g ∈ H, ∀ x b, (x,b) ∈ S → g x = b) → S.card = m →
        2 * (m : ℝ) * ((m : ℝ) + 1) ≤ ∑ T ∈ S.powersetCard k, hit q T S) :
    ∃ r : Kernel X, Law r ∧ ∀ S : Finset (X × Bool), (∃ g ∈ H, ∀ x b, (x,b) ∈ S → g x = b) →
      1 ≤ ∑ T ∈ S.powerset, if T.card ≤ k then hit r T S else 0 := by
  obtain ⟨p,hp,hpS⟩ := MixComplete.uniform X
  have ev (m : ℕ) : ∃ q : Kernel X, Law q ∧ (2*k ≤ m →
      ∀ S : Finset (X × Bool), (∃ g ∈ H, ∀ x b, (x,b) ∈ S → g x = b) → S.card = m →
        2 * (m : ℝ) * ((m : ℝ) + 1) ≤ ∑ T ∈ S.powersetCard k, hit q T S) := by
    by_cases hm : 2*k ≤ m
    · obtain ⟨q,hq,e⟩ := h m hm
      exact ⟨q,hq,fun _ => e⟩
    · exact ⟨p,hp,fun e => (hm e).elim⟩
  choose q hq he using ev
  let N := Fintype.card (X × Bool)
  let r := mix k N p q
  have hr : Law r := mix_law k N hp hq
  refine ⟨r,hr,?_⟩
  intro S hS
  have hn (T) : 0 ≤ hit r T S := by
    refine Finset.sum_nonneg fun f _ => ?_
    split
    · exact hr.1 T f
    · exact le_rfl
  have wn (i : ℕ) (T f) : 0 ≤ wt i * q (i+1) T f :=
    mul_nonneg (by unfold wt; positivity) ((hq _).1 T f)
  by_cases small : S.card < 2*k
  · apply MixShort.lower X S k hk small (fun T => hit r T S) hn
    intro T ht
    have hu : 1 / (2:ℝ)^(S.card - T.card) ≤ hit p T S := by
      obtain ⟨g,_,hg⟩ := hS
      exact hpS S ⟨g,hg⟩ T ht
    by_cases hkT : T.card < k
    · rw [if_pos hkT]
      simpa only [hit, r, mix, if_pos hkT] using hu
    rw [if_neg hkT]
    calc
      _ ≤ 1/2 * hit p T S := by
        convert mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 1/2 by norm_num) using 1
        ring
      _ ≤ _ := by
        apply scale
        intro f
        simp only [r, mix, if_neg hkT]
        exact (mul_le_mul_of_nonneg_right (rem N) (hp.1 T f)).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => wn i T f)))
  let i := S.card - 1
  have hi : S.card = i+1 := by unfold i; omega
  have hiN : i ∈ Finset.range N := by
    have hN : S.card ≤ N := Finset.card_le_univ S
    exact Finset.mem_range.mpr (by omega)
  have e := he (i+1) (by omega) S hS hi
  let g := fun T : Finset (X × Bool) => if T.card ≤ k then hit r T S else 0
  calc
    (1:ℝ) = wt i * (2 * ((i+1:ℕ):ℝ) * (((i+1:ℕ):ℝ) + 1)) := by
      rw [wt, Nat.cast_add, Nat.cast_one, one_div, inv_mul_cancel₀ (by positivity)]
    _ ≤ wt i * ∑ T ∈ S.powersetCard k, hit (q (i+1)) T S := mul_le_mul_of_nonneg_left e (by unfold wt; positivity)
    _ ≤ ∑ T ∈ S.powersetCard k, g T := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro T ht
      have ht' := (Finset.mem_powersetCard.mp ht).2
      simp only [g, if_pos ht'.le]
      apply scale
      intro f
      simp only [r, mix, if_neg (not_lt_of_ge ht'.ge)]
      apply le_add_of_nonneg_of_le
      · exact mul_nonneg (le_trans (by norm_num) (rem N)) (hp.1 T f)
      · exact Finset.single_le_sum (f := fun j => wt j * q (j+1) T f) (fun j _ => wn j T f) hiN
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun T hT => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
      · intro T _ _
        unfold g
        split
        · exact hn T
        · exact le_rfl

end
end LengthLaw

theorem Conjectures.SampleCompression.LengthMixture : (by
  classical
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let law (X : Type) [Fintype X] (q : Finset (X × Bool) → (X → Bool) → ℝ) : Prop :=
    (∀ T f, 0 ≤ q T f) ∧ (∀ T, (∑ f, q T f) = 1)
  let hit (X : Type) [Fintype X] (q : Finset (X × Bool) → (X → Bool) → ℝ)
      (T S : Finset (X × Bool)) : ℝ :=
    ∑ f : X → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0
  let many (X : Type) [Fintype X] (H : Set (X → Bool)) (k m : ℕ) : Prop :=
    ∃ q, law X q ∧ ∀ S, real X H S → S.card = m →
      2 * (m : ℝ) * ((m : ℝ) + 1) ≤ ∑ U ∈ S.powersetCard k, hit X q U S
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (k : ℕ), 3 ≤ k →
    (∀ m : ℕ, 2*k ≤ m → many X H k m) →
    ∃ q, law X q ∧ ∀ S, real X H S →
      1 ≤ ∑ T ∈ S.powerset, if T.card ≤ k then hit X q T S else 0) := by
  intro real law hit many X _ H k hk h
  exact LengthLaw.all_lengths H k hk h
