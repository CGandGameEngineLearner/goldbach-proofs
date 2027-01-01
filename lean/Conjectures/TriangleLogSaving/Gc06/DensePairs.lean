import Conjectures.TriangleLogSaving.Gc06.Mass
import Conjectures.TriangleLogSaving.Gc06.Vap

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
namespace TileC
open GreenTao Finset Filter Real
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {l : ℕ} {β ρ : ℝ} {S : Finset (ZMod N)}

private def hit (l : ℕ) (ρ : ℝ) (S : Finset (ZMod N)) (x z d : ZMod N) : ℝ :=
  if 0 < d.val ∧ ρ*N + (100*l:ℝ)*d.val + z.val ≤ (x.val:ℝ) ∧ prog l S x d ∧ prog l S z d
  then 1 else 0

private def crowd (l : ℕ) (ρ : ℝ) (S : Finset (ZMod N)) (t : ZMod N)
    (u : ZMod N × ZMod N) := ∑ x : ZMod N, hit l ρ S x (u.1-x-t) u.2

private lemma rich (t : ZMod N) (a : ℝ) (ha : 0 < a)
    (h : a*N^3 ≤ ∑ d : ZMod N, ∑ x : ZMod N, ∑ z : ZMod N, hit l ρ S x z d) :
    ∃ E : Finset (ZMod N × ZMod N), a/2*N^2 ≤ (E.card:ℝ) ∧
      ∀ u ∈ E, a/2*N ≤ crowd l ρ S t u := by
  have total : (∑ u, crowd l ρ S t u) =
      ∑ d : ZMod N, ∑ x : ZMod N, ∑ z : ZMod N, hit l ρ S x z d := by
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun d _ => ?_
    unfold crowd
    rw [sum_comm]
    exact sum_congr rfl fun x _ =>
      Equiv.sum_comp ((Equiv.subRight x).trans (Equiv.subRight t)) (fun z => hit l ρ S x z d)
  have high (u : ZMod N × ZMod N) (_ : u ∈ univ) : crowd l ρ S t u ≤ (N:ℝ) := by
    calc
      _ ≤ ∑ _x : ZMod N, (1:ℝ) := by
        refine sum_le_sum fun x _ => ?_
        unfold hit
        split <;> norm_num
      _ = _ := by simp [ZMod.card]
  have hp := popular univ (crowd l ρ S t) (a/2*N) N (by positivity) high (by
    rw [total]
    refine le_trans (le_of_eq ?_) h
    simp [ZMod.card]
    ring)
  rw [card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul] at hp
  refine ⟨univ.filter (fun u => a/2*N ≤ crowd l ρ S t u), ?_, fun u hu => (mem_filter.mp hu).2⟩
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  apply le_of_mul_le_mul_right _ hn
  convert hp using 1
  ring

private lemma localOK (x z d : ZMod N) (hd : 0 < d.val)
    (hu : 100*x.val ≤ 51*N) (hv : 50*N ≤ 100*z.val)
    (h : (100*l:ℝ)*d.val + z.val ≤ (x.val:ℝ)) : loc l x z d := by
  have hh : 100*l*d.val + z.val ≤ x.val := by exact_mod_cast h
  unfold loc
  rw [ZMod.val_sub (by omega : z.val ≤ x.val)]
  rw [mul_assoc] at hh
  rw [mul_assoc]
  exact ⟨hd, by omega, by omega⟩

omit [NeZero N] in
private lemma prodSmall (hb : 0 < β) (hb1 : β ≤ 1) (P : Finset ℤ) (hp : P ⊆ window l)
    (f : ZMod N → ℝ) (x d : ZMod N) (h : prog l S x d) (t : ZMod N)
    (ht : ∀ y ∈ S, β ≤ f (y+t)) :
    β^(window l).card ≤ ∏ i ∈ P, f (x+t+i*d) := by
  calc
    _ ≤ β^P.card := pow_le_pow_of_le_one hb.le hb1 (card_le_card hp)
    _ = ∏ _i ∈ P, β := (prod_const _).symm
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ => hb.le) fun i hi => ?_
      have hi' := mem_Icc.mp (hp hi)
      rw [add_right_comm]
      exact ht _ (h i (by omega))

private lemma pay (hb : 0 < β) (hb1 : β ≤ 1) (P Q : Finset ℤ)
    (hp : P ⊆ window l) (hq : Q ⊆ window l) (f g : ZMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (t v w : ZMod N) (ht : v+w = t)
    (hv : ∀ x ∈ S, β ≤ f (x+v)) (hw : ∀ x ∈ S, β ≤ g (x+w))
    (sep : ∀ x ∈ S, ∀ z ∈ S, ∀ d : ZMod N, 0 < d.val →
      ρ*N + (100*l:ℝ)*d.val + z.val ≤ (x.val:ℝ) → loc l (x+v) (z+w) d)
    (u : ZMod N × ZMod N) :
    (β^(window l).card)^2 * crowd l ρ S t u ≤ mass l P Q f g u.1 u.2 := by
  unfold mass crowd
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight v)
    (fun x => test l P Q f g x (u.1-x) u.2)]
  refine sum_le_sum fun x _ => ?_
  change _ ≤ test l P Q f g (x+v) (u.1-(x+v)) u.2
  let z := u.1-x-t
  rw [show u.1-(x+v) = z+w by unfold z; rw [← ht]; abel]
  unfold hit
  split
  · rename_i hh
    obtain ⟨hd,hs,hx,hz⟩ := hh
    have hxx : x ∈ S := by simpa using hx 0 (by simp)
    have hzz : z ∈ S := by simpa [z] using hz 0 (by simp)
    rw [test, ite_eq_left (sep x hxx z hzz _ hd hs), mul_one, sq]
    exact mul_le_mul (prodSmall hb hb1 P hp f x _ hx v hv)
      (prodSmall hb hb1 Q hq g z _ hz w hw) (by positivity)
      (prod_nonneg fun _ _ => hf _)
  · rw [mul_zero, test]
    split
    · exact mul_nonneg (prod_nonneg fun _ _ => hf _) (prod_nonneg fun _ _ => hg _)
    · exact le_rfl

theorem densePairs (l : ℕ) (hl : 1 ≤ l) (α β : ℝ) (ha : 0 < α) (hb : 0 < β) (hb1 : β ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ m : ℕ, 0 < m ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N.Prime → N₀ ≤ N →
    ∀ (f g : ZMod N → ℝ), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
    ∀ (t : ZMod N) (S : Finset (ZMod N)), α*N ≤ (S.card:ℝ) →
    (∀ x ∈ S, 50*N ≤ 100*x.val ∧ 100*x.val ≤ 51*N ∧
      50*N ≤ 100*(x+t).val ∧ 100*(x+t).val ≤ 51*N ∧
      |((x+t).val:ℝ)-x.val| ≤ (N:ℝ)/m ∧ β ≤ f x ∧ β ≤ g (x+t)) →
    ∃ E : Finset (ZMod N × ZMod N), c*N^2 ≤ (E.card:ℝ) ∧
    ∀ u ∈ E, ∀ P Q : Finset ℤ, P ⊆ window l → Q ⊆ window l →
      c*N ≤ mass l P Q f g u.1 u.2 ∧ c*N ≤ mass l P Q g f u.1 u.2 := by
  obtain ⟨ρ,a,hρ,ha',K,hv⟩ := vap l hl α ha
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ρ)
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  let B := (β^(window l).card)^2
  have hB : 0 < B := by unfold B; positivity
  let c := min (a/2) (B*(a/2))
  refine ⟨c, by unfold c; positivity, m, by exact_mod_cast hm', K, ?_⟩
  intro N _ hn hN f g hf hg t S hc hs
  obtain ⟨E,hE,he⟩ := rich (l := l) (ρ := ρ) (S := S) t a ha'
    (hv N hn hN S (fun x hx => ⟨(hs x hx).1,(hs x hx).2.1⟩) hc)
  refine ⟨E, le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hE, ?_⟩
  intro u hu P Q hp hq
  have small : (N:ℝ)/m ≤ ρ*N := by
    rw [div_le_iff₀ hm']
    have h := (div_lt_iff₀ hρ).mp hm
    linarith [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) N)]
  have base : c*N ≤ B*crowd l ρ S t u := by
    calc
      _ ≤ B*(a/2)*N := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (he u hu) hB.le
  have f0 (x : ZMod N) (hx : x ∈ S) : β ≤ f (x+0) := by
    rw [add_zero]
    exact (hs x hx).2.2.2.2.2.1
  have gt (x : ZMod N) (hx : x ∈ S) : β ≤ g (x+t) := (hs x hx).2.2.2.2.2.2
  constructor
  · refine base.trans (pay hb hb1 P Q hp hq f g hf hg t 0 t (zero_add _) f0 gt ?_ u)
    intro x hx z hz d hd hd'
    rw [add_zero]
    refine localOK _ _ _ hd (hs x hx).2.1 (hs z hz).2.2.1 ?_
    linarith [(abs_le.mp (hs z hz).2.2.2.2.1).2]
  · refine base.trans (pay hb hb1 P Q hp hq g f hg hf t t 0 (add_zero _) gt f0 ?_ u)
    intro x hx z hz d hd hd'
    rw [add_zero]
    refine localOK _ _ _ hd (hs x hx).2.2.2.1 (hs z hz).1 ?_
    linarith [(abs_le.mp (hs x hx).2.2.2.2.1).1]

end
end TileC
