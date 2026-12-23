import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Shift
import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Engine
import Mathlib.Data.Nat.Cast.Order.Field

/- Apache-2.0. Uniform tail estimates for unqueried square divisors. -/
namespace OrdinaryQ
open Finset Filter Topology
open scoped Classical
noncomputable section

def valQ (p : ℕ) : ℝ := 1 / ((p:ℝ)*p)

theorem reciprocal_tail {K X : ℕ} (hk : 0 < K) (h : K ≤ X) :
    ∑ q ∈ Ioc K X, valQ q ≤ 1/(K:ℝ)-1/(X:ℝ) := by
  induction X,h using Nat.le_induction with
  | base => simp
  | succ X hx ih =>
    rw [← insert_Ioc_right_eq_Ioc_add_one hx, sum_insert (by simp)]
    have xx : 0 < (X:ℝ) := by exact_mod_cast (hk.trans_le hx)
    have h1 : valQ (X+1) ≤ 1/(X:ℝ)-1/((X:ℝ)+1) := by
      unfold valQ
      push_cast
      field_simp
      linarith
    push_cast
    linarith

def Over (K : ℕ) : Event := fun m => ∃ p : ℕ, K < p ∧ p*p ∣ m

theorem over_bound (s : Sample) {K : ℕ} (hk : 0 < K) : mass s (Over K) ≤ 1/(K:ℝ) := by
  apply le_of_tendsto (mass_lim s _)
  apply Eventually.filter_mono s.top
  filter_upwards [eventually_ge_atTop K] with x hx
  have xx : 0 < (x:ℝ) := by exact_mod_cast (hk.trans_le hx)
  let D := fun p : ℕ => (Ioc 0 x).filter fun m => p*p ∣ m
  have hsub : (Icc 1 x).filter (Over K) ⊆ (Ioc K x).biUnion D := by
    intro m hm
    obtain ⟨h1,p,hp,hd⟩ := mem_filter.mp hm
    obtain ⟨hm0,hmx⟩ := mem_Icc.mp h1
    exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hp,(Nat.le_of_dvd hm0
      (dvd_of_mul_right_dvd hd)).trans hmx⟩,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm0,hmx⟩,hd⟩⟩
  unfold freq
  rw [div_le_iff₀ xx]
  have he : (((Icc 1 x).filter (Over K)).card : ℝ) ≤ ∑ p ∈ Ioc K x, ((D p).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine he.trans ((sum_le_sum (g:=fun p => valQ p * x) ?_).trans ?_)
  · intro p _
    unfold D valQ
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    exact (Nat.cast_div_le (α:=ℝ)).trans (by push_cast; apply le_of_eq; ring)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right ((reciprocal_tail hk hx).trans
    (sub_le_self _ (by positivity))) xx.le

theorem mass_cover (s : Sample) (E H : Event) (D : ℕ → Event) (S : Finset ℕ)
    (h : ∀ x, 0 < x → E x → H x ∨ ∃ p ∈ S, D p x) :
    mass s E ≤ mass s H + ∑ p ∈ S, mass s (D p) := by
  induction S using Finset.induction_on generalizing E with
  | empty =>
    rw [sum_empty, add_zero]
    exact mass_mono s fun x hx he => (h x hx he).resolve_right (by simp)
  | @insert p S hp ih =>
    rw [split_mass s E (D p), sum_insert hp, add_left_comm (mass s H)]
    apply add_le_add (mass_mono s fun _ _ e => e.2)
    apply ih
    intro x hx he
    rcases h x hx he.1 with h1|⟨q,hq,hq'⟩
    · exact Or.inl h1
    rcases mem_insert.mp hq with rfl|hq
    · exact (he.2 hq').elim
    exact Or.inr ⟨q,hq,hq'⟩

def Reserve (F : Finset ℕ) (t : ℕ) :=
  ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 2 < q ∧ q ∉ F) →
    (∑ q ∈ S, valQ q) * unitN ≤ (t : ℝ)

theorem Reserve.step {F : Finset ℕ} {t p : ℕ} (h : Reserve F t)
    (hp : p.Prime) (ho : 2 < p) (hf : p ∉ F) :
    Reserve (insert p F) (t-unitN/(p*p)) := by
  intro S hs
  have hn : p ∉ S := fun h1 => (hs p h1).2.2 (mem_insert_self ..)
  have h1 := h (insert p S) (by
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact ⟨hp,ho,hf⟩
    exact ⟨(hs q hq).1,(hs q hq).2.1,fun e => (hs q hq).2.2 (mem_insert_of_mem e)⟩)
  rw [sum_insert hn, add_mul] at h1
  have hv : (((unitN/(p*p):ℕ)):ℝ) ≤ valQ p * unitN :=
    Nat.cast_div_le.trans (by unfold valQ; push_cast; apply le_of_eq; ring)
  have ht : (t:ℝ) ≤ ↑(t-unitN/(p*p):ℕ) + ↑(unitN/(p*p):ℕ) := by
    exact_mod_cast (show t ≤ t-unitN/(p*p) + unitN/(p*p) by omega)
  linarith

theorem Win.last {m B : ℕ} (hw : Win m B) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ ¬ p ∣ B ∧ p*p ∣ m := by
  induction hw with
  | @finish A p hp ho hf _ hd => exact ⟨p,hp,ho,hf,hd⟩
  | more _ _ _ _ _ _ ih =>
    obtain ⟨p,hp,ho,hf,hd⟩ := ih
    exact ⟨p,hp,ho,fun e => hf (dvd_mul_of_dvd_left e _),hd⟩

theorem leaf_bound {B t : ℕ} {F : Finset ℕ} {E : Event} {w : ℝ}
    (h : State B F E w) (hr : Reserve F t) (s : Sample) :
    mass s (good B E)*unitN ≤ w*t := by
  have hu : 0 < (unitN:ℝ) := by norm_num [unitN]
  have hw := h.2.1.nonneg
  have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).mul_const (unitN:ℝ)
  rw [zero_mul] at ht
  rw [← sub_nonpos]
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with K hk
  let S := (Icc 3 K).filter fun q => q.Prime ∧ q ∉ F
  have hs (q : ℕ) (hq : q ∈ S) : q.Prime ∧ 2 < q ∧ q ∉ F :=
    ⟨(mem_filter.mp hq).2.1,(mem_Icc.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2.2⟩
  have h1 := mass_cover s (good B E) (Over K) (fun q => hit E (q*q)) S (by
    intro x _ he
    obtain ⟨q,hq,ho,hf,hd⟩ := he.2.last
    by_cases hh : K < q
    · exact Or.inl ⟨q,hh,hd⟩
    exact Or.inr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨ho,by omega⟩,hq,fun e =>
      hf (h.2.2.2 x he.1 q e ho (dvd_of_mul_right_dvd hd))⟩,he.1,hd⟩)
  have h2 : ∑ q ∈ S, mass s (hit E (q*q)) = w * ∑ q ∈ S, valQ q := by
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨hp,_,hf⟩ := hs q hq
    have hc (p : ℕ) (he : p ∈ F) : Nat.Coprime p q :=
      (Nat.coprime_primes (h.2.2.1 p he) hp).mpr (fun e => hf (e ▸ he))
    rw [(h.2.1.twice hp.pos hc).value s,div_div]
    unfold valQ
    ring
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_right
    (h1.trans (add_le_add (over_bound s hk) le_rfl)) hu.le
  linarith only [h3,mul_le_mul_of_nonneg_left (hr S hs) hw]

end
end OrdinaryQ
