import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ScS01aScoreSector

noncomputable section

namespace Conjectures.Bsd.SgCapacityScreenV1.ScoreSector

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.SgCapacityScreenV1
open Conjectures.Bsd.SgCapacityScreenV1.P
open Filter Topology
open scoped Classical

-- === RankCircuits/ScoreSector/Mono.lean ===



open scoped Classical
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

open Trial
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v) {U : Y → K} {u : Y → ℝ}

lemma sector_le_of_pull_mul
    {f : Y → X} {g : Y → K}
    (hw : (ScoreSector.IsScore L) w) (hf : M.Local L f) (hg : M.Pure g)
    (he : ∀ y, U y = T (f y) * g y)
    (hi : ∀ y, U y ≠ 0 → u y + Real.log (v (g y)) ≤ w (f y)) :
    (ScoreSector.sector P) M u U ≤ (ScoreSector.sector P) L w T := by
  refine (ScoreSector.sector_le_of_hist P) fun t ht a ha => ?_
  have heq : t.read U = t.read g a • t.read (fun y => T (f y)) := by
    funext b
    rw [Pi.smul_apply, smul_eq_mul, ht.read_eq hg a b, mul_comm]
    simp only [Trial.read, he, Finset.prod_mul_distrib]
  have hp : t.read U ≠ 0 := fun e => ha (congrFun e _)
  obtain ⟨hc, hb⟩ : t.read g a ≠ 0 ∧ t.read (fun y => T (f y)) a ≠ 0 := by
    rwa [heq, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at ha

  have heprice :
      P.real t.M (t.read U) =
      Real.log (v (t.read g a)) + P.real t.M (t.read (fun y => T (f y))) := by
    apply WithBot.coe_eq_coe.mp
    rw [← fp_val_eq_real P.toFlexPrice _ hp, heq, P.val_smul, logBot, ite_eq_right ((map_ne_zero v).mpr hc),
      fp_val_eq_real P.toFlexPrice _ (fun e => hb (congrFun e _)), WithBot.coe_add]
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_)
    ((ScoreSector.payoff_le_sector P) ((ht.push hf).flat hw) hb)
  unfold payoff
  refine div_le_div_of_nonneg_right ?_ t.cast_len_pos.le
  rw [heprice, add_comm (Real.log _), add_assoc, add_comm (Real.log _)]
  refine add_le_add le_rfl ?_
  unfold score
  rw [Trial.read, map_prod, Real.log_prod, ← Finset.sum_add_distrib]
  · exact Finset.sum_le_sum fun _ _ => hi _ (read_ne_zero_iff.mp ha _)
  · exact fun _ _ => (map_ne_zero v).mpr (read_ne_zero_iff.mp hc _)

lemma sector_score_mono (hw : (ScoreSector.IsScore L) w) (hi : ∀ x, T x ≠ 0 → w' x ≤ w x) :
    (ScoreSector.sector P) L w' T ≤ (ScoreSector.sector P) L w T :=
  (ScoreSector.sector_le_of_pull_mul P) hw L.local_id (L.pure_const 1) (by simp) (by simpa)

lemma sector_score_congr (hw : (ScoreSector.IsScore L) w) (hw' : (ScoreSector.IsScore L) w')
    (hi : ∀ x, T x ≠ 0 → w x = w' x) :
    (ScoreSector.sector P) L w T = (ScoreSector.sector P) L w' T :=
  le_antisymm ((ScoreSector.sector_score_mono P) hw' (fun _ h => (hi _ h).le))
    ((ScoreSector.sector_score_mono P) hw (fun _ h => (hi _ h).ge))

lemma sector_ne_top [Finite X] (L : Layout S X) (w : X → ℝ) (T : X → K) :
    (ScoreSector.sector P) L w T ≠ ⊤ := by
  by_cases h : T = 0
  · rw [h, sector_zero_tensor]; exact bot_ne_top
  obtain ⟨c, hc⟩ := (Set.finite_range w).bddAbove
  have hh : ScoreSector.sector P L w T ≤ ScoreSector.sector P L (fun _ => c) T :=
    (ScoreSector.sector_score_mono P) (ScoreSector.IsScore.const L c) (fun x _ => hc ⟨x, rfl⟩)
  rw [(ScoreSector.sector_const_score P) L _ h] at hh
  exact (hh.trans_lt (EReal.coe_lt_top _)).ne

lemma sector_le_deg_zero {d : X → ℝ} (hd : (ScoreSector.IsScore L) d) (w : X → ℝ) {U : X → K}
    (hneg : ∀ x, d x < 0 → T x = 0)
    (hzero : ∀ x, d x = 0 → U x = T x)
    (hoff : ∀ x, U x ≠ 0 → d x = 0) :
    (ScoreSector.sector P) L w U ≤ (ScoreSector.sector P) L w T := by
  refine (ScoreSector.sector_le_of_hist_flat P) fun t ht hw a ha => ?_
  have he : t.read U = t.read T := by
    funext b
    by_cases h : ∀ i, d (t.word b i) = 0
    · exact Finset.prod_congr rfl fun i _ => hzero _ (h i)
    have hU : t.read U b = 0 := by
      by_contra g
      exact h (fun _ => hoff _ (read_ne_zero_iff.mp g _))
    rw [hU]
    symm
    by_contra g

    have hsum : t.score d b = 0 := by
      rw [ht.flat hd b a]
      exact Finset.sum_eq_zero fun _ _ => hoff _ (read_ne_zero_iff.mp ha _)
    rw [score, Finset.sum_eq_zero_iff_of_nonneg] at hsum
    · exact h (fun _ => hsum _ (Finset.mem_univ _))
    · exact fun i _ => le_of_not_gt fun hn => read_ne_zero_iff.mp g i (hneg _ hn)
  rw [payoff, he]
  exact (ScoreSector.payoff_le_sector P) hw (he ▸ ha)

section

private def expandTrial [Finite Y] (t : Trial L) (M : Layout S Y) : Trial (L.prod M) where
  I := t.I
  A := t.A × (t.I → Y)
  M := t.M.prod (Layout.pi fun _ => M)
  word ay i := (t.word ay.1 i, ay.2 i)
  loc i s _ _ h := ⟨t.loc i s h.1, h.2 i⟩

lemma sector_le_of_contract [Fintype Y] (L : Layout S X) (M : Layout S Y) (w : X → ℝ)
    {D : X × Y → K} (he : ∀ x, T x = ∑ y, D (x,y)) :
    (ScoreSector.sector P) L w T ≤ (ScoreSector.sector P) (L.prod M) (fun z => w z.1) D := by
  refine (ScoreSector.sector_le P) fun t ht a ha => ?_
  let r := expandTrial t M
  have hp : P.val t.M (t.read T) ≤ P.val r.M (r.read D) := by
    have heq : t.read T = fun a => ∑ y : t.I → Y, r.read D (a,y) := by
      funext a
      rw [Trial.read]
      simp_rw [he]
      exact Fintype.prod_sum _
    rw [heq]
    exact fp_val_contract_le P.toFlexPrice t.M (Layout.pi fun _ => M) _
  rw [fp_val_eq_real P.toFlexPrice _ (fun h => ha (congrFun h a))] at hp
  have hne : r.read D ≠ 0 := fun h => by simp [h] at hp
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
  have hr : r.Flat (fun z => w z.1) := fun _ _ => ht _ _
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) ((ScoreSector.payoff_le_sector P) hr hb)
  rw [fp_val_eq_real P.toFlexPrice _ hne, WithBot.coe_le_coe] at hp
  exact div_le_div_of_nonneg_right (add_le_add hp (ht a b.1).le) t.cast_len_pos.le

end

lemma sector_le_of_pull_contract {Z : Type} [Fintype Z]
    (N : Layout S Z) (f : Y × Z → X) (g : Y × Z → K)
    (hw : (ScoreSector.IsScore L) w) (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (he : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z))
    (hi : ∀ i, T (f i) ≠ 0 → g i ≠ 0 → u i.1 + Real.log (v (g i)) ≤ w (f i)) :
    (ScoreSector.sector P) M u U ≤ (ScoreSector.sector P) L w T :=
  ((ScoreSector.sector_le_of_contract P) M N u (D := fun i => T (f i) * g i) he).trans
    ((ScoreSector.sector_le_of_pull_mul P) hw hf hg (fun _ => rfl) (fun i h =>
      hi i (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)))

lemma sector_le_of_pull_contract' {Z : Type} [Fintype Z]
    (N : Layout S Z) (f : Y × Z → X) (g : Y × Z → K) (c : ℝ)
    (hw : (ScoreSector.IsScore L) w) (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (he : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z))
    (hi : ∀ i, T (f i) ≠ 0 → g i ≠ 0 → u i.1 + Real.log (v (g i)) ≤ w (f i) + c) :
    (ScoreSector.sector P) M u U ≤ (ScoreSector.sector P) L w T + c := by
  rw [← (ScoreSector.sector_add_const P)]
  exact (ScoreSector.sector_le_of_pull_contract P) N f g (hw.add (.const L c)) hf hg he hi

lemma sector_mono_kernel [Fintype X] {g : X × Y → K}
    (hw : (ScoreSector.IsScore L) w) (hg : (L.prod M).Pure g)
    (he : ∀ y, U y = ∑ x, T x * g (x,y))
    (hi : ∀ x y, T x ≠ 0 → g (x,y) ≠ 0 → u y + Real.log (v (g (x,y))) ≤ w x) :
    (ScoreSector.sector P) M u U ≤ (ScoreSector.sector P) L w T :=
  (ScoreSector.sector_le_of_pull_contract P) L Prod.snd (fun z => g (z.2,z.1)) hw (M.local_snd L)
    (hg.pull ((M.local_snd L).prod (M.local_fst L))) he (fun _ => hi _ _)



-- === RankCircuits/ScoreSector/Product.lean ===



open scoped Classical
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

variable {U : Y → K} {u : Y → ℝ}


namespace IsScore

lemma prod (hw : (ScoreSector.IsScore L) w) (hu : (ScoreSector.IsScore M) u) :
    (ScoreSector.IsScore (L.prod M)) (fun p => w p.1 + u p.2) :=
  (hw.pull (L.local_fst M)).add (hu.pull (L.local_snd M))

lemma pi [Fintype I] {X : I → Type} {L : ∀ i, Layout S (X i)} {w : ∀ i, X i → ℝ}
    (hw : ∀ i, (ScoreSector.IsScore (L i)) (w i)) :
    (ScoreSector.IsScore (Layout.pi L)) (fun x => ∑ i, w i (x i)) :=
  IsScore.sum (w := fun i (x : ∀ j, X j) => w i (x i)) (fun i _ => (hw i).pull (fun _ _ _ h => h i))

end IsScore


open Trial

private abbrev grid (t : Trial L) (r : Trial M) : Trial (L.prod M) where
  I := t.I × r.I
  A := (r.I → t.A) × (t.I → r.A)
  M := (Layout.pi fun _ => t.M).prod (Layout.pi fun _ => r.M)
  word x i := (t.word (x.1 i.2) i.1, r.word (x.2 i.1) i.2)
  loc _ _ _ _ h := ⟨t.loc _ _ (h.1 _), r.loc _ _ (h.2 _)⟩

variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

lemma sector_add_le {b c : EReal}
    (h : ∀ t : Trial L, t.Flat w → ∀ a, t.read T a ≠ 0 → ↑(t.payoff P w T a) + b ≤ c) :
    (ScoreSector.sector P) L w T + b ≤ c := by
  rcases eq_or_ne b ⊥ with rfl | hb
  · simp
  rcases eq_or_ne c ⊤ with rfl | hc
  · exact le_top
  simp only [← EReal.le_sub_iff_add_le (.inl hb) (.inr hc)] at *
  exact (ScoreSector.sector_le P) h

lemma add_sector_le_sector_tmul (L : Layout S X) (M : Layout S Y)
    (w : X → ℝ) (u : Y → ℝ) (T : X → K) (U : Y → K) :
    (ScoreSector.sector P) L w T + (ScoreSector.sector P) M u U ≤
      (ScoreSector.sector P) (L.prod M) (fun p => w p.1 + u p.2) (tmul T U) := by
  refine (ScoreSector.sector_add_le P) fun t ht a ha => ?_
  rw [add_comm]
  refine (ScoreSector.sector_add_le P) fun r hr b hb => ?_
  have hs (x) : (grid t r).score (fun p => w p.1 + u p.2) x =
      r.len * t.score w a + t.len * r.score u b := by
    simp only [grid, score, Finset.sum_add_distrib]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    change ∑ j, t.score w (x.1 j) + ∑ i, r.score u (x.2 i) = _
    simp_rw [ht (x.1 _) a, hr (x.2 _) b]
    simp [len, score]
  have hf : (grid t r).Flat (fun p => w p.1 + u p.2) :=
    fun _ _ => by rw [hs, hs]

  have he : (grid t r).read (tmul T U) =
      tmul (tpi fun _ : r.I => t.read T) (tpi fun _ : t.I => r.read U) := by
    funext x
    simp only [grid, Trial.read, tmul_apply, Finset.prod_mul_distrib]
    rw [Fintype.prod_prod_type_right, Fintype.prod_prod_type]
    rfl
  have hT : t.read T ≠ 0 := fun e => ha (congrFun e a)
  have hU : r.read U ≠ 0 := fun e => hb (congrFun e b)
  have hn : (grid t r).read (tmul T U) ≠ 0 := by
    rw [he]
    exact tmul_ne_zero (tpi_ne_zero (fun _ => hT)) (tpi_ne_zero (fun _ => hU))
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  refine le_trans ?_ ((ScoreSector.payoff_le_sector P) hf hx)
  unfold payoff
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, hs, he]
  have hp :
      P.real ((Layout.pi fun _ => t.M).prod (Layout.pi fun _ => r.M))
        (tmul (tpi fun _ : r.I => t.read T) (tpi fun _ : t.I => r.read U)) =
      r.len * P.real t.M (t.read T) + t.len * P.real r.M (r.read U) := by
    rw [fp_real_tmul P.toFlexPrice _ _ (tpi_ne_zero (fun _ => hT)) (tpi_ne_zero (fun _ => hU)),
      fp_real_tpi P.toFlexPrice _ (fun _ => hT), fp_real_tpi P.toFlexPrice _ (fun _ => hU)]
    simp [len]
  rw [hp]

  rw [show (grid t r).len = t.len * r.len from Fintype.card_prod _ _, Nat.cast_mul]
  apply le_of_eq
  field_simp [t.cast_len_pos.ne', r.cast_len_pos.ne']
  ring

lemma sector_tmul (hw : (ScoreSector.IsScore L) w) (hu : (ScoreSector.IsScore M) u) (T : X → K) (U : Y → K) :
    (ScoreSector.sector P) (L.prod M) (fun p => w p.1 + u p.2) (tmul T U) =
      (ScoreSector.sector P) L w T + (ScoreSector.sector P) M u U := by
  refine le_antisymm ((ScoreSector.sector_le_of_hist P) fun t ht a ha => ?_) (ScoreSector.add_sector_le_sector_tmul P L M w u T U)
  let t₁ := t.push (L.local_fst M)
  let t₂ := t.push (L.local_snd M)
  have he (b) : t.read (tmul T U) b = t₁.read T b * t₂.read U b := Finset.prod_mul_distrib
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp (he a ▸ ha)
  refine le_trans ?_ (add_le_add
    ((ScoreSector.payoff_le_sector P) ((ht.push _).flat hw) h₁)
    ((ScoreSector.payoff_le_sector P) ((ht.push _).flat hu) h₂))
  have hp := fp_val_le_of_pull P.toFlexPrice (M := t.M) (L := t₁.M.prod t₂.M)
    (T := tmul (t₁.read T) (t₂.read U)) (f := fun x => (x,x)) (fun _ _ _ h => ⟨h,h⟩) he
  rw [P.val_tmul, fp_val_eq_real P.toFlexPrice _ (fun e => ha (congrFun e a)),
    fp_val_eq_real P.toFlexPrice t₁.M (fun e => h₁ (congrFun e a)),
    fp_val_eq_real P.toFlexPrice t₂.M (fun e => h₂ (congrFun e a)),
    ← WithBot.coe_add, WithBot.coe_le_coe] at hp

  unfold payoff
  rw [← EReal.coe_add, EReal.coe_le_coe_iff,
    show t₁.len = t.len from rfl, show t₂.len = t.len from rfl,
    ← add_div, add_add_add_comm _ (t₁.score w a), score_add]
  exact div_le_div_of_nonneg_right (add_le_add hp le_rfl) t.cast_len_pos.le

-- Proof adapted from `val_tpi` (OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic), here for scored prices.
lemma sector_tpi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout S (X i)} {w : ∀ i, X i → ℝ}
    (hw : ∀ i, (ScoreSector.IsScore (L i)) (w i)) (T : ∀ i, X i → K) :
    (ScoreSector.sector P) (Layout.pi L) (fun x => ∑ i, w i (x i)) (tpi T) =
      ∑ i, (ScoreSector.sector P) (L i) (w i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [show tpi T = fun _ => 1 from funext fun _ => Fintype.prod_empty _]
    simp only [Fintype.sum_empty]
    have hne : (fun _ : (∀ i, X i) => (1:K)) ≠ 0 := fun e =>
      one_ne_zero (congrFun e (fun i => isEmptyElim i))
    have hp := fp_val_one P.toFlexPrice (Layout.pi L)
    rw [fp_val_eq_real P.toFlexPrice _ hne, ← WithBot.coe_zero, WithBot.coe_eq_coe] at hp
    rw [(ScoreSector.sector_zero_score P) _ hne, hp, EReal.coe_zero]

  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => (ScoreSector.sector P) (L i) (w i) (T i)) i,
    ← sector_tpi (fun j : {j // j ≠ i} => hw j) (fun j => T j),
    ← (ScoreSector.sector_tmul P) (hw i) (.pi fun j : {j // j ≠ i} => hw j)]
  exact (ScoreSector.sector_equiv P) (Equiv.piSplitAt i X)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ _)
    (fun _ => Fintype.sum_eq_add_sum_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma sector_tpow (hw : (ScoreSector.IsScore L) w) (T : X → K) (n : ℕ) :
    (ScoreSector.sector P) (L.pow n) (fun x => ∑ i, w (x i)) (tpow T n) = n • (ScoreSector.sector P) L w T := by
  simpa using (ScoreSector.sector_tpi P) (fun _ : Fin n => hw) (fun _ => T)



-- === RankCircuits/ScoreSector/Finite.lean ===



open scoped Classical
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}


lemma Local.exists_inner_inverse {f : Y → X} (hf : M.Local L f) [Nonempty Y] :
    ∃ g, L.Local M g ∧ ∀ y, f (g (f y)) = f y := by
  let inv (s : S) := Function.invFun (fun y => L.coord s (f y))
  choose g hg using fun x : X => M.glue (Classical.arbitrary Y) (fun s => inv s (L.coord s x))
  refine ⟨g, fun s x y h => M.trans (hg x s) ?_, fun y => L.separate (fun s => ?_)⟩
  · rw [L.at_coord s _ _ h]
    exact M.symm (hg y s)
  · refine L.trans (hf _ (hg _ s)) ((L.coord_eq_iff ..).mp ?_)
    exact Function.invFun_eq (f := fun y => L.coord s (f y)) ⟨y,rfl⟩

lemma finite_of_local_cover (hL : L.supp.Finite) {t : Set X}
    [Finite Y] (f : Y → X) (h : ∀ x ∈ t, ∀ s, ∃ y, L.rel s x (f y)) :
    t.Finite := by
  have : Finite ↥L.supp := hL
  choose g hg using fun x : t => fun s : L.supp => h x x.property s
  change Finite ↥t
  refine Finite.of_injective g fun x y e => Subtype.ext (L.separate fun s => ?_)
  by_cases hs : s ∈ L.supp
  · refine L.trans (hg x ⟨s,hs⟩) ?_
    rw [e]
    exact L.symm (hg y ⟨s,hs⟩)
  · exact L.rel_of_notMem hs _ _

lemma exists_rectangle (hL : L.supp.Finite) {u : Set X} (hu : u.Finite) :
    ∃ t : Set X, u ⊆ t ∧ (ScoreSector.Rectangle L) t ∧ t.Finite := by
  have : Finite ↥u := hu
  refine ⟨{x | ∀ s, ∃ y : u, L.rel s x y}, fun x hx s => ⟨⟨x,hx⟩, L.refl _ _⟩,
    fun _ x h s => ?_, finite_of_local_cover hL (Y := u) Subtype.val (fun _ h => h)⟩
  obtain ⟨z, hz, hxz⟩ := h s
  obtain ⟨y, hy⟩ := hz s
  exact ⟨y, L.trans hxz hy⟩


open Trial
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v) {U : Y → K} {u : Y → ℝ}
  {z : EReal}

lemma sector_le_of_finite_match
    (h : ∀ s : Set X, s.Finite → s.Nonempty →
      ∃ (w' : X → ℝ) (T' : X → K),
        s.EqOn w w' ∧ s.EqOn T T' ∧ (ScoreSector.sector P) L w' T' ≤ z) :
    (ScoreSector.sector P) L w T ≤ z := by
  refine (ScoreSector.sector_le P) fun t ht a ha => ?_
  let f (p : t.A × t.I) := t.word p.1 p.2
  have : Nonempty t.A := ⟨a⟩
  obtain ⟨w', T', hw, hT, hp⟩ := h _ (Set.finite_range f) (Set.range_nonempty f)
  have hs (b) : t.score w b = t.score w' b :=
    Finset.sum_congr rfl fun i _ => hw ⟨(b,i),rfl⟩
  have hr : t.read T = t.read T' :=
    funext fun b => Finset.prod_congr rfl fun i _ => hT ⟨(b,i),rfl⟩
  have ht' : t.Flat w' := fun _ _ => by rw [← hs, ← hs, ht]
  rw [payoff, hs, hr]
  exact ((ScoreSector.payoff_le_sector P) ht' (hr ▸ ha)).trans hp

lemma sector_le_of_cofinal
    (h : ∀ s : Set X, s.Finite → s.Nonempty →
      ∃ (Y : Type) (M : Layout S Y) (f : Y → X),
        M.Local L f ∧ s ⊆ Set.range f ∧ (ScoreSector.sector P) M (fun y => w (f y)) (fun y => T (f y)) ≤ z) :
    (ScoreSector.sector P) L w T ≤ z := by
  refine (ScoreSector.sector_le_of_finite_match P) fun s hs hne => ?_
  obtain ⟨Y, M, f, hf, hsf, hp⟩ := h s hs hne
  obtain ⟨_,y,_⟩ := hne.mono hsf
  have : Nonempty Y := ⟨y⟩
  obtain ⟨g,hg,he⟩ := Local.exists_inner_inverse hf
  have hx {x} (h : x ∈ s) : x = f (g x) := by obtain ⟨a,rfl⟩ := hsf h; exact (he a).symm
  exact ⟨_, _, fun _ h => congrArg w (hx h), fun _ h => congrArg T (hx h),
    ((ScoreSector.sector_pull_le P) (fun y => w (f y)) (fun y => T (f y)) hg).trans hp⟩

lemma sector_le_of_rectangle (hL : L.supp.Finite)
    (h : ∀ (s : Set X) (hs : (ScoreSector.Rectangle L) s), s.Finite →
      (ScoreSector.sector P) hs.layout (fun x => w x) (fun x => T x) ≤ z) :
    (ScoreSector.sector P) L w T ≤ z := by
  refine (ScoreSector.sector_le_of_cofinal P) fun u hu _ => ?_
  obtain ⟨s, hus, hs, hfin⟩ := ScoreSector.exists_rectangle hL hu
  exact ⟨_, _, _, hs.local_val, fun x hx => ⟨⟨x,hus hx⟩,rfl⟩, h s hs hfin⟩

lemma sector_le_of_contract_finsum (L : Layout S X) (hM : M.supp.Finite) (w : X → ℝ)
    {D : X × Y → K}
    (hfin : ∀ x, (Function.support fun y => D (x,y)).Finite)
    (he : ∀ x, T x = ∑ᶠ y, D (x,y)) :
    (ScoreSector.sector P) L w T ≤ (ScoreSector.sector P) (L.prod M) (fun z => w z.1) D := by
  refine (ScoreSector.sector_le_of_finite_match P) fun s hs _ => ?_
  obtain ⟨t, hst, ht, htfin⟩ := ScoreSector.exists_rectangle hM (hs.biUnion fun x _ => hfin x)
  let := htfin.fintype
  refine ⟨w, fun x => ∑ y : t, D (x,y), fun _ _ => rfl, fun x hx => ?_, ?_⟩
  · rw [he, finsum_eq_sum_of_support_subset_of_finite _ _ htfin]
    · exact Finset.sum_subtype _ (fun _ => htfin.mem_toFinset) _
    · exact fun _ hy => hst (Set.mem_biUnion hx hy)
  · refine ((ScoreSector.sector_le_of_contract P) L ht.layout w (D := fun p => D (p.1,p.2)) (fun _ => rfl)).trans ?_
    have hh := (ScoreSector.sector_pull_le P) (fun p : X × Y => w p.1) D ((L.local_fst _).prod (ht.local_val.comp (L.local_snd _)))
    exact hh

lemma sector_le_of_pull_contract_finsum {Z : Type}
    {N : Layout S Z} (hN : N.supp.Finite) (f : Y × Z → X) (g : Y × Z → K)
    (hw : (ScoreSector.IsScore L) w) (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (hfin : ∀ y, (Function.support fun z => T (f (y,z)) * g (y,z)).Finite)
    (he : ∀ y, U y = ∑ᶠ z, T (f (y,z)) * g (y,z))
    (hi : ∀ i, T (f i) ≠ 0 → g i ≠ 0 → u i.1 + Real.log (v (g i)) ≤ w (f i)) :
    (ScoreSector.sector P) M u U ≤ (ScoreSector.sector P) L w T :=
  ((ScoreSector.sector_le_of_contract_finsum P) M hN u (D := fun i => T (f i) * g i) hfin he).trans
    ((ScoreSector.sector_le_of_pull_mul P) hw hf hg (fun _ => rfl) (fun i h =>
      hi i (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)))



-- === RankCircuits/ScoreSector/Refine.lean ===



open scoped Classical
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}


def histFiber (L : Layout S X) (x : I → X) : Set (I → X) :=
  {y | (ScoreSector.SameHist L) y x}

lemma rectangle_histFiber (L : Layout S X) (x : I → X) :
    (ScoreSector.Rectangle (Layout.pi fun _ => L)) ((ScoreSector.histFiber L) x) :=
  fun _ y h s => by
    obtain ⟨z,hz,hyz⟩ := h s
    obtain ⟨σ,hσ⟩ := hz s
    exact ⟨σ, fun i => L.trans (hyz i) (hσ i)⟩

lemma finite_histFiber (hL : L.supp.Finite) [Finite I] (x : I → X) :
    ((ScoreSector.histFiber L) x).Finite := by
  have h : (Layout.pi fun _ : I => L).supp.Finite := hL.subset <|
    (Layout.supp_pi _).trans (Set.iUnion_subset fun _ => subset_rfl)
  exact finite_of_local_cover h (fun σ : Equiv.Perm I => fun i => x (σ i))
    (fun _ hy s => hy s)



section
variable [Fintype I] [Nonempty I] (hL : L.supp.Finite) (x : I → X)

namespace Trial

def fiber : Trial L where
  I := I
  A := (ScoreSector.histFiber L) x
  finiteA := ScoreSector.finite_histFiber hL x
  M := (ScoreSector.rectangle_histFiber L x).layout
  word := Subtype.val
  loc i _ _ _ h := h i

def fiberCenter : (fiber hL x).A := ⟨x, ScoreSector.SameHist.refl L x⟩

lemma hist_fiber : (fiber hL x).Hist :=
  fun y z => ScoreSector.SameHist.trans y.property (ScoreSector.SameHist.symm z.property)

end Trial

end

lemma supp_subset {t : Trial L} (ht : Function.Injective t.word) : t.M.supp ⊆ L.supp := by
  rintro s ⟨x,y,h⟩
  by_contra hs
  exact h ((t.local_word.rel_iff ht ..).mp fun _ => L.rel_of_notMem hs _ _)

lemma castLeg_bound {t : Trial L} (ht : Function.Injective t.word) (s : S)
    [Finite (L.Leg s)] :
    Nat.card (t.M.Leg s) ≤ Nat.card (L.Leg s) ^ t.len := by
  let f (a : t.M.Leg s) : t.I → L.Leg s := fun i => L.coord s (t.word a.out i)
  have hf : Function.Injective f := by
    intro a b h
    rw [← t.M.coord_out s a, ← t.M.coord_out s b, t.M.coord_eq_iff]
    exact (t.local_word.rel_iff ht ..).mp fun i => (L.coord_eq_iff ..).mp (congrFun h i)
  simpa [Nat.card_fun, len] using Nat.card_le_card_of_injective f hf


variable [Field K] {v : AbsoluteValue K ℝ} {N : Layout S' X} {z : EReal}


namespace Trial

def mPay (t : Trial N) (P : Price W v) (f : S' → S) (w : X → ℝ) (T : X → K)
    (a : t.A) : ℝ :=
  (P.real (t.M.map f) (t.read T) + t.score w a) / t.len

lemma mPay_id (t : Trial L) (P : Price W v) (w : X → ℝ) (T : X → K) (a : t.A) :
    t.mPay P id w T a = t.payoff P w T a := by rw [mPay, Layout.map_id]; rfl


end Trial

open Trial
variable (P : Price W v)

lemma mPay_le_sector {t : Trial N} {a : t.A} (f : S' → S) (ht : t.Flat w)
    (ha : t.read T a ≠ 0) :
    ↑(t.mPay P f w T a) ≤ (ScoreSector.sector P) (N.map f) w T :=
  le_iSup₂_of_le (t.map f) ht (le_iSup₂_of_le a ha le_rfl)

lemma sector_map_le_of_fiber (hN : N.supp.Finite) (f : S' → S)
    (h : ∀ (I : Type) [Fintype I] [Nonempty I] (x : I → X), (∀ i, T (x i) ≠ 0) →
      ↑((fiber hN x).mPay P f w T (fiberCenter hN x)) ≤ z) :
    (ScoreSector.sector P) (N.map f) w T ≤ z := by
  refine (ScoreSector.sector_le_of_hist P) fun t ht a ha => ?_
  let x := t.word a
  let r := fiber hN x
  have : Finite r.A := r.finiteA
  have : Finite t.A := t.finiteA
  let g (b : t.A) : r.A := ⟨t.word b, (ht b a).of_map⟩
  have hg : t.M.Local (r.M.map f) g := fun s _ _ h s' e i => t.loc i s h s' e
  have hp : P.toFlexPrice.val t.M (t.read T) ≤ P.toFlexPrice.val (r.M.map f) (r.read T) :=
    fp_val_le_of_pull P.toFlexPrice hg (fun _ => rfl)
  have hp' := hp.trans (fp_val_le_real P.toFlexPrice _ _)
  rw [fp_val_eq_real P.toFlexPrice _ (fun e => ha (congrFun e a)), WithBot.coe_le_coe] at hp'
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (h _ x (read_ne_zero_iff.mp ha))
  exact div_le_div_of_nonneg_right (add_le_add hp' le_rfl) t.cast_len_pos.le

lemma sector_le_of_fiber (hL : L.supp.Finite)
    (h : ∀ (I : Type) [Fintype I] [Nonempty I] (x : I → X), (∀ i, T (x i) ≠ 0) →
      ↑((fiber hL x).payoff P w T (fiberCenter hL x)) ≤ z) :
    (ScoreSector.sector P) L w T ≤ z := by
  rw [← L.map_id]
  exact (ScoreSector.sector_map_le_of_fiber P) hL id fun I _ _ x hx => by rw [mPay_id]; exact h I x hx

lemma sector_map_le_of_hist (hN : N.supp.Finite) (f : S' → S)
    (h : ∀ t : Trial N, t.Hist → Function.Injective t.word → ∀ a, t.read T a ≠ 0 →
      ↑(t.mPay P f w T a) ≤ z) :
    (ScoreSector.sector P) (N.map f) w T ≤ z :=
  (ScoreSector.sector_map_le_of_fiber P) hN f fun _ _ _ x hx =>
    h (fiber hN x) (hist_fiber hN x) Subtype.val_injective (fiberCenter hN x) (read_ne_zero_iff.mpr hx)

lemma sector_le_of_hist_inj (hL : L.supp.Finite)
    (h : ∀ t : Trial L, t.Hist → Function.Injective t.word → ∀ a, t.read T a ≠ 0 →
      ↑(t.payoff P w T a) ≤ z) :
    (ScoreSector.sector P) L w T ≤ z := by
  rw [← L.map_id]
  exact (ScoreSector.sector_map_le_of_hist P) hL id fun t ht hi a ha => by
    rw [mPay_id]; exact h t ht hi a ha



end Conjectures.Bsd.SgCapacityScreenV1.ScoreSector
