import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ScS01bScoreSector

noncomputable section

namespace Conjectures.Bsd.SgCapacityScreenV1.ScoreSector

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.SgCapacityScreenV1
open Conjectures.Bsd.SgCapacityScreenV1.P
open Filter Topology
open scoped Classical

-- === RankCircuits/ScoreSector/Move.lean ===



open scoped Classical
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

open Trial
variable [Field K] {v : AbsoluteValue K ℝ} {N : Layout S' X} (P : Price W v)

lemma sector_move_on [DecidableEq S] (hN : N.supp.Finite) (hw : (ScoreSector.IsScore N) w)
    (T : X → K) (f g : S' → S) (s : Finset S')
    (hs : ∀ i ∈ s, Finite (N.Leg i)) (h : ∀ i ∈ N.supp, i ∉ s → f i = g i) :
    (ScoreSector.sector P) (N.map f) w T ≤ (ScoreSector.sector P) (N.map g) w T +
      ↑(∑ i ∈ s, W {f i,g i} * Real.log (Nat.card (N.Leg i))) := by
  refine (ScoreSector.sector_map_le_of_hist P) hN f fun t ht hi a ha => ?_
  refine le_trans ?_ (add_le_add ((ScoreSector.mPay_le_sector P) g (ht.flat hw) ha) le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← sub_le_iff_le_add', mPay, mPay, ← sub_div, add_sub_add_right_eq_sub, div_le_iff₀ t.cast_len_pos, Finset.sum_mul]
  have : Nonempty t.A := ⟨a⟩
  refine le_trans (le_trans (le_abs_self _)
    (pr_move_on P _ _ _ _ s (fun i h' => h i (supp_subset hi h')))) (Finset.sum_le_sum ?_)
  intro i his
  have := hs i his

  rw [mul_assoc, mul_comm (Real.log _ : ℝ) t.len, ← Real.log_pow]
  refine mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast Nat.card_pos) ?_) (P.width_nonneg _ (by simp))
  exact_mod_cast castLeg_bound hi i

section

variable {S₁ S₂ : Type} {W₁ : Finset S₁ → ℝ} {W₂ : Finset S₂ → ℝ}
  {v₁ v₂ : AbsoluteValue K ℝ} {w₁ w₂ : X → ℝ} {a b : ℝ}

lemma sector_interp (P₁ : Price W₁ v₁) (P₂ : Price W₂ v₂)
    (hN : N.supp.Finite) (f : S' → S) (f₁ : S' → S₁) (f₂ : S' → S₂)
    (hw₁ : (ScoreSector.IsScore N) w₁) (hw₂ : (ScoreSector.IsScore N) w₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∀ {Y : Type} [Finite Y] (M : Layout S' Y), M.supp ⊆ N.supp → ∀ D,
      P.real (M.map f) D ≤ a * P₁.real (M.map f₁) D + b * P₂.real (M.map f₂) D)
    (hw : ∀ x, T x ≠ 0 → w x ≤ a * w₁ x + b * w₂ x) :
    (ScoreSector.sector P) (N.map f) w T ≤
      a * ScoreSector.sector P₁ (N.map f₁) w₁ T + b * ScoreSector.sector P₂ (N.map f₂) w₂ T := by
  refine (ScoreSector.sector_map_le_of_hist P) hN f fun t ht hi x hx => ?_

  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (ScoreSector.mPay_le_sector P₁ f₁ (ht.flat hw₁) hx) (by exact_mod_cast ha))
    (mul_le_mul_of_nonneg_left (ScoreSector.mPay_le_sector P₂ f₂ (ht.flat hw₂) hx) (by exact_mod_cast hb)))
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff,
    mPay, mPay, mPay, ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_add, mul_add b, add_add_add_comm _ (a * _)]
  refine div_le_div_of_nonneg_right (add_le_add (hp _ (supp_subset hi) _) ?_) t.cast_len_pos.le
  rw [score, score, score, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => hw _ (read_ne_zero_iff.mp hx _)

lemma sector_scale (P₁ : Price W₁ v₁) (hN : N.supp.Finite)
    (f : S' → S) (f₁ : S' → S₁) (hw₁ : (ScoreSector.IsScore N) w₁) (T : X → K) (ha : 0 < a)
    (hp : ∀ {Y : Type} [Finite Y] (M : Layout S' Y), M.supp ⊆ N.supp → ∀ D,
      P.real (M.map f) D = a * P₁.real (M.map f₁) D) :
    (ScoreSector.sector P) (N.map f) (fun x => a * w₁ x) T = a * ScoreSector.sector P₁ (N.map f₁) w₁ T := by
  apply le_antisymm

  · simpa using (ScoreSector.sector_interp P)
      P₁ P₁ hN f f₁ f₁ hw₁ hw₁ ha.le (le_refl 0)
      (fun M h D => by rw [hp M h D, zero_mul, add_zero]) (fun _ _ => by simp)
  · have h := (ScoreSector.sector_interp (T := T) P₁)
      P P hN f₁ f f (hw₁.const_mul a) (hw₁.const_mul a) (inv_pos.mpr ha).le (le_refl 0)
      (fun M h D => by rw [zero_mul, add_zero, hp M h D, inv_mul_cancel_left₀ ha.ne'])
      (fun _ _ => by rw [zero_mul, add_zero, inv_mul_cancel_left₀ ha.ne'])
    rw [EReal.coe_zero, zero_mul, add_zero] at h
    have h' := mul_le_mul_of_nonneg_left h (show (0:EReal) ≤ a by exact_mod_cast ha.le)
    rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ha.ne', EReal.coe_one, one_mul] at h'

end



-- === RankCircuits/ScoreSector/Sum.lean ===



open scoped Classical
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}


def embedBot : WithBot ℝ →+ EReal where
  toFun := WithBot.recBotCoe ⊥ Real.toEReal
  map_zero' := rfl
  map_add' := by
    intro x y
    cases x <;> cases y <;> rfl

@[simp] lemma embedBot_bot : embedBot ⊥ = ⊥ := rfl
@[simp] lemma embedBot_coe (x : ℝ) : embedBot x = x := rfl
@[simp] lemma embedBot_le {x y : WithBot ℝ} : embedBot x ≤ embedBot y ↔ x ≤ y := by
  cases x <;> cases y <;> simp

lemma embedBot_ne_top (x : WithBot ℝ) : embedBot x ≠ ⊤ := by cases x <;> simp


open Trial
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

lemma sector_const_eq [Finite X] (L : Layout S X) (c : ℝ) (T : X → K) :
    (ScoreSector.sector P) L (fun _ => c) T = embedBot (P.val L T + ↑c) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp [sector_zero_tensor]
  · rw [fp_val_eq_real P.toFlexPrice _ h, ← WithBot.coe_add, (ScoreSector.sector_const_score P) L _ h, embedBot_coe]

private lemma val_word_le {t : Trial L} (ht : t.Flat w) (hw : (ScoreSector.IsScore L) w)
    (D : t.I → X → K) (a : t.A) :
    embedBot (P.val t.M (tpi D ∘ t.word) + ↑(t.score w a)) ≤ ∑ i, (ScoreSector.sector P) L w (D i) := by
  rw [← (ScoreSector.sector_tpi P) (fun _ : t.I => hw) D, ← (ScoreSector.sector_const_eq P)]
  exact (ScoreSector.sector_le_of_pull P) t.local_word (fun _ => rfl) (fun b => ht a b)

private lemma div_le_of_mul {x : ℝ} {n : ℕ} (hn : 0 < n) {y : WithBot ℝ}
    (h : (x : WithBot ℝ) ≤ n • y) : ↑(x / n) ≤ embedBot y := by
  cases y with
  | bot =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [succ_nsmul] at h
  | coe y =>
    rw [← WithBot.coe_nsmul, WithBot.coe_le_coe, nsmul_eq_mul, mul_comm] at h
    rwa [embedBot_coe, EReal.coe_le_coe_iff, div_le_iff₀ (by positivity : 0 < (n : ℝ))]

variable {s : Finset S}

private lemma soft_add_const {α : Type} [Fintype α] (w : ℝ) (c : α → WithBot ℝ) (d : ℝ) :
    soft w (fun i => c i + (d : WithBot ℝ)) = soft w c + (d : WithBot ℝ) := by
  by_cases h : w = 0
  · simp only [h, soft_zero]
    rcases Finset.univ.eq_empty_or_nonempty (α := α) with he | hn
    · simp [he]
    · apply le_antisymm
      · refine Finset.sup_le fun i _ => add_le_add_left (Finset.le_sup (Finset.mem_univ i)) _
      · obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_sup hn c
        rw [hi]; exact Finset.le_sup (f := fun i => c i + (d : WithBot ℝ)) (Finset.mem_univ i)
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h, scaleBot_add, expBot_add, expBot_soft h, Finset.sum_mul]

lemma sector_sum_le_soft [Fintype I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : (ScoreSector.IsScore L) w) {D : I → X → K} {c : I → WithBot ℝ}
    (h : ∀ i, (ScoreSector.sector P) L w (D i) ≤ embedBot (c i)) :
    (ScoreSector.sector P) L w (∑ i, D i) ≤ embedBot (soft (W s) c) := by
  refine (ScoreSector.sector_le_of_hist_inj P) (s.finite_toSet.subset hL) fun t ht hi a ha => ?_

  let U (f : t.I → I) := tpi (fun j => D (f j)) ∘ t.word
  have he : t.read (∑ i, D i) = ∑ f, U f := by
    funext x
    simp [Trial.read, U, Fintype.prod_sum]
  have he' :
      t.len • soft (W s) c = soft (W s) (fun f : t.I → I => ∑ j, c (f j)) := by
    simpa [len] using sum_soft (W s) (fun _ : t.I => c)
  rw [payoff]
  apply div_le_of_mul t.len_pos
  rw [WithBot.coe_add, ← fp_val_eq_real P.toFlexPrice _ (fun e => ha (congrFun e a)), he, he']
  refine le_trans (add_le_add (pr_val_sum_le_soft P hs ((supp_subset hi).trans hL) U) le_rfl) ?_
  rw [← soft_add_const]
  refine soft_mono (P.width_nonneg _ hs) fun f => ?_
  rw [← embedBot_le, map_sum]
  exact (ScoreSector.val_word_le P (ht.flat hw) hw _ _).trans (Finset.sum_le_sum fun _ _ => h _)

lemma sector_sum_le [Fintype I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : (ScoreSector.IsScore L) w) {D : I → X → K} {c : ℝ}
    (h : ∀ i, (ScoreSector.sector P) L w (D i) ≤ c) :
    (ScoreSector.sector P) L w (∑ i, D i) ≤ ↑(c + W s * Real.log (Fintype.card I)) := by
  refine ((ScoreSector.sector_sum_le_soft P) hs hL hw (c := fun _ => ↑c) h).trans ?_
  rw [← embedBot_coe, embedBot_le, WithBot.coe_add]
  exact soft_le_add_log_card (P.width_nonneg _ hs) (fun _ => le_rfl)

lemma sector_delta [Finite X] [DecidableEq X] (hw : (ScoreSector.IsScore L) w) (x : X) :
    (ScoreSector.sector P) L w (fun y => if y = x then 1 else 0) = w x := by
  rw [(ScoreSector.sector_score_congr P) hw (.const L (w x)), (ScoreSector.sector_const_eq P), fp_val_delta P.toFlexPrice,
    zero_add, embedBot_coe]
  intro y hy
  simp at hy
  rw [hy]

lemma sector_single [Finite X] [DecidableEq X] (hw : (ScoreSector.IsScore L) w) (x : X) (c : K) :
    (ScoreSector.sector P) L w (fun y => if y = x then c else 0) = embedBot (logBot (v c) + ↑(w x)) := by
  rw [(ScoreSector.sector_score_congr P) hw (.const L (w x)), (ScoreSector.sector_const_eq P)]
  · rw [show (fun y => if y = x then c else 0) =
      c • (fun y => if y = x then (1 : K) else 0) by ext; simp,
      P.val_smul, fp_val_delta P.toFlexPrice, add_zero]
  · intro y hy
    simp at hy
    rw [hy.1]

lemma sector_le_soft_entry [Fintype X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : (ScoreSector.IsScore L) w) (T : X → K) :
    (ScoreSector.sector P) L w T ≤ embedBot (soft (W s) (fun x => logBot (v (T x)) + ↑(w x))) := by
  have he : T = ∑ x, fun y => if y = x then T x else 0 := funext fun y => by simp
  conv_lhs => rw [he]
  exact (ScoreSector.sector_sum_le_soft P) hs hL hw fun x => ((ScoreSector.sector_single P) hw x _).le



-- === RankCircuits/ScoreSector/Wire.lean ===



open scoped Classical
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

open Filter


lemma soft_le_of_types [Fintype X] {d : ℝ} (hd : 0 ≤ d) (w : X → ℝ) {z : EReal}
    (h : ∀ (n : ℕ), 0 < n → ∀ (c : X → Fin (n+1)) (x : Fin n → X), wordType x = c →
      ↑(((∑ i, w (x i)) + d * Real.log (Nat.card {y : Fin n → X // wordType y = c})) / n) ≤ z) :
    embedBot (soft d (fun x => ↑(w x))) ≤ z := by
  cases he : soft d (fun x => ↑(w x)) with
  | bot => exact bot_le
  | coe r =>
    rw [embedBot_coe]
    by_contra! hn
    obtain ⟨p, hp, hpr⟩ := EReal.exists_between_coe_real hn
    obtain ⟨q, hq, hqp⟩ := EReal.exists_between_coe_real hp
    obtain ⟨n, hn, hcost⟩ := ((eventually_gt_atTop 0).and
      (eventually_log_types X hd (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hqp)))).exists
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hi : (n:ℝ) * r ≤ (n:ℝ)*q + d * Real.log (Nat.card (X → Fin (n+1))) := by
      rw [← WithBot.coe_le_coe, ← nsmul_eq_mul, WithBot.coe_nsmul, ← he,
        nsmul_soft, soft_fiberwise _ wordType, WithBot.coe_add,
        Nat.card_eq_fintype_card]

      refine soft_le_add_log_card hd fun c => ?_
      let m := Fintype.card {y : Fin n → X // wordType y = c}
      rw [← sub_add_cancel ((n:ℝ)*q) (d * Real.log m), WithBot.coe_add]
      refine soft_le_add_log_card hd fun x => ?_
      have hx := EReal.coe_le_coe_iff.mp ((h n hn c x x.property).trans hq.le)
      rw [div_le_iff₀ hn', mul_comm q, Nat.card_eq_fintype_card] at hx
      rw [← WithBot.coe_sum, WithBot.coe_le_coe, le_sub_iff_add_le]
      exact hx
    have hc := mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hpr) hn'
    linarith


variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)
  [DecidableEq S] (a b : S)

open Trial

private abbrev wireTrial (a b : S) [Finite X] {n : ℕ} [NeZero n] (c : X → Fin (n+1)) :
    Trial (Layout.wire a b X) where
  I := Fin n
  A := {x // wordType x = c} × {x // wordType x = c}
  M := Layout.wire a b _
  word p i := (p.1.val i, p.2.val i)
  loc i _ _ _ h :=
    ⟨fun e => congrArg (fun x => x.val i) (h.1 e), fun e => congrArg (fun x => x.val i) (h.2 e)⟩

lemma sector_wire [Fintype X] (w : X → ℝ) :
    (ScoreSector.sector P) (Layout.wire a b X) (fun p => w p.1) (wire X K) =
      embedBot (soft (W {a,b}) (fun x => ↑(w x))) := by
  have hs : ({a,b} : Finset S).Nonempty := by simp
  apply le_antisymm
  · have hw : (ScoreSector.IsScore (Layout.wire a b X)) (fun p => w p.1) :=
      (ScoreSector.isScore_atom a w).pull (Layout.local_fst _ _)
    rw [show wire X K = ∑ x, fun p => if p = (x,x) then 1 else 0 by
      funext ⟨x,y⟩; simp [wire, ite_and, eq_comm]]
    refine (ScoreSector.sector_sum_le_soft P) hs ?_ hw (fun x => ?_)
    · exact (Layout.supp_prod _ _).trans (Set.union_subset
        ((Layout.supp_atom _ _).trans (by simp))
        ((Layout.supp_atom _ _).trans (by simp)))
    · rw [(ScoreSector.sector_delta P) hw, embedBot_coe]
  · refine soft_le_of_types (P.width_nonneg _ hs) _ fun n hn c x hx => ?_
    have : NeZero n := ⟨hn.ne'⟩
    let A := {y : Fin n → X // wordType y = c}
    let z : A := ⟨x,hx⟩
    have : Nonempty A := ⟨z⟩
    let t := wireTrial a b c
    have ht : t.Flat (fun p => w p.1) := fun u v => by
      obtain ⟨σ,hσ⟩ := perm_of_wordType_eq (u.1.property.trans v.1.property.symm)
      exact Fintype.sum_equiv σ _ _ fun i => congrArg w (hσ i).symm

    have he : t.read (wire X K) = wire A K := by
      funext ⟨u,v⟩
      change (∏ i, wire X K (u.val i,v.val i)) = _
      by_cases e : u = v
      · subst v
        simp [wire]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (fun h => e (Subtype.ext h))
      simp only [wire, ite_eq_right e]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    have hz : t.read (wire X K) (z,z) ≠ 0 := by rw [he]; simp [wire]
    have hp : P.real t.M (t.read (wire X K)) = W {a,b} * Real.log (Nat.card A) := by
      rw [← WithBot.coe_eq_coe, ← fp_val_eq_real P.toFlexPrice _ (fun e => hz (congrFun e _)), he]
      exact pr_val_wire P a b A
    have hl := (ScoreSector.payoff_le_sector P) ht hz
    rw [payoff, hp, add_comm, show t.len = n from Fintype.card_fin n] at hl
    exact hl

lemma sector_wire_iSup (w : X → ℝ) :
    (ScoreSector.sector P) (Layout.wire a b X) (fun p => w p.1) (wire X K) =
      ⨆ s : Finset X, embedBot (soft (W {a,b}) (fun x : s => ↑(w x))) := by
  let f (s : Finset X) (p : ↥s × ↥s) : X × X := (p.1, p.2)
  have hf (s : Finset X) : (Layout.wire a b s).Local (Layout.wire a b X) (f s) :=
    fun _ _ _ h => ⟨fun e => congrArg Subtype.val (h.1 e), fun e => congrArg Subtype.val (h.2 e)⟩
  have he (s : Finset X) : (fun p => wire X K (f s p)) = wire s K := by
    funext p; simp [wire, f]
  apply le_antisymm
  · refine (ScoreSector.sector_le_of_cofinal P) fun t ht _ => ?_
    let s := ((ht.image Prod.fst).union (ht.image Prod.snd)).toFinset
    refine ⟨_, _, _, hf s, ?_, le_iSup_of_le s ?_⟩
    · intro p hp
      exact ⟨(⟨p.1, Set.Finite.mem_toFinset _ |>.mpr (.inl ⟨p,hp,rfl⟩)⟩,
        ⟨p.2, Set.Finite.mem_toFinset _ |>.mpr (.inr ⟨p,hp,rfl⟩)⟩), rfl⟩
    · rw [he]
      exact ((ScoreSector.sector_wire P) a b (fun x : s => w x)).le

  · refine iSup_le fun s => ?_
    have hpull := ScoreSector.sector_pull_le P (fun p => w p.1) (wire X K) (hf s)
    rw [he] at hpull
    refine le_trans ?_ hpull
    have hsw := (ScoreSector.sector_wire (K := K) P a b (fun x : s => w x)).symm
    exact le_of_eq (by convert hsw using 2)

lemma sector_wire_zero (w : X → ℝ) (hd : W {a,b} = 0) :
    (ScoreSector.sector P) (Layout.wire a b X) (fun p => w p.1) (wire X K) = ⨆ x, (w x : EReal) := by
  apply le_antisymm
  · rw [sector_wire_iSup, hd]
    refine iSup_le fun s => ?_
    by_contra! h
    obtain ⟨y, hy, hy'⟩ := EReal.exists_between_coe_real h
    apply hy'.not_ge
    rw [← embedBot_coe, embedBot_le, soft_zero]
    exact Finset.sup_le fun x _ =>
      WithBot.coe_le_coe.mpr (EReal.coe_le_coe_iff.mp ((le_iSup (fun x => (w x : EReal)) x).trans hy.le))
  · refine iSup_le fun x => ?_
    simpa [wire] using ScoreSector.entry_le_sector P (Layout.wire a b X) (fun p => w p.1) (x := (x,x)) (show wire X K (x, x) ≠ 0 by simp [wire])

lemma sector_wire_le_iff (w : X → ℝ) (hd : 0 < W {a,b}) (y : ℝ) :
    (ScoreSector.sector P) (Layout.wire a b X) (fun p => w p.1) (wire X K) ≤ y ↔
      ∀ s : Finset X, ∑ x ∈ s, Real.exp (w x / W {a,b}) ≤ Real.exp (y / W {a,b}) := by
  rw [sector_wire_iSup, iSup_le_iff]
  refine forall_congr' fun s => ?_
  rw [← embedBot_coe, embedBot_le, ← scaleBot_le_scaleBot (inv_pos.mpr hd),
    ← expBot_le_expBot, expBot_soft hd.ne']
  simp only [scaleBot_coe, expBot_coe, div_eq_inv_mul]
  rw [Finset.sum_coe_sort s (fun x => Real.exp ((W {a,b})⁻¹ * w x))]

lemma sector_wire_log (hd : 0 < W {a,b}) {r : ℝ} (hr : 0 < r)
    (h : HasSum (fun x => Real.exp (w x / W {a,b})) r) :
    (ScoreSector.sector P) (Layout.wire a b X) (fun p => w p.1) (wire X K) = ↑(W {a,b} * Real.log r) := by
  apply le_antisymm
  · rw [(ScoreSector.sector_wire_le_iff P) a b _ hd, mul_div_cancel_left₀ _ hd.ne', Real.exp_log hr]
    exact fun s => sum_le_hasSum s (fun _ _ => (Real.exp_pos _).le) h
  · by_contra! hn
    obtain ⟨y, hy, hy'⟩ := EReal.exists_between_coe_real hn
    have hub := ((ScoreSector.sector_wire_le_iff P) a b w hd y).mp hy.le
    have hir := le_of_tendsto h (Eventually.of_forall hub)
    rw [← Real.log_le_iff_le_exp hr, le_div_iff₀ hd, mul_comm] at hir
    exact hy'.not_ge (EReal.coe_le_coe_iff.mpr hir)

lemma sector_wire_geometric {c : ℝ} (hc : 0 < c) :
    (ScoreSector.sector P) (Layout.wire a b ℕ) (fun p => -c * p.1) (wire ℕ K) =
      ↑(W {a,b} * -Real.log (1 - Real.exp (-c / W {a,b}))) := by
  rcases (P.width_nonneg {a,b} (by simp)).eq_or_lt with he | hd
  · rw [(ScoreSector.sector_wire_zero P) a b (fun x : ℕ => -c * x) he.symm, ← he, zero_mul]
    apply le_antisymm
    · exact iSup_le fun x => EReal.coe_le_coe_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _))

    · exact le_iSup_of_le 0 (by simp)
  · have he : Real.exp (-c / W {a,b}) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hc) hd)
    rw [← Real.log_inv]
    refine ScoreSector.sector_wire_log (w := fun x : ℕ => -c * x) P a b hd
      (inv_pos.mpr (sub_pos.mpr he)) ?_
    refine (hasSum_geometric_of_lt_one (Real.exp_pos _).le he).congr_fun fun x => ?_
    rw [← Real.exp_nat_mul, mul_comm (-c), ← mul_div_assoc]


-- Credit: part of the sector_wire upper bound proof (diagonal decomposition,
-- layout support) adapts val_wire_soft (seed OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum) for scored prices.


-- === RankCircuits/ScoreSector.lean ===




end Conjectures.Bsd.SgCapacityScreenV1.ScoreSector
