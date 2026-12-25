import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ScC06aPriceOps

noncomputable section

namespace Conjectures.Bsd.SgCapacityScreenV1.ScoreSector

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.SgCapacityScreenV1
open Conjectures.Bsd.SgCapacityScreenV1.P
open Filter Topology
open scoped Classical

-- === Defs.lean ===


open scoped Classical
variable {S I K X Y : Type}


def SameHist (L : Layout S X) (x y : I → X) : Prop :=
  ∀ s, ∃ e : Equiv.Perm I, ∀ i, L.rel s (x i) (y (e i))

def IsScore (L : Layout S X) (w : X → ℝ) : Prop :=
  ∀ ⦃I : Type⦄ [Fintype I] ⦃x y : I → X⦄,
    (ScoreSector.SameHist L) x y → ∑ i, w (x i) = ∑ i, w (y i)



structure Trial (L : Layout S X) where
  I : Type
  [fintypeI : Fintype I]
  [nonemptyI : Nonempty I]
  A : Type
  [finiteA : Finite A]
  M : Layout S A
  word : A → I → X
  loc (i : I) : M.Local L (fun a => word a i)

namespace Trial


variable {L : Layout S X} (t : Trial L)

instance instFintypeI : Fintype t.I := t.fintypeI
instance instNonemptyI : Nonempty t.I := t.nonemptyI
instance instFiniteA : Finite t.A := t.finiteA

def len : ℕ := Fintype.card t.I

def score (w : X → ℝ) (a : t.A) : ℝ := ∑ i, w (t.word a i)

def read [CommMonoid K] (T : X → K) (a : t.A) : K := ∏ i, T (t.word a i)

def Flat (w : X → ℝ) : Prop := ∀ a b, t.score w a = t.score w b

def Hist : Prop := ∀ a b, (ScoreSector.SameHist L) (t.word a) (t.word b)

def payoff [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (P : Price W v)
    (w : X → ℝ) (T : X → K) (a : t.A) : ℝ :=
  (P.real t.M (t.read T) + t.score w a) / t.len

def map {S' : Type} (f : S → S') : Trial (L.map f) where
  I := t.I
  A := t.A
  M := t.M.map f
  word := t.word
  loc i := (t.loc i).map f

end Trial


def sector [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (P : Price W v) (L : Layout S X) (w : X → ℝ) (T : X → K) : EReal :=
  ⨆ (t : Trial L) (_ : t.Flat w) (a : t.A) (_ : t.read T a ≠ 0),
    (t.payoff P w T a : EReal)



-- === Rectangle.lean ===



open scoped Classical
variable {S I K X Y : Type} {L : Layout S X}


def Rectangle (L : Layout S X) (s : Set X) : Prop :=
  s.Nonempty → ∀ x, (∀ a, ∃ y ∈ s, L.rel a x y) → x ∈ s

namespace Rectangle
variable {s : Set X}

def layout (h : (ScoreSector.Rectangle L) s) : Layout S s where
  rel a x y := L.rel a x y
  equivalence _ := ⟨fun _ => L.refl _ _, fun h => L.symm h, fun h g => L.trans h g⟩
  separate g := Subtype.ext (L.separate g)
  glue x f := by
    obtain ⟨y, hy⟩ := L.glue x (fun a => f a)
    exact ⟨⟨y, h ⟨x, x.property⟩ y (fun a => ⟨f a, (f a).property, hy a⟩)⟩, hy⟩

lemma local_val (h : (ScoreSector.Rectangle L) s) : h.layout.Local L Subtype.val := fun _ _ _ => id

lemma supp_subset (h : (ScoreSector.Rectangle L) s) : h.layout.supp ⊆ L.supp :=
  fun _ ⟨x,y,hxy⟩ => ⟨x,y,hxy⟩

end Rectangle

variable [Field K] {v : AbsoluteValue K ℝ} [Finite X] (P : FlexPrice S v) {s : Set X}

lemma val_rectangle (h : (ScoreSector.Rectangle L) s) (T : X → K) :
    P.val h.layout (fun x => T x) = P.val L (s.indicator T) := by
  apply le_antisymm
  · exact fp_val_le_of_pull P h.local_val fun x => (Set.indicator_of_mem x.property _).symm
  · let := Fintype.ofFinite s
    refine fp_val_le_of_push P h.local_val fun x => ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Finset.sum_eq_single (⟨x,hx⟩ : s)]
      · simp
      · exact fun _ _ ne => ite_eq_right fun e => ne (Subtype.ext e)
      · simp
    · rw [Set.indicator_of_notMem hx]
      symm
      apply Finset.sum_eq_zero
      intro y _
      exact ite_eq_right fun (e : ↑y = x) => hx (e ▸ y.property)

lemma real_rectangle (h : (ScoreSector.Rectangle L) s) (T : X → K) :
    P.real h.layout (fun x => T x) = P.real L (s.indicator T) := by
  rw [FlexPrice.real, val_rectangle]; rfl



-- === Basic.lean ===



open scoped Classical
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}



namespace SameHist
variable {x y z : I → X}

lemma refl (L : Layout S X) (x : I → X) : (ScoreSector.SameHist L) x x :=
  fun s => ⟨.refl _, fun i => L.refl s (x i)⟩

lemma symm (h : (ScoreSector.SameHist L) x y) : (ScoreSector.SameHist L) y x := fun s => by
  obtain ⟨e, he⟩ := h s
  exact ⟨e.symm, fun i => L.symm (by simpa using he (e.symm i))⟩

lemma trans (h : (ScoreSector.SameHist L) x y) (h' : (ScoreSector.SameHist L) y z) : (ScoreSector.SameHist L) x z := fun s => by
  obtain ⟨e, he⟩ := h s
  obtain ⟨f, hf⟩ := h' s
  exact ⟨e.trans f, fun i => L.trans (he i) (hf _)⟩

lemma of_map {f : S → S'} (h : (ScoreSector.SameHist (L.map f)) x y) : (ScoreSector.SameHist L) x y := fun s => by
  obtain ⟨e, he⟩ := h (f s)
  exact ⟨e, fun i => he i s rfl⟩

lemma push {f : X → Y} (h : (ScoreSector.SameHist L) x y) (hf : L.Local M f) :
    (ScoreSector.SameHist M) (fun i => f (x i)) (fun i => f (y i)) := fun s => by
  obtain ⟨e, he⟩ := h s
  exact ⟨e, fun i => hf s (he i)⟩

end SameHist

namespace IsScore

lemma const (L : Layout S X) (c : ℝ) : (ScoreSector.IsScore L) (fun _ => c) :=
  fun _ _ _ _ _ => rfl

lemma add (h : (ScoreSector.IsScore L) w) (h' : (ScoreSector.IsScore L) w') :
    (ScoreSector.IsScore L) (fun x => w x + w' x) := fun _ _ _ _ e => by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h e, h' e]

lemma sub (h : (ScoreSector.IsScore L) w) (h' : (ScoreSector.IsScore L) w') :
    (ScoreSector.IsScore L) (fun x => w x - w' x) := fun _ _ _ _ e => by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h e, h' e]

lemma neg (h : (ScoreSector.IsScore L) w) : (ScoreSector.IsScore L) (fun x => -w x) := fun _ _ _ _ e => by
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, h e]

lemma const_mul (h : (ScoreSector.IsScore L) w) (c : ℝ) : (ScoreSector.IsScore L) (fun x => c * w x) := fun _ _ _ _ e => by
  rw [← Finset.mul_sum, ← Finset.mul_sum, h e]

lemma sum {J : Type*} {w : J → X → ℝ} {s : Finset J} (h : ∀ j ∈ s, (ScoreSector.IsScore L) (w j)) :
    (ScoreSector.IsScore L) (fun x => ∑ j ∈ s, w j x) := fun _ _ _ _ e =>

  Finset.sum_comm.trans ((Finset.sum_congr rfl fun j hj => h j hj e).trans Finset.sum_comm)

lemma pull {f : Y → X} (h : (ScoreSector.IsScore L) w) (hf : M.Local L f) :
    (ScoreSector.IsScore M) (fun y => w (f y)) := fun _ _ _ _ e => h (e.push hf)

lemma map (h : (ScoreSector.IsScore L) w) (f : S → S') :
    (ScoreSector.IsScore (L.map f)) w := fun _ _ _ _ e => h e.of_map

end IsScore

lemma At.isScore {s : S} (h : L.At s w) : (ScoreSector.IsScore L) w := fun _ _ _ _ e => by
  obtain ⟨σ, hσ⟩ := e s
  exact Fintype.sum_equiv σ _ _ fun i => h _ _ (hσ i)

lemma isScore_atom (s : S) (w : X → ℝ) : (ScoreSector.IsScore (Layout.atom s X)) w :=
  (At.isScore (Layout.at_atom s w))

lemma Pure.prod_of_sameHist [Fintype I] [CommMonoid K] (h : L.Pure T)
    {x y : I → X} (e : (ScoreSector.SameHist L) x y) :
    ∏ i, T (x i) = ∏ i, T (y i) := by
  obtain ⟨s, c, f, hf, he⟩ := h
  simp only [he, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_comm.trans ((Finset.prod_congr rfl ?_).trans Finset.prod_comm)
  intro i _
  obtain ⟨σ, hσ⟩ := e i
  exact Fintype.prod_equiv σ _ _ fun j => hf i _ _ (hσ j)



namespace Trial

lemma len_pos (t : Trial L) : 0 < t.len := Fintype.card_pos

lemma cast_len_pos (t : Trial L) : 0 < (t.len : ℝ) := by exact_mod_cast t.len_pos

lemma local_word (t : Trial L) :
    t.M.Local (Layout.pi fun _ => L) t.word := fun _ _ _ h i => t.loc i _ h

variable {t : Trial L}

lemma Hist.flat (h : t.Hist) (hw : (ScoreSector.IsScore L) w) : t.Flat w :=
  fun a b => hw (h a b)

lemma flat_const (t : Trial L) (c : ℝ) : t.Flat (fun _ => c) :=
  fun _ _ => rfl

lemma score_const (t : Trial L) (c : ℝ) (a : t.A) :
    t.score (fun _ => c) a = t.len * c := by simp [score, len]

lemma score_add (t : Trial L) (w w' : X → ℝ) (a : t.A) :
    t.score (fun x => w x + w' x) a = t.score w a + t.score w' a :=
  Finset.sum_add_distrib

lemma Flat.add (h : t.Flat w) (h' : t.Flat w') : t.Flat (fun x => w x + w' x) :=
  fun a b => by rw [score_add, score_add, h a b, h' a b]

lemma Hist.read_eq [CommMonoid K] (h : t.Hist) (hT : L.Pure T) (a b : t.A) :
    t.read T a = t.read T b := Pure.prod_of_sameHist hT (h a b)

lemma read_ne_zero_iff [Field K] {a : t.A} :
    t.read T a ≠ 0 ↔ ∀ i, T (t.word a i) ≠ 0 := by unfold read; simp [Finset.prod_ne_zero_iff]

def push (t : Trial L) {f : X → Y} (hf : L.Local M f) : Trial M where
  I := t.I
  A := t.A
  M := t.M
  word a i := f (t.word a i)
  loc i := hf.comp (t.loc i)

lemma Hist.push (h : t.Hist) {f : X → Y} (hf : L.Local M f) :
    (t.push hf).Hist := fun a b => (h a b).push hf

def single [Finite X] (L : Layout S X) : Trial L where
  I := Unit
  A := X
  M := L
  word a _ := a
  loc _ := L.local_id

section
variable [Finite X]

lemma len_single (L : Layout S X) : (single L).len = 1 := by unfold len single; simp

lemma score_single (L : Layout S X) (w : X → ℝ) :
    (single L).score w = w := by ext; unfold score single; simp

lemma read_single [CommMonoid K] (L : Layout S X) (T : X → K) :
    (single L).read T = T := by ext; unfold read single; simp

lemma payoff_single [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)
    (L : Layout S X) (w : X → ℝ) (T : X → K) (x : X) :
    (single L).payoff P w T x = P.real L T + w x := by
  unfold Trial.payoff; rw [score_single, read_single, len_single, Nat.cast_one, div_one]; rfl

end

end Trial

variable [Field K] {v : AbsoluteValue K ℝ}

open Trial
variable (P : Price W v)

lemma sector_le {r : EReal}
    (h : ∀ t : Trial L, t.Flat w → ∀ a, t.read T a ≠ 0 → ↑(t.payoff P w T a) ≤ r) :
    (ScoreSector.sector P) L w T ≤ r := by
  unfold sector
  exact iSup_le fun t => iSup_le fun ht => iSup_le fun a => iSup_le (h t ht a)

lemma payoff_le_sector {t : Trial L} {a : t.A} (ht : t.Flat w) (ha : t.read T a ≠ 0) :
    (t.payoff P w T a : EReal) ≤ (ScoreSector.sector P) L w T := by
  unfold sector
  exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le a (le_iSup_of_le ha le_rfl)))

lemma sector_zero_tensor (L : Layout S X) (w : X → ℝ) :
    (ScoreSector.sector P) L w 0 = ⊥ := by
  refine le_bot_iff.mp ((ScoreSector.sector_le P) fun t _ _ ha => False.elim ?_)
  exact read_ne_zero_iff.mp ha (Classical.arbitrary t.I) rfl

lemma sector_le_of_pull {U : Y → K} {u : Y → ℝ} {f : Y → X}
    (hf : M.Local L f) (hT : ∀ y, U y = T (f y)) (hw : ∀ y, u y = w (f y)) :
    (ScoreSector.sector P) M u U ≤ (ScoreSector.sector P) L w T := by
  rw [show U = _ from funext hT, show u = _ from funext hw]
  exact (ScoreSector.sector_le P) fun t ht a ha => by
    let t' := t.push hf
    have ht' : t'.Flat w := ht
    exact ScoreSector.payoff_le_sector P ht' ha

lemma sector_pull_le (w : X → ℝ) (T : X → K) {f : Y → X} (hf : M.Local L f) :
    (ScoreSector.sector P) M (fun y => w (f y)) (fun y => T (f y)) ≤ (ScoreSector.sector P) L w T :=
  (ScoreSector.sector_le_of_pull P) hf (fun _ => rfl) (fun _ => rfl)

lemma sector_equiv {U : Y → K} {u : Y → ℝ} (e : X ≃ Y) (he : L.Local M e)
    (hT : ∀ x, T x = U (e x)) (hw : ∀ x, w x = u (e x)) :
    (ScoreSector.sector P) L w T = (ScoreSector.sector P) M u U :=
  le_antisymm ((ScoreSector.sector_le_of_pull P) he hT hw) <|
    (ScoreSector.sector_le_of_pull P) he.symm (fun _ => by rw [hT, e.apply_symm_apply])
      (fun _ => by rw [hw, e.apply_symm_apply])

lemma sector_comap (L : Layout S X) (w : X → ℝ) (T : X → K) (e : Y ≃ X) :
    (ScoreSector.sector P) (L.comap e) (fun y => w (e y)) (fun y => T (e y)) = (ScoreSector.sector P) L w T :=
  (ScoreSector.sector_equiv P) e (L.local_comap e) (fun _ => rfl) (fun _ => rfl)

lemma sector_const_score [Finite X] (L : Layout S X) (c : ℝ) (hT : T ≠ 0) :
    (ScoreSector.sector P) L (fun _ => c) T = ↑(P.real L T + c) := by
  apply le_antisymm
  · refine (ScoreSector.sector_le P) fun t _ a ha => EReal.coe_le_coe_iff.mpr ?_
    have h := fp_val_le_of_pull P.toFlexPrice (T := tpi fun _ => T) (U := t.read T)
      t.local_word (fun _ => rfl)
    rw [fp_val_eq_real P.toFlexPrice _ (fun e => ha (congrFun e a)), fp_val_tpi P.toFlexPrice] at h
    simp only [fp_val_eq_real P.toFlexPrice _ hT] at h
    rw [← WithBot.coe_sum, WithBot.coe_le_coe, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Trial.len] at h

    rw [payoff, score_const, div_le_iff₀ t.cast_len_pos, mul_comm (_ + _), mul_add]
    gcongr
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hT
    rw [← payoff_single P L (fun _ => c) T x]
    exact (ScoreSector.payoff_le_sector P) (flat_const _ _) (by rw [read_single]; exact hx)

lemma sector_zero_score [Finite X] (L : Layout S X) (hT : T ≠ 0) :
    (ScoreSector.sector P) L (fun _ => 0) T = ↑(P.real L T) := by rw [(ScoreSector.sector_const_score P) L _ hT, add_zero]

lemma entry_le_sector (L : Layout S X) (w : X → ℝ) {x : X} (hx : T x ≠ 0) :
    (Real.log (v (T x)) + w x : ℝ) ≤ (ScoreSector.sector P) L w T := by
  let N := Layout.subsingle S Unit
  let D : Unit → K := fun _ => T x
  have hd : D ≠ 0 := fun e => hx (congrFun e ())
  have h := fp_val_const P.toFlexPrice N (T x)
  rw [fp_val_eq_real P.toFlexPrice _ hd, logBot, ite_eq_right ((map_ne_zero v).mpr hx), WithBot.coe_eq_coe] at h
  rw [← h, ← (ScoreSector.sector_const_score P) N _ hd]
  exact (ScoreSector.sector_pull_le P) _ _ (N.local_const L x)

lemma sector_eq_bot :
    (ScoreSector.sector P) L w T = ⊥ ↔ T = 0 := by
  refine ⟨fun he => ?_, fun h => h ▸ (ScoreSector.sector_zero_tensor P) L w⟩
  by_contra h
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  exact EReal.coe_ne_bot _ (le_bot_iff.mp (((ScoreSector.entry_le_sector P) L w hx).trans_eq he))

lemma sector_add_const (L : Layout S X) (w : X → ℝ) (c : ℝ) (T : X → K) :
    (ScoreSector.sector P) L (fun x => w x + c) T = (ScoreSector.sector P) L w T + c := by
  have hh (w : X → ℝ) (c : ℝ) :
      (ScoreSector.sector P) L (fun x => w x + c) T ≤ (ScoreSector.sector P) L w T + c := by
    refine (ScoreSector.sector_le P) fun t ht a ha => ?_
    have hw : t.Flat w := fun a b => by
      simpa only [score_add, score_const, add_left_inj] using ht a b
    refine le_trans ?_ (add_le_add ((ScoreSector.payoff_le_sector P) hw ha) le_rfl)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, payoff, payoff, score_add, score_const, ← add_assoc, add_div, mul_comm _ c, mul_div_cancel_right₀ c t.cast_len_pos.ne']
  refine le_antisymm (hh w c) ?_
  have h := add_le_add (hh (fun x => w x + c) (-c)) (le_refl (c : EReal))
  rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero,
    show (fun x => w x + c + -c) = w from funext fun _ => by simp] at h



-- === Slice.lean ===



open scoped Classical
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

open Filter


namespace Trial

def comp (t : Trial L) (r : Trial t.M) : Trial L where
  I := r.I × t.I
  A := r.A
  M := r.M
  word a i := t.word (r.word a i.1) i.2
  loc i := (t.loc i.2).comp (r.loc i.1)

lemma len_comp (t : Trial L) (r : Trial t.M) :
    (t.comp r).len = r.len * t.len := Fintype.card_prod _ _

lemma score_comp (t : Trial L) (r : Trial t.M) (w : X → ℝ) :
    (t.comp r).score w = r.score (t.score w) :=
  funext fun _ => Fintype.sum_prod_type _

lemma read_comp [CommMonoid K] (t : Trial L) (r : Trial t.M) (T : X → K) :
    (t.comp r).read T = r.read (t.read T) :=
  funext fun _ => Fintype.prod_prod_type _

lemma hist_comp (t : Trial L) {r : Trial t.M} (hr : r.Hist) :
    (t.comp r).Hist := fun a b s => by
  obtain ⟨e, he⟩ := hr a b s
  exact ⟨e.prodCongr (.refl _), fun i => t.loc i.2 _ (he i.1)⟩

end Trial

lemma eventually_log_types (I : Type) [Finite I] {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c * Real.log (Nat.card (I → Fin (n + 1))) ≤ n * ε := by
  rcases hc.eq_or_lt with rfl | hc
  · exact Eventually.of_forall fun n => by rw [zero_mul]; positivity
  filter_upwards [eventually_bits_types I (show 0 < ε / c / Real.log 2 by positivity)] with n hn
  rw [bits, Real.logb, mul_comm _ (n : ℝ), ← mul_div_assoc, div_le_div_iff_of_pos_right
    (show 0 < Real.log 2 by positivity), ← mul_div_assoc, le_div_iff₀ hc] at hn
  rwa [mul_comm]

namespace Slice
variable {n : ℕ}

abbrev Bins (L : Layout S X) := (s : L.supp) × L.Leg s

def counts (L : Layout S X) (x : Fin n → X) (b : Bins L) : Fin (n+1) :=
  wordType (fun i => L.coord b.1 (x i)) b.2

lemma sameHist_of_counts {x y : Fin n → X} (h : counts L x = counts L y) :
    (ScoreSector.SameHist L) x y := fun s => by
  by_cases hs : s ∈ L.supp
  · have he : wordType (fun i => L.coord s (x i)) = wordType (fun i => L.coord s (y i)) :=
      funext fun j => congrFun h ⟨⟨s,hs⟩, j⟩
    obtain ⟨σ, hσ⟩ := perm_of_wordType_eq he
    exact ⟨σ, fun i => (L.coord_eq_iff ..).mp (hσ i).symm⟩
  · exact ⟨.refl _, fun _ => L.rel_of_notMem hs _ _⟩

def countsFiber (b : Bins L → Fin (n+1)) : Set (Fin n → X) := {x | counts L x = b}

lemma rectangle_part (b : Bins L → Fin (n+1)) : ScoreSector.Rectangle (L.pow n) (countsFiber b) :=
  fun _ x hx => funext fun ⟨s,j⟩ => by
    obtain ⟨y, hy, h⟩ := hx s
    have e : (fun i => L.coord s (x i)) = fun i => L.coord s (y i) :=
      funext fun i => L.at_coord s _ _ (h i)
    calc
      _ = counts L y ⟨s,j⟩ := congrFun (congrArg wordType e) j
      _ = _ := congrFun (show counts L y = b from hy) _

variable [Finite X]

def trial [NeZero n] (b : Bins L → Fin (n+1)) : Trial L where
  I := Fin n
  A := countsFiber b
  M := (rectangle_part b).layout
  word := Subtype.val
  loc i _ _ _ h := h i

lemma hist_trial [NeZero n] (b : Bins L → Fin (n+1)) : (trial b).Hist :=
  fun x y => sameHist_of_counts (Eq.trans x.property (Eq.symm y.property))

end Slice

open Trial
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Slice in
lemma exists_hist_trial [Finite X] (L : Layout S X) (hT : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Trial L, t.Hist ∧ t.read T ≠ 0 ∧
      (t.len : ℝ) * (P.real L T - ε) ≤ P.real t.M (t.read T) := by
  rcases isEmpty_or_nonempty S with h | ⟨⟨s⟩⟩
  · refine ⟨single L, fun _ _ s => isEmptyElim s, by rwa [read_single], ?_⟩
    rw [len_single, read_single, Nat.cast_one, one_mul]
    exact sub_le_self _ hε.le
  have : Finite ↥L.supp := L.finite_supp
  let s' := insert s L.finite_supp.toFinset
  have hs : s'.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s' := by simp [s']
  obtain ⟨n, hn, hnε⟩ := ((eventually_gt_atTop 0).and
    (eventually_log_types (Bins L) (P.width_nonneg _ hs) hε)).exists
  have : NeZero n := ⟨hn.ne'⟩
  let := Fintype.ofFinite (Bins L)
  let D (b : Bins L → Fin (n+1)) := (countsFiber b).indicator (tpow T n)
  have hd : ∑ b, D b = tpow T n := by
    funext x
    simp only [Finset.sum_apply, D, Set.indicator, countsFiber, Set.mem_ofPred_eq]
    classical
    rw [Finset.sum_eq_single (counts L x)]
    · exact ite_eq_left rfl
    · intro b _ hb
      exact ite_eq_right (Ne.symm hb)
    · exact fun h => (h (Finset.mem_univ _)).elim

  obtain ⟨b, hb, hp⟩ := pr_exists_term_real P hs ((L.supp_pow n).trans hL)
    (T := D) (hd ▸ tpow_ne_zero hT n)
  refine ⟨trial b, hist_trial b, ?_, ?_⟩
  · apply (P.val_eq_bot (L := (rectangle_part b).layout)).not.mp
    rw [show (trial b).read T = fun x : countsFiber b => tpow T n x from rfl, val_rectangle P.toFlexPrice]
    exact P.val_eq_bot.not.mpr hb
  · have hpow : P.real (L.pow n) (tpow T n) = n * P.real L T := by
      simpa using fp_real_tpi P.toFlexPrice (fun _ : Fin n => L) (fun _ => hT)
    rw [show (trial b).len = n from Fintype.card_fin n]
    change _ ≤ P.real (rectangle_part b).layout (fun x => tpow T n x)
    rw [real_rectangle P.toFlexPrice, mul_sub, sub_le_iff_le_add]
    rw [hd, hpow, ← Nat.card_eq_fintype_card] at hp
    exact hp.trans (add_le_add le_rfl hnε)

lemma sector_le_of_hist_flat {z : EReal}
    (h : ∀ t : Trial L, t.Hist → t.Flat w → ∀ a, t.read T a ≠ 0 → ↑(t.payoff P w T a) ≤ z) :
    (ScoreSector.sector P) L w T ≤ z := by
  refine (ScoreSector.sector_le P) fun t ht a ha => ?_
  by_contra! hlt
  obtain ⟨y, hy, hyy⟩ := EReal.exists_between_coe_real hlt
  rw [EReal.coe_lt_coe_iff, payoff, lt_div_iff₀ t.cast_len_pos] at hyy
  obtain ⟨r, hr, hne, hp⟩ := (ScoreSector.exists_hist_trial P) t.M
    (show t.read T ≠ 0 from fun e => ha (congrFun e _)) (sub_pos.mpr hyy)
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
  have hscore (x) : (t.comp r).score w x = r.len * t.score w a := by
    conv_lhs => rw [score_comp, show t.score w = fun _ => t.score w a from funext fun j => ht j a]
    exact score_const ..
  have hz := h _ (t.hist_comp hr) (fun _ _ => by rw [hscore, hscore]) b
    (by rw [read_comp]; exact hb)
  simp only [payoff, read_comp] at hz
  have hi := EReal.coe_lt_coe_iff.mp (hz.trans_lt hy)
  rw [div_lt_iff₀ (t.comp r).cast_len_pos, len_comp, Nat.cast_mul] at hi
  change P.real r.M _ + _ < _ at hi
  rw [hscore b] at hi
  linarith only [hp, hi]

lemma sector_le_of_hist {z : EReal}
    (h : ∀ t : Trial L, t.Hist → ∀ a, t.read T a ≠ 0 → ↑(t.payoff P w T a) ≤ z) :
    (ScoreSector.sector P) L w T ≤ z :=
  (ScoreSector.sector_le_of_hist_flat P) fun t ht _ => h t ht



end Conjectures.Bsd.SgCapacityScreenV1.ScoreSector
