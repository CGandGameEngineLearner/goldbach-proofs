import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.B04cBoseBasic
import Conjectures.Bsd.ShaStarGrowStepV1.ScS03PriceJoint

noncomputable section

namespace Conjectures.Bsd.SgCapacityScreenV1.Bose

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits
open Conjectures.Bsd.SgCapacityScreenV1
open Conjectures.Bsd.SgCapacityScreenV1.P
open Conjectures.Bsd.SgCapacityScreenV1.ScoreSector
open Conjectures.Bsd.SgCapacityScreenV1.Mom
open Conjectures.Bsd.SgCapacityScreenV1.Joint
open Filter Topology MeasureTheory
open scoped Classical

class PgInst : Prop where
  get : Conjectures.Bsd.ShaStarGrowV1.SgPriceGeometry

lemma pg_laws [h : PgInst] {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) : WireGeometry.WireLaws p.d := h.get.laws p

lemma pg_cat [h : PgInst] {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b m : S}
    (hb : WireGeometry.Between p.d a b m t) (z : S) :
    p.d m z ^ 2 ≤ (1 - t) * p.d a z ^ 2 + t * p.d b z ^ 2 - t * (1 - t) * p.d a b ^ 2 :=
  h.get.cat p ht hb z

lemma pg_insert_many [h : PgInst] {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) {I : Type}
    (a b : I → S) (t : I → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ W' : Finset (S ⊕ I) → ℝ, ∃ q : Price W' v,
      Conjectures.Bsd.ShaStarGrowV1.SgPriceExtends q Sum.inl p ∧
      ∀ i, WireGeometry.Between q.d (.inl (a i)) (.inl (b i)) (.inr i) (t i) :=
  h.get.insert_many p a b t ht

lemma sgExt_d {S T K : Type} [Field K] {v : AbsoluteValue K ℝ}
    {W : Finset S → ℝ} {W' : Finset T → ℝ} {q : Price W' v} {f : S → T} {p : Price W v}
    (h : Conjectures.Bsd.ShaStarGrowV1.SgPriceExtends q f p) (a b : S) :
    q.d (f a) (f b) = p.d a b := by
  classical
  have : Nonempty ({a, b} : Finset S) := ⟨⟨a, by simp⟩⟩
  have hh : (pr_pull q f).val (Layout.shared ((↑) : ({a, b} : Finset S) → S) (Fin 2))
      (shared ({a, b} : Finset S) (Fin 2) K) = p.val _ _ := h _ _
  rw [pr_val_shared, pr_val_shared] at hh
  have he1 : Finset.univ.image ((↑) : ({a, b} : Finset S) → S) = {a, b} := by ext; simp [eq_comm]
  rw [he1] at hh
  have hpull : W' (Finset.image f {a, b}) * Real.log (Nat.card (Fin 2)) =
      W {a, b} * Real.log (Nat.card (Fin 2)) := by
    have := WithBot.coe_injective hh
    simpa [Finset.image_image] using this
  have hfin : W' {f a, f b} * Real.log (Nat.card (Fin 2)) =
      W {a, b} * Real.log (Nat.card (Fin 2)) := by
    rw [show ({f a, f b} : Finset T) = Finset.image f {a, b} by simp]
    exact hpull
  exact (mul_left_inj' (Real.log_pos (by simp)).ne').mp hfin


-- === RankCircuits/Bose/Motion.lean ===





open scoped Classical

variable {S K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} {P : Price W v}
  {S' : Type} {W' : Finset S' → ℝ} {Q : Price W' v}


variable {X I : Type}

lemma sector_extends {f : S → S'} (h : Conjectures.Bsd.ShaStarGrowV1.SgPriceExtends Q f P)
    {L : Layout S X} (hL : L.supp.Finite) {w : X → ℝ} (hw : (ScoreSector.IsScore L) w) (T : X → K) :
    (ScoreSector.sector Q) (L.map f) w T = (ScoreSector.sector P) L w T := by
  have := (ScoreSector.sector_scale Q) P hL f id hw T zero_lt_one
    (fun M _ D => by rw [one_mul,Layout.map_id]; exact congrArg (WithBot.unbotD 0) (h M D))
  simpa using this

lemma sector_between (P : Price W v)
    {L : Layout I X} (hL : L.supp.Finite) {w a b : X → ℝ}
    (ha : (ScoreSector.IsScore L) a) (hb : (ScoreSector.IsScore L) b) {T : X → K}
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (f g h : I → S) (hm : ∀ i, Between P.d (f i) (g i) (h i) t)
    (hw : ∀ x, T x ≠ 0 → w x ≤ (1-t)*a x + t*b x) :
    (ScoreSector.sector P) (L.map h) w T ≤
      (↑(1-t):EReal)*(ScoreSector.sector P) (L.map f) a T + t*(ScoreSector.sector P) (L.map g) b T := by
  exact (ScoreSector.sector_interp P) P P hL h f g ha hb (sub_nonneg.mpr ht.2) ht.1
    (fun M _ D => Conjectures.Bsd.SgCapacityScreenV1.Joint.real_between P M D f g h ht (fun i _ => hm i)) hw


open Conjectures.Bsd.SgCapacityScreenV1.Mom

lemma modelLayout_map {I : Type} (r : S) (p : I → S) (f : S → S') :
    (modelLayout r p).map f = modelLayout (f r) (fun i => f (p i)) := by
  simp [modelLayout,Layout.map_prod,Layout.map_pi,Layout.map_atom]

def modelScore {I : Type} [Fintype I] (b : ℝ) (a : I → ℝ)
    (x : (I → ℕ) × ℕ) :=
  ∑ i, a i * x.1 i - b * x.2

lemma model_isScore {I : Type} [Fintype I] (r : S) (p : I → S)
    (b : ℝ) (a : I → ℝ) :
    (ScoreSector.IsScore (modelLayout r p)) (modelScore b a) :=
  ScoreSector.IsScore.prod
    (.pi (w:=fun i (d:ℕ) => a i * d) (fun i => ScoreSector.isScore_atom (p i) _))
    (ScoreSector.isScore_atom r (fun d : ℕ => -(b*d)))

lemma model_finite_supp {I : Type} [Finite I] (r : S) (p : I → S) :
    (modelLayout r p).supp.Finite := by
  let f : Option I → S := fun i => i.elim r p
  change (modelLayout (f none) (fun i => f (some i))).supp.Finite
  rw [← modelLayout_map, Layout.supp_map]
  exact Set.toFinite _ |>.image f

lemma model_extend {f : S → S'} (h : Conjectures.Bsd.ShaStarGrowV1.SgPriceExtends Q f P)
    (r : Pair S) (F : Finset (Pair S)) :
    model Q (r.map f) (F.image (Pair.map f)) = model P r F := by
  rw [model_index P _ _ (fun i : F => i.val) (fun _ => by simp),
    model_index Q _ _ (fun i : F => i.val.map f) (fun _ => by simp)]
  simp only [Pair.map]
  rw [← modelLayout_map]
  exact sector_extends h (model_finite_supp ..) (model_isScore ..) _

lemma model_convex {I : Type} [Fintype I]
    (r : Pair S)
    (p q m : I → Pair S)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hm : ∀ i, Between P.d (p i).site (q i).site (m i).site t)
    (hb : ∀ i, (m i).score ≤ (1-t)*(p i).score+t*(q i).score) :
    model P r (Finset.univ.image m) ≤
      (↑(1-t):EReal)*model P r (Finset.univ.image p) + t*model P r (Finset.univ.image q) := by
  rw [model_index P _ (Finset.univ.image p) p (fun _ => by simp),
    model_index P _ (Finset.univ.image q) q (fun _ => by simp),
    model_index P _ _ m (fun _ => by simp)]
  let sites (p : I → Pair S) (i : Option I) := i.elim r.site (fun j => (p j).site)
  let L := modelLayout none (@some I)
  have h (p : I → Pair S) :
      modelLayout r.site (fun i => (p i).site) = L.map (sites p) :=
    (modelLayout_map none (@some I) (sites p)).symm

  rw [h m,h p,h q]
  refine sector_between P (Set.toFinite _)
    (model_isScore _ _ _ (fun i => (p i).score))
    (model_isScore _ _ _ (fun i => (q i).score)) ht _ _ _ ?_ ?_
  · rintro (_|i)
    · simp [sites, Between, show P.d r.site r.site = 0 from pr_d_self P r.site]
    · exact hm i
  · rintro ⟨d,e⟩ -
    dsimp [modelScore]
    have ha := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_right (hb i) (Nat.cast_nonneg (d i))
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at ha
    linarith

lemma model_approx [PgInst] {I : Type} [Fintype I]
    (P : Price W v) (r : Pair S) (p q m : I → Pair S)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (he : ∀ i, (m i).score < (1-t)*(p i).score+t*(q i).score) :
    ∃ d : I → ℝ, (∀ i, 0 ≤ d i ∧
        d i ^ 2 ≤ (1-t)*P.d (p i).site (m i).site^2 +
          t*P.d (q i).site (m i).site^2 -
          t*(1-t)*P.d (p i).site (q i).site^2) ∧
      model P r (Finset.univ.image m) ≤
        (↑(1-t):EReal)*model P r (Finset.univ.image p) +
        t*model P r (Finset.univ.image q) +
        ↑(∑ i, hingeCost (d i) ((1-t)*(p i).score+t*(q i).score-(m i).score)) := by
  obtain ⟨_,Q,hQ,hj⟩ := pg_insert_many P
    (fun i => (p i).site) (fun i => (q i).site) _ (fun _ => ht)
  let f : S → S ⊕ I := Sum.inl
  refine ⟨fun i => Q.d (f (m i).site) (.inr i), fun i => ⟨pr_d_nonneg Q .., ?_⟩, ?_⟩
  · dsimp only
    rw [show Q.d (f (m i).site) (Sum.inr i) = Q.d (Sum.inr i) (f (m i).site) from pr_d_comm Q ..]
    simpa only [f,sgExt_d hQ] using pg_cat Q ht (hj i) (f (m i).site)

  rw [← model_extend hQ, ← model_extend hQ r (Finset.univ.image p),
    ← model_extend hQ r (Finset.univ.image q),
    Finset.image_image,Finset.image_image,Finset.image_image]
  let z (i : I) : Pair (S ⊕ I) := ⟨.inr i,(1-t)*(p i).score+t*(q i).score⟩
  have h := model_attach_many Q (r.map f) (Finset.univ.image z)
    Finset.univ (Pair.map f ∘ m) z
      (fun i hi => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
  refine (model_mono Q _ Finset.subset_union_right).trans (h.trans
    (add_le_add (model_convex _ _ _ z ht hj (fun _ => le_rfl)) ?_))
  rw [ereal_coe_sum]
  exact Finset.sum_le_sum fun i _ =>
    (model_wire Q (z i) ((m i).map f) (.inl (he i))).le


-- === RankCircuits/Bose/Flat.lean ===




open scoped Classical

variable {S K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

variable {E : Type}

def billPair (site : E → S) (t : ℝ) (p : Pair E) : Pair S :=
  ⟨site p.site, p.score / t⟩

def thermal (site : E → S) (t : ℝ) (r : Pair E) (F : Finset (Pair E)) :=
  (model P (billPair site t r) (F.image (billPair site t))).toReal

def Good (r : Pair E) (F : Finset (Pair E)) : Prop :=
  ∀ p ∈ F, p.score < r.score ∨ p = r

lemma Good.image {r : Pair E} {F} (h : Good r F) (site : E → S) {t : ℝ} (ht : 0 < t) :
    Good (billPair site t r) (F.image (billPair site t)) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  exact (h p hp).imp (fun hl => div_lt_div_of_pos_right hl ht) (congrArg _)

lemma Good.subset {r : Pair E} {F G} (h : Good r F) (hg : G ⊆ F) : Good r G :=
  fun _ hp => h _ (hg hp)

lemma Good.insert {r : Pair E} {F} (h : Good r F) : Good r (insert r F) :=
  fun _ hp => (Finset.mem_insert.mp hp).elim Or.inr (h _)

lemma coe_thermal {r : Pair E} {F} (h : Good r F) (site : E → S) {t : ℝ} (ht : 0 < t) :
    (thermal P site t r F : EReal) =
      model P (billPair site t r) (F.image (billPair site t)) :=
  model_real _ _ _ (h.image _ ht)

variable {ι : Type*}

lemma hinge_tendsto {u : Ultrafilter ι} {x y : ι → ℝ} {d c : ℝ}
    (hx : Tendsto x u (𝓝 d)) (hy : Tendsto y u (𝓝 c))
    (hx0 : ∀ᶠ i in u, 0 ≤ x i) (hc : 0 < c) :
    Tendsto (fun i => hingeCost (x i) (y i)) u (𝓝 (hingeCost d c)) := by
  have hd : 0 ≤ d := ge_of_tendsto hx hx0
  rcases hd.eq_or_lt with rfl | hd
  · have hz : hingeCost 0 c = 0 := by simp [hingeCost]
    rw [hz]

    rcases Ultrafilter.eventually_or.mp (hx0.mono (fun i hi => hi.eq_or_lt)) with h | h
    · apply tendsto_const_nhds.congr'
      filter_upwards [h] with i hi
      simp [hingeCost,← hi]
    have ha : Tendsto (fun i => -y i / x i) u atBot := by
      refine tendsto_atBot.2 (fun b => ?_)
      filter_upwards [h, hy.neg.eventually_lt (hx.const_mul b)
        (by simpa)] with i hi hb
      exact (div_lt_iff₀ hi).mpr hb |>.le
    have hlog := ((Real.tendsto_exp_atBot.comp ha).const_sub 1).log (by norm_num)
    simpa [Function.comp_def,hingeCost] using hx.mul hlog.neg
  exact hx.mul ((((hy.neg.div hx hd.ne').rexp.const_sub 1).log (sub_ne_zero.mpr
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hc) hd)).ne')).neg)

structure Air (ι : Type*) (E K S : Type) [PseudoMetricSpace E] [Field K] where
  u : Ultrafilter ι
  site : ι → E → S
  av : ι → AbsoluteValue K ℝ
  width : ι → Finset S → ℝ
  price : ∀ i, Price (width i) (av i)
  metric (x y) : Tendsto (fun i => (price i).d (site i x) (site i y)) u (𝓝 (dist x y))

structure Heat (ι : Type*) (E K S : Type) [PseudoMetricSpace E] [Field K]
    extends Air ι E K S where
  t : ι → ℝ
  T : ℝ
  pos : 0 < T
  tendsto : Tendsto t u (𝓝 T)

namespace Heat
section Metric
variable [PseudoMetricSpace E] (L : Heat ι E K S)

lemma tpos : ∀ᶠ i in L.u, 0 < L.t i := L.tendsto.eventually_const_lt L.pos

def pair (i : ι) (p : Pair E) := billPair (L.site i) (L.t i) p

lemma tendsto_score (p : Pair E) :
    Tendsto (fun i => (L.pair i p).score) L.u (𝓝 (p.score / L.T)) :=
  tendsto_const_nhds.div L.tendsto L.pos.ne'

def U (r : Pair E) (F : Finset (Pair E)) :=
  limUnder L.u fun i => thermal (L.price i) (L.site i) (L.t i) r F

private def fee (r p : Pair E) (i : ι) :=
  hingeCost ((L.price i).d (L.site i p.site) (L.site i r.site))
    ((L.pair i r).score - (L.pair i p).score)

private lemma tendsto_fee (r p : Pair E) (h : p.score < r.score ∨ p = r) :
    Tendsto (L.fee r p) L.u
      (𝓝 (hingeCost (dist p.site r.site) ((r.score-p.score)/L.T))) := by
  rcases h with h|rfl
  · rw [sub_div]
    exact hinge_tendsto (L.metric ..) ((L.tendsto_score _).sub (L.tendsto_score _))
      (.of_forall fun i => pr_d_nonneg (L.price i) ..)
      (sub_pos.mpr (div_lt_div_of_pos_right h L.pos))
  · unfold fee
    simp [hingeCost]

lemma tendsto_thermal {r F} (h : Good r F) :
    Tendsto (fun i => thermal (L.price i) (L.site i) (L.t i) r F) L.u (𝓝 (L.U r F)) := by
  obtain ⟨b,hb⟩ := (tendsto_finsetSum F (fun p hp => L.tendsto_fee _ _ (h p hp))).isBoundedUnder_le
  apply tendsto_nhds_limUnder
  refine (isCompact_Icc (a:=0) (b:=b) |>.ultrafilter_le_nhds
    (L.u.map _) (le_principal_iff.mpr ?_)).imp (fun x hx => hx.2)
  change ∀ᶠ i in L.u, thermal (L.price i) (L.site i) (L.t i) r F ∈ Set.Icc 0 b
  filter_upwards [L.tpos, show ∀ᶠ i in L.u, ∑ p ∈ F, L.fee r p i ≤ b from hb] with i hi hbi
  constructor
  · exact EReal.toReal_nonneg (model_nonneg ..)
  refine le_trans ?_ hbi
  rw [← EReal.coe_le_coe_iff, coe_thermal _ h _ hi,ereal_coe_sum]

  have hm := model_attach_many (L.price i) (L.pair i r) ∅ F (L.pair i) (fun _ => L.pair i r)
    (by simp)
  rw [Finset.empty_union,model_empty,zero_add] at hm
  exact hm.trans (Finset.sum_le_sum fun p hp =>
    (model_wire _ (L.pair i r) (L.pair i p)
      ((h p hp).imp (fun hl => div_lt_div_of_pos_right hl hi) (congrArg _))).le)

lemma U_empty (r : Pair E) : L.U r ∅ = 0 :=
  tendsto_nhds_unique (L.tendsto_thermal (by simp [Good]))
    (by simp [thermal,model_empty])

lemma U_wire {r p : Pair E} (h : p.score < r.score ∨ p = r) :
    L.U r {p} = hingeCost (dist p.site r.site) ((r.score-p.score)/L.T) := by
  refine tendsto_nhds_unique (L.tendsto_thermal (by simpa [Good])) ((L.tendsto_fee _ _ h).congr' ?_)
  filter_upwards [L.tpos] with i hi
  unfold thermal
  rw [Finset.image_singleton, model_wire]
  · rw [EReal.toReal_coe]; rfl
  exact h.imp (fun hl => div_lt_div_of_pos_right hl hi) (congrArg _)

lemma U_mono {F G : Finset (Pair E)} {r} (h : Good r G) (hs : F ⊆ G) :
    L.U r F ≤ L.U r G := by
  refine le_of_tendsto_of_tendsto (L.tendsto_thermal (h.subset hs)) (L.tendsto_thermal h) ?_
  filter_upwards [L.tpos] with i hi
  rw [← EReal.coe_le_coe_iff,coe_thermal _ (h.subset hs) _ hi,coe_thermal _ h _ hi]
  exact model_mono _ _ (Finset.image_subset_image hs)

lemma U_insert (r : Pair E) (F : Finset (Pair E)) :
    L.U r (insert r F) = L.U r F := by
  simp [U,thermal,model_insert]

lemma U_increment (r q : Pair E) (F G H : Finset (Pair E))
    (h : insert q F ⊆ H)
    (hr : Good r (H∪G)) (hq : Good q (F∪G)) :
    L.U r (H∪G) + L.U q F ≤ L.U r H + L.U q (F∪G) := by
  have hf := hq.subset Finset.subset_union_left
  have hh := hr.subset Finset.subset_union_left
  refine le_of_tendsto_of_tendsto ((L.tendsto_thermal hr).add (L.tendsto_thermal hf))
    ((L.tendsto_thermal hh).add (L.tendsto_thermal hq)) ?_
  filter_upwards [L.tpos] with i hi
  rw [← EReal.coe_le_coe_iff,EReal.coe_add,EReal.coe_add,coe_thermal _ hr _ hi,
    coe_thermal _ hf _ hi,coe_thermal _ hh _ hi,coe_thermal _ hq _ hi,
    Finset.image_union,Finset.image_union]
  have hm := model_increment (L.price i) (L.pair i r) (L.pair i q)
    (F.image (L.pair i)) (G.image (L.pair i)) (H.image (L.pair i))
  rw [← Finset.image_insert, Finset.union_eq_left.mpr (Finset.image_subset_image h)] at hm
  exact hm

lemma U_attach {I : Type} (s : Finset I)
    (r : Pair E) (H : Finset (Pair E)) (p q : I → Pair E)
    (h : Good r (H ∪ s.image p)) (hq : ∀ i ∈ s, q i ∈ insert r H)
    (hp : ∀ i ∈ s, (p i).score < (q i).score ∨ p i = q i) :
    L.U r (H ∪ s.image p) ≤ L.U r H +
      ∑ i ∈ s, hingeCost (dist (p i).site (q i).site) (((q i).score-(p i).score)/L.T) := by
  have hh := h.subset Finset.subset_union_left
  refine le_of_tendsto_of_tendsto (L.tendsto_thermal h)
    ((L.tendsto_thermal hh).add (tendsto_finsetSum s fun i hi => L.tendsto_fee _ _ (hp i hi))) ?_
  filter_upwards [L.tpos] with i hi
  rw [← EReal.coe_le_coe_iff,EReal.coe_add,coe_thermal _ h _ hi,
    coe_thermal _ hh _ hi,ereal_coe_sum,Finset.image_union,Finset.image_image]
  have hv : ∀ j ∈ s, L.pair i (q j) ∈ insert (L.pair i r) (H.image (L.pair i)) := by
    rw [← Finset.image_insert]
    exact fun j hj => Finset.mem_image_of_mem _ (hq j hj)
  refine (model_attach_many _ _ _ _ _ _ hv).trans (add_le_add le_rfl ?_)
  exact Finset.sum_le_sum fun j hj =>
    (model_wire _ (L.pair i (q j)) (L.pair i (p j))
      ((hp j hj).imp (fun hl => div_lt_div_of_pos_right hl hi) (congrArg _))).le

end Metric
end Heat


-- === RankCircuits/Bose/FlatMix.lean ===




open scoped Classical


open Conjectures.Bsd.SgCapacityScreenV1.Mom

variable {ι : Type*} {E S K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field K]

namespace Heat
variable (L : Heat ι E K S) [PgInst]

omit [PgInst] in
private lemma err_tendsto {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (x y z : E) (h : z = (1-t) • x + t • y) :
    Tendsto (fun i =>
      (1-t)*(L.price i).d (L.site i x) (L.site i z)^2 +
      t*(L.price i).d (L.site i y) (L.site i z)^2 -
      t*(1-t)*(L.price i).d (L.site i x) (L.site i y)^2) L.u (𝓝 0) := by
  convert (((L.metric x z).pow 2).const_mul (1-t)).add
      (((L.metric y z).pow 2).const_mul t)
    |>.sub (((L.metric x y).pow 2).const_mul (t*(1-t))) using 2
  rw [dist_eq_norm,dist_eq_norm y,dist_eq_norm x y]
  rw [show x-z = t • (x-y) by rw [h]; module,
    show y-z = -((1-t) • (x-y)) by rw [h]; module,
    norm_smul,norm_neg,norm_smul, Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  ring

variable {I : Type} [Fintype I]

private lemma mix_strict {r : Pair E} (p q m : I → Pair E)
    (hp : Good r (Finset.univ.image p))
    (hq : Good r (Finset.univ.image q))
    (hm : Good r (Finset.univ.image m))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hmv : ∀ j, (m j).site = (1-t) • (p j).site + t • (q j).site)
    (he : ∀ j, (m j).score < (1-t)*(p j).score+t*(q j).score) :
    L.U r (Finset.univ.image m) ≤
      (1-t)*L.U r (Finset.univ.image p) + t*L.U r (Finset.univ.image q) := by
  choose! d hd hi using fun i (h : 0 < L.t i) =>
    model_approx (L.price i) (L.pair i r) (L.pair i ∘ p) (L.pair i ∘ q)
      (L.pair i ∘ m) ht (fun j => by
        simp only [pair,billPair,Function.comp_apply,← mul_div_assoc,← add_div]
        exact div_lt_div_of_pos_right (he j) h)
  have hd0 (j) : Tendsto (fun i => d i j) L.u (𝓝 0) := by
    have h := L.err_tendsto ht _ _ _ (hmv j)
    have h' := h.sqrt
    rw [Real.sqrt_zero] at h'
    refine squeeze_zero' (L.tpos.mono fun i hi => (hd i hi j).1) ?_ h'
    exact L.tpos.mono fun i hi => Real.le_sqrt_of_sq_le (hd i hi j).2

  have hh (j) : Tendsto (fun i => hingeCost (d i j) ((1-t)*(L.pair i (p j)).score +
      t*(L.pair i (q j)).score-(L.pair i (m j)).score)) L.u (𝓝 0) := by
    convert hinge_tendsto (hd0 j)
      ((((L.tendsto_score (p j)).const_mul (1-t)).add
        ((L.tendsto_score (q j)).const_mul t)).sub (L.tendsto_score (m j)))
      (L.tpos.mono fun i hi => (hd i hi j).1) ?_ using 2
    · simp [hingeCost]
    · rw [← mul_div_assoc, ← mul_div_assoc,← add_div,← sub_div]
      exact div_pos (sub_pos.mpr (he j)) L.pos
  have htend := tendsto_finsetSum Finset.univ fun j _ => hh j
  rw [Finset.sum_const_zero] at htend
  conv_rhs => rw [← add_zero ((1-t)*_+t*_)]
  refine le_of_tendsto_of_tendsto (L.tendsto_thermal hm)
    ((((L.tendsto_thermal hp).const_mul _).add
      ((L.tendsto_thermal hq).const_mul _)).add htend) ?_
  filter_upwards [L.tpos] with i h
  rw [← EReal.coe_le_coe_iff,EReal.coe_add,EReal.coe_add,EReal.coe_mul,EReal.coe_mul,
    coe_thermal _ hp _ h,coe_thermal _ hq _ h,coe_thermal _ hm _ h,
    Finset.image_image,Finset.image_image,Finset.image_image]
  exact hi i h

private lemma mix_eq {r : Pair E} (p q m : I → Pair E)
    (hp : Good r (Finset.univ.image p))
    (hq : Good r (Finset.univ.image q))
    (hm : ∀ j, (m j).score < r.score)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hmv : ∀ j, (m j).site = (1-t) • (p j).site + t • (q j).site)
    (he : ∀ j, (m j).score ≤ (1-t)*(p j).score+t*(q j).score) :
    L.U r (Finset.univ.image m) ≤
      (1-t)*L.U r (Finset.univ.image p) + t*L.U r (Finset.univ.image q) := by
  let gap (j) := (r.score - (m j).score)/2
  have hgap (j) : 0 < gap j := by unfold gap; linarith [hm j]
  let u (e : ℝ) (j) := adjust (e*gap j) (m j)
  have hu (e) (h : e ≤ 1) : Good r (Finset.univ.image (u e)) := by
    rintro x hx
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hx
    left
    change (m j).score + e * gap j < _
    have := mul_le_mul_of_nonneg_right h (hgap j).le
    unfold gap at *
    linarith [hm j]
  let target := (1-t)*L.U r (Finset.univ.image p) + t*L.U r (Finset.univ.image q)

  have htend : Tendsto (fun e : ℝ => (1-e)*target+e*L.U r (Finset.univ.image (u 1)))
      (𝓝[>] 0) (𝓝 target) := by
    have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((he.const_sub 1).mul_const target).add
      (he.mul_const (L.U r (Finset.univ.image (u 1))))
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with e (he0 : 0 < e) (he1 : e < 1)
  have hlow : L.U r (Finset.univ.image (u (-e))) ≤ target :=
    L.mix_strict p q _ hp hq (hu _ (by linarith)) ht hmv
      (fun j => lt_of_lt_of_le
        (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (neg_neg_of_pos he0) (hgap j))) (he j))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hlow (by linarith)) le_rfl)
  refine L.mix_strict _ _ _ (hu _ (by linarith)) (hu 1 le_rfl) ?_
    ⟨he0.le,he1.le⟩ ?_ ?_
  · rintro x hx
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hx
    exact .inl (hm j)
  · simp [u,adjust,← add_smul]
  · intro j
    simp only [u,adjust]
    linarith [mul_pos (mul_pos he0 he0) (hgap j)]

lemma U_mix {r : Pair E} (F G H : Finset (Pair E))
    (hf : Good r F) (hg : Good r G) (hh : Good r H)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hm : ∀ m ∈ H, ∃ p ∈ insert r F, ∃ q ∈ insert r G,
      m.site = (1-t) • p.site + t • q.site ∧ m.score ≤ (1-t)*p.score + t*q.score) :
    L.U r H ≤ (1-t)*L.U r F + t*L.U r G := by
  let m := fun i : ↥(H.erase r) => i.val
  have hmem (i) : m i ∈ H := Finset.mem_of_mem_erase i.property
  choose p hp q hq hsite hscore using fun i => hm _ (hmem i)
  have hp' : Finset.univ.image p ⊆ insert r F := by
    intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
    exact hp i
  have hq' : Finset.univ.image q ⊆ insert r G := by
    intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
    exact hq i
  have hum := L.mix_eq p q m (hf.insert.subset hp') (hg.insert.subset hq')
    (fun i => (hh _ (hmem i)).resolve_right (Finset.mem_erase.mp i.property).1)
    ht hsite hscore
  rw [← L.U_insert r F, ← L.U_insert r G]
  have e : insert r (Finset.univ.image m) = insert r H := by
    ext x
    by_cases h : x=r <;> simp [m,h]
  rw [← L.U_insert r (Finset.univ.image m), e, L.U_insert] at hum
  exact hum.trans (add_le_add
    (mul_le_mul_of_nonneg_left (L.U_mono hf.insert hp') (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (L.U_mono hg.insert hq') ht.1))

end Heat


-- === RankCircuits/Bose/Extrusion.lean ===




open scoped Classical


open Conjectures.Bsd.SgCapacityScreenV1.Mom

variable {ι : Type*} {E S K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field K]

def sweep (u : Pair E) (t : ℝ) (p : Pair E) : Pair E :=
  ⟨p.site + t • u.site, p.score + t*u.score⟩

@[simp] lemma sweep_zero (u p : Pair E) : sweep u 0 p = p := by simp [sweep]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Good.union {r : Pair E} {F G} (h : Good r F) (g : Good r G) : Good r (F∪G) :=
  fun p hp => (Finset.mem_union.mp hp).elim (h p) (g p)

lemma Good.sweep {r : Pair E} {F} (h : Good r F) {u : Pair E} (hu : u.score < 0)
    {s t} (ht : s ≤ t) :
    Good (sweep u s r) (F.image (sweep u t)) := by
  rintro _ hp
  obtain ⟨p,hm,rfl⟩ := Finset.mem_image.mp hp
  rcases h p hm with hp | rfl
  · exact .inl (add_lt_add_of_lt_of_le hp (mul_le_mul_of_nonpos_right ht hu.le))
  rcases ht.eq_or_lt with rfl | hlt
  · exact .inr rfl
  · exact .inl (by dsimp [Bose.sweep]; nlinarith)

namespace Heat

variable (L : Heat ι E K S) {r : Pair E} {F H : Finset (Pair E)}

def tariff (r p : Pair E) : ℝ :=
  hingeCost (dist p.site r.site) ((r.score - p.score)/L.T)

def rate (u : Pair E) : ℝ :=
  hingeCost ‖u.site‖ (-u.score/L.T)

lemma tariff_shift (u : Pair E) (t : ℝ) (p q : Pair E) :
    L.tariff (sweep u t p) (sweep u t q) = L.tariff p q := by simp [tariff,sweep]

lemma tariff_sweep (u : Pair E) {s t : ℝ} (h : s ≤ t) (r : Pair E) :
    L.tariff (sweep u s r) (sweep u t r) = (t-s) * L.rate u := by
  rcases h.eq_or_lt with rfl | h
  · simp [tariff,hingeCost]
  have hp : t-s ≠ 0 := sub_ne_zero.mpr h.ne'
  dsimp [tariff,sweep]
  rw [dist_add_left,dist_eq_norm, ← sub_smul,norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr h.le)]

  unfold hingeCost rate
  rw [show -((r.score + s * u.score - (r.score + t * u.score))/L.T) =
      (t-s) * -(-u.score/L.T) by ring, mul_div_mul_left _ _ hp,mul_assoc]
  rfl

omit [NormedSpace ℝ E] in
lemma U_one_attach (p : Pair E) (h : Good r H) (hp : p.score < r.score ∨ p=r) :
    L.U r (insert p H) ≤ L.U r H + L.tariff r p := by
  have h' : Good r (H ∪ ({p} : Finset (Pair E)).image id) :=
    h.union (by simpa [Good])
  have := L.U_attach {p} r H id (fun _ => r) h' (by simp) (by simpa)
  simpa [tariff] using this

lemma U_sweep_le (hr : r ∈ F) (hf : Good r F)
    {u : Pair E} (hu : u.score < 0)
    {s t : ℝ} (hst : s ≤ t) (hh : Good (sweep u s r) H) :
    L.U (sweep u s r) (H ∪ F.image (sweep u t)) ≤
      L.U (sweep u s r) H + (t-s)*L.rate u + ∑ p ∈ F, L.tariff r p := by
  have h := hf.sweep hu hst
  have hr' := Finset.mem_image_of_mem (sweep u t) hr
  have e : insert (sweep u t r) H ∪ F.image (sweep u t) = H ∪ F.image (sweep u t) := by
    rw [Finset.insert_union,Finset.insert_eq_of_mem (Finset.mem_union_right _ hr')]
  rw [← e,← L.tariff_sweep u hst r]

  refine (L.U_attach F _ _ (sweep u t) (fun _ => sweep u t r)
    (e.symm ▸ hh.union h) (by simp) (fun p hp => hf.sweep hu (le_refl t) _
      (Finset.mem_image_of_mem _ hp))).trans
      (add_le_add (L.U_one_attach _ hh (h _ hr'))
        (Finset.sum_le_sum (fun p _ => (L.tariff_shift u t r p).le)))

lemma U_sweep_ge (hr : r ∈ F) (hf : Good r F)
    {u : Pair E} (hu : u.score < 0)
    {s t : ℝ} (hst : s ≤ t) :
    (t-s)*L.rate u ≤ L.U (sweep u s r) (F.image (sweep u t)) := by
  have h := hf.sweep hu hst
  have hr' := Finset.mem_image_of_mem (sweep u t) hr
  rw [← L.tariff_sweep u hst r, tariff, ← L.U_wire (h _ hr')]
  exact L.U_mono h (Finset.singleton_subset_iff.mpr hr')

variable [PgInst]

lemma U_sweep_mix (hf : Good r F) {u : Pair E} (hu : u.score < 0)
    {s a b c t : ℝ} (ha : s ≤ a) (hb : s ≤ b) (ht : t ∈ Set.Icc 0 1)
    (hc : (1-t)*a+t*b=c) (hh : Good (sweep u s r) H) :
    L.U (sweep u s r) (H ∪ F.image (sweep u c)) ≤
      (1-t)*L.U (sweep u s r) (H ∪ F.image (sweep u a)) +
      t*L.U (sweep u s r) (H ∪ F.image (sweep u b)) := by
  have hc' : s ≤ c := by
    rw [← hc]
    linarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]
  refine L.U_mix _ _ _ (hh.union (hf.sweep hu ha)) (hh.union (hf.sweep hu hb))
    (hh.union (hf.sweep hu hc')) ht ?_
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact ⟨x,by simp [hx],x,by simp [hx],by module,by linarith⟩
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  rw [← hc]
  refine ⟨sweep u a p, ?_, sweep u b p, ?_, ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  · dsimp [sweep]; module
  · dsimp [sweep]; linarith

lemma extrusion (hr : r ∈ F) (hf : Good r F)
    {u : Pair E} (hu : u.score < 0) :
    L.U r (F ∪ F.image (sweep u 1)) = L.U r F + L.rate u := by
  have ez : F.image (sweep u 0) = F := by ext; simp
  let c := ∑ p ∈ F, L.tariff r p
  have tc : Tendsto (fun t : ℝ => t*c) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Set.Ioi 0) (a:=(0:ℝ)) tendsto_id).mul_const c
  have ts : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc 0 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  apply le_antisymm
  · conv_rhs => rw [← add_zero (_+_)]
    refine ge_of_tendsto (tc.const_add _) ?_
    filter_upwards [ts] with t ht
    have hh : Good (sweep u 0 r) F := by simpa
    have hi : 0 ≤ 1 / t := div_nonneg zero_le_one ht.1.le
    have hm := (L.U_sweep_mix hf hu (le_refl 0) hi ⟨ht.1.le,ht.2⟩
      (c:=1) (by field_simp [ht.1.ne']; ring) hh).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (L.U_sweep_le hr hf hu hi hh) ht.1.le))
    rw [sweep_zero, ez, Finset.union_idempotent] at hm
    refine hm.trans_eq ?_
    dsimp [c]
    field_simp [ht.1.ne']
    ring

  · conv_rhs => rw [← add_zero (L.U _ _)]
    refine ge_of_tendsto (tc.const_add _) ?_
    filter_upwards [ts] with t ht
    let s := 1-1/t
    have hs : s ≤ 0 :=
      sub_nonpos.mpr ((le_div_iff₀ ht.1).mpr (by simpa using ht.2))
    have hs1 : s ≤ 1 := hs.trans zero_le_one
    have hi : (1-t)*1+t*s=0 := by unfold s; field_simp [ht.1.ne']; ring
    have hi' : t*((1-s)*L.rate u) = L.rate u := by linear_combination -L.rate u * hi
    have hh : Good (sweep u s r) ∅ := by simp [Good]
    have hm := (L.U_sweep_mix hf hu hs1 (le_refl s) ⟨ht.1.le,ht.2⟩ hi hh).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (L.U_sweep_le hr hf hu (le_refl s) hh) ht.1.le))
    rw [ez,Finset.empty_union,Finset.empty_union,U_empty,sub_self,zero_mul, add_zero,zero_add] at hm
    have hg := mul_le_mul_of_nonneg_left (L.U_sweep_ge hr hf hu hs1) ht.1.le
    rw [hi'] at hg
    have hv := (ez ▸ hf.sweep hu hs : Good (sweep u s r) F).union (hf.sweep hu hs1)
    have hm2 := L.U_mono hv Finset.subset_union_right
    have hm3 := L.U_increment _ r F _ F (by simp [hr]) hv
      (hf.union (by simpa using hf.sweep hu zero_le_one))
    linear_combination hm + hg + hm2 + hm3

end Heat


-- === RankCircuits/Bose/Linearize.lean ===





open MeasureTheory
open scoped CompactlySupported

section Linear

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def Extends (S : Set (V × ℝ)) (x : V × ℝ) : Prop :=
  ∀ y ∈ S, ∀ r : ℝ, 0 < r → y + r • x ∈ S

variable {S : Set (V × ℝ)} {x y : V × ℝ}

lemma Extends.zero : Extends S 0 :=
  fun _ hy _ _ => by simpa

lemma Extends.add (hx : Extends S x) (hy : Extends S y) :
    Extends S (x+y) := fun z hz r hr => by
  rw [smul_add, ← add_assoc]
  exact hy _ (hx _ hz r hr) _ hr

lemma Extends.smul (hx : Extends S x) {t : ℝ} (ht : 0 < t) :
    Extends S (t • x) := fun z hz r hr => by
  rw [smul_smul]
  exact hx _ hz _ (mul_pos hr ht)


private def rel (S : Set (V × ℝ)) (x : V × ℝ) : Submodule ℝ (V × ℝ) :=
  ⟨⟨⟨{y | ∃ a b, Extends S a ∧ Extends S b ∧ ∃ r : ℝ, y = a - b + r • x}, by
      rintro _ _ ⟨a,b,ha,hb,r,rfl⟩ ⟨c,d,hc,hd,t,rfl⟩
      exact ⟨_,_,ha.add hc,hb.add hd,r+t,by rw [add_smul]; abel⟩⟩,
    ⟨0,0,.zero,.zero,0,by simp⟩⟩, by
    rintro r _ ⟨a,b,ha,hb,t,rfl⟩
    rcases lt_trichotomy 0 r with h | rfl | h
    · exact ⟨_,_,ha.smul h,hb.smul h,r*t,by rw [smul_add,smul_sub,smul_smul]⟩
    · exact ⟨0,0,.zero,.zero,0,by simp⟩
    · exact ⟨_,_, hb.smul (neg_pos.mpr h),ha.smul (neg_pos.mpr h),r*t,
        by rw [smul_add,smul_sub,smul_smul,neg_smul,neg_smul]; abel⟩⟩

private lemma rotate (h0 : 0 ∈ S) (hx : x ∈ S) (hy : y ∈ rel S x) :
    ∃ c ∈ S, ∃ d ∈ S, ∃ s : ℝ, 0 < s ∧ s • y = d - c := by
  obtain ⟨a,b,ha,hb,r,rfl⟩ := hy

  rcases lt_trichotomy 0 r with h | rfl | h
  · have hp := inv_pos.mpr h
    exact ⟨_,hb _ h0 _ hp,_,ha _ hx _ hp,_,hp, by
      rw [smul_add,smul_sub,smul_smul,inv_mul_cancel₀ h.ne',one_smul]; abel⟩
  · exact ⟨_,hb _ h0 _ zero_lt_one,_,ha _ h0 _ zero_lt_one,_,zero_lt_one,by simp⟩
  · have hp : 0 < -r⁻¹ := neg_pos.mpr (inv_neg''.mpr h)
    exact ⟨_,hb _ hx _ hp,_,ha _ h0 _ hp,_,hp,by
      rw [smul_add,smul_sub,smul_smul,neg_mul,inv_mul_cancel₀ h.ne,neg_smul (1:ℝ),one_smul]
      abel⟩

variable [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V]

lemma linearize (h0 : 0 ∈ S) (hx : x ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 → a.2 ≤ b.2)
    (hd : ∀ v : V, ∃ y, Extends S y ∧ v ≤ y.1) :
    ∃ g : V →ₗ[ℝ] ℝ, Monotone g ∧ g x.1 = x.2 ∧ ∀ y, Extends S y → g y.1 = y.2 := by
  have pos y (hy : y ∈ rel S x) (h : 0 ≤ y.1) : 0 ≤ y.2 := by
    obtain ⟨a,ha,b,hb,r,hr,e⟩ := rotate h0 hx hy

    have h' : 0 ≤ (r • y).1 := smul_nonneg hr.le h
    rw [e] at h'
    have h'' : 0 ≤ (r • y).2 := by
      rw [e]
      exact sub_nonneg.mpr (hm _ ha _ hb (sub_nonneg.mp h'))
    exact nonneg_of_mul_nonneg_right h'' hr
  let f := (rel S x).toLinearPMap
  have hf : f.graph = rel S x := by
    apply Submodule.toLinearPMap_graph_eq
    intro y hy he
    exact le_antisymm (neg_nonneg.mp (pos _ ((rel S x).neg_mem hy)
      (by simp [he]))) (pos _ hy he.ge)
  have mem y (he : Extends S y) : y ∈ rel S x := ⟨y,0,he,.zero,0,by simp⟩
  obtain ⟨g,hg,hpos⟩ := riesz_extension (PointedCone.positive ℝ V) f
    (fun y hy => pos (y,f y) (by rw [← hf]; exact f.mem_graph y) hy)
    (fun v => by
      obtain ⟨y,he,hle⟩ := hd (-v)
      have := mem _ he
      rw [← hf,f.mem_graph_iff] at this
      obtain ⟨a,ha,-⟩ := this
      exact ⟨a,neg_le_iff_add_nonneg.mp (by rw [ha]; exact hle)⟩)
  have hg' y (hy : y ∈ rel S x) : g y.1 = y.2 := by
    rw [← hf, f.mem_graph_iff] at hy
    obtain ⟨a,ha,he⟩ := hy
    rw [← ha,hg,he]

  refine ⟨g,?_,hg' _ ⟨0,0,.zero,.zero,1,by simp⟩,fun y hy => hg' y (mem y hy)⟩
  intro a b hab
  rw [← sub_nonneg, ← map_sub]
  exact hpos _ (sub_nonneg.mpr hab)

omit [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V] in
lemma Extends.sum {ι : Type*} (s : Finset ι) (e : ι → V × ℝ) (h : ∀ i, Extends S (e i)) :
    Extends S (∑ i ∈ s, e i) :=
  Finset.sum_induction _ _ (@Extends.add _ _ _ S) .zero (fun i _ => h i)

end Linear

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

lemma representing {S : Set ((X →C_c ℝ) × ℝ)} {x} (h0 : 0 ∈ S) (hx : x ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 → a.2 ≤ b.2)
    (hc : ∀ z : X, ∃ y, Extends S y ∧ 0 ≤ y.1 ∧ 0 < y.1 z) :
    ∃ μ : Measure X, IsLocallyFiniteMeasure μ ∧ (∫ z, x.1 z ∂μ) = x.2 ∧
      ∀ y, Extends S y → (∫ z, y.1 z ∂μ) = y.2 := by
  have : PosSMulMono ℝ (X →C_c ℝ) :=
    ⟨fun _ hs _ _ h z => mul_le_mul_of_nonneg_left (h z) hs⟩
  suffices hd : ∀ v, ∃ y, Extends S y ∧ v ≤ y.1 by
    obtain ⟨g,hg,h1,h2⟩ := linearize h0 hx hm hd
    exact ⟨RealRMK.rieszMeasure ⟨g,hg⟩,inferInstance,
      (RealRMK.integral_rieszMeasure _ _).trans h1,
      fun y hy => (RealRMK.integral_rieszMeasure _ _).trans (h2 y hy)⟩
  intro f
  have cov z : ∃ y, Extends S y ∧ 0 ≤ y.1 ∧ f z < y.1 z := by
    obtain ⟨y,hy,hn,hp⟩ := hc z
    obtain ⟨r,hr,h⟩ : ∃ r : ℝ, 0 < r ∧ f z / y.1 z < r :=
      (exists_gt (max 0 (f z / y.1 z))).imp (fun r => max_lt_iff.mp)
    exact ⟨_,hy.smul hr,smul_nonneg hr.le hn,(div_lt_iff₀ hp).mp h⟩
  choose e he hn hp using cov
  obtain ⟨s,hs⟩ := f.hasCompactSupport.elim_finite_subcover
    (fun z => {w | f w < (e z).1 w}) (fun z => isOpen_lt f.continuous (e z).1.continuous)
    (fun w _ => Set.mem_iUnion.mpr ⟨w,hp w⟩)

  refine ⟨_,.sum s e he,fun z => ?_⟩
  rw [Prod.fst_sum,CompactlySupportedContinuousMap.sum_apply]
  by_cases hz : z ∈ tsupport f
  · obtain ⟨w,hw,h⟩ := Set.mem_iUnion₂.mp (hs hz)
    exact le_trans (show f z < (e w).1 z from h).le
      (Finset.single_le_sum (fun i _ => hn i z) hw)
  · rw [image_eq_zero_of_notMem_tsupport hz]
    exact Finset.sum_nonneg (fun i _ => hn i z)


end Conjectures.Bsd.SgCapacityScreenV1.Bose
