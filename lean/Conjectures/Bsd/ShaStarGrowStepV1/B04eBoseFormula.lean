import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.B04dBoseFlat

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

-- === RankCircuits/Bose/Profile.lean ===



open Conjectures.Bsd.SgCapacityScreenV1.Mom OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def linear (p : Pair E) (k : E) (a : ℝ) := ⟪p.site,k⟫ + p.score*a

def excess (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ) :=
  (insert r F).sup' (by simp) fun p => linear p k a - linear r k a

def gain (r : Pair E) (F : Finset (Pair E)) (k : E) := excess r F k 1

lemma gain_eq (r : Pair E) (F : Finset (Pair E)) (k : E) :
    gain r F k = ((insert r F).sup' (by simp) fun p => p.profile k) - r.profile k := by
  rw [Finset.apply_sup'_eq_sup'_comp _ (· - r.profile k)
    (fun x y => (show Monotone (· - r.profile k) from fun _ _ h => sub_le_sub h le_rfl).map_sup x y)]
  simp [gain,excess,linear,Pair.profile,add_comm]

variable {r p : Pair E} {F : Finset (Pair E)}

lemma le_excess (hp : p ∈ insert r F) (k : E) (a : ℝ) :
    linear p k a - linear r k a ≤ excess r F k a :=
  Finset.le_sup' (fun q => linear q k a - linear r k a) hp

lemma excess_nonneg (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ) :
    0 ≤ excess r F k a := by
  simpa using le_excess (Finset.mem_insert_self r F) k a

lemma excess_attain (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ) :
    ∃ p ∈ insert r F, excess r F k a = linear p k a - linear r k a :=
  Finset.exists_mem_eq_sup' _ _

@[simp] lemma excess_insert (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ) :
    excess r (insert r F) k a = excess r F k a := by simp [excess]

lemma excess_smul (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    excess r F (t • k) (t*a) = t * excess r F k a := by
  unfold excess
  rw [Finset.apply_sup'_eq_sup'_comp _ (t * ·)
    ((show Monotone (t * ·) from fun _ _ h => mul_le_mul_of_nonneg_left h ht).map_sup)]
  refine Finset.sup'_congr _ rfl (fun p _ => ?_)
  simp only [Function.comp_apply,linear,real_inner_smul_right]
  ring

lemma excess_continuous {α : Type} [TopologicalSpace α] {k : α → E} {a : α → ℝ}
    (hk : Continuous k) (ha : Continuous a) :
    Continuous fun x => excess r F (k x) (a x) :=
  Continuous.finset_sup'_apply (f := fun p x => linear p (k x) (a x) - linear r (k x) (a x))
    _ (fun _ _ => by unfold linear; fun_prop)

lemma gain_continuous (r : Pair E) (F : Finset (Pair E)) : Continuous (gain r F) :=
  excess_continuous continuous_id continuous_const

lemma Good.cone (hf : Good r F) : ∃ C : ℝ, 0 < C ∧
    ∀ k a, C * ‖k‖ ≤ a → excess r F k a = 0 := by
  let ratio (p : Pair E) := ‖p.site - r.site‖ / (r.score - p.score)
  obtain ⟨C,h0,h⟩ : ∃ C, 0 < C ∧ (Insert.insert r F).sup' (by simp) ratio < C :=
    (exists_gt (max (0:ℝ) _)).imp fun _ => max_lt_iff.mp
  refine ⟨C,h0,fun k a ha => le_antisymm ?_ (excess_nonneg ..)⟩
  obtain ⟨p,hp,e⟩ := excess_attain r F k a
  rw [e]
  rcases hf.insert p hp with hp' | rfl
  · have hv := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (sub_pos.mpr hp')).mp ((Finset.le_sup' ratio hp).trans h.le))
      (norm_nonneg k)
    have hi := real_inner_le_norm (p.site-r.site) k
    rw [inner_sub_left] at hi
    unfold linear
    linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp'.le)]
  · simp

lemma Good.gain_zero (hf : Good r F) : ∃ ε : ℝ, 0 < ε ∧
    ∀ k, ‖k‖ ≤ ε → gain r F k = 0 :=
  let ⟨C,hC,h⟩ := hf.cone
  ⟨1/C, by positivity, fun k hk => h _ _ (by rw [mul_comm]; exact (le_div_iff₀ hC).mp hk)⟩

namespace Heat

variable {ι : Type*} {K S : Type} [Field K] (L : Heat ι E K S) [PgInst]

private def free (r : Pair E) (F : Finset (Pair E)) (p : Pair E) : Prop :=
  (p.score < r.score ∨ p = r) ∧
  ∀ G, Good r G → F ⊆ G → L.U r (insert p G) ≤ L.U r G

omit [InnerProductSpace ℝ E] [PgInst] in
private lemma free_mem (hf : Good r F) (hp : p ∈ insert r F) : L.free r F p := by
  refine ⟨hf.insert _ hp,fun G _ h => ?_⟩
  rcases Finset.mem_insert.mp hp with rfl | h'
  · rw [L.U_insert]
  · rw [Finset.insert_eq_of_mem (h h')]

private lemma free_mix {q z : Pair E}
    (hp : L.free r F p) (hq : L.free r F q)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hs : z.site = (1-t) • p.site + t • q.site)
    (he : z.score ≤ (1-t)*p.score + t*q.score) :
    L.free r F z := by
  have hz : z.score < r.score ∨ z = r := by
    obtain ⟨a,b⟩ := ht
    rcases hp.1 with hl|ep <;> rcases hq.1 with hl'|eq
    · left; nlinarith
    · rw [eq] at he; left; nlinarith
    · rw [ep] at he; left; nlinarith
    · rw [ep,eq] at he hs
      rw [← add_smul, sub_add_cancel, one_smul] at hs
      exact (show z.score ≤ r.score by linarith).lt_or_eq.imp_right (fun heq => by
        cases z; cases r; simp_all)
  refine ⟨hz,fun G hg h => ?_⟩
  have good x (hx : x.score < r.score ∨ x=r) : Good r (insert x G) := by
    simpa [Good,hx] using hg
  refine (L.U_mix _ _ _ (good p hp.1) (good q hq.1) (good z hz) ⟨ht.1.le,ht.2.le⟩ ?_).trans ?_
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hm
    · exact ⟨p,by simp,q,by simp,hs,he⟩
    · exact ⟨w,by simp [hm],w,by simp [hm],by module,by linarith⟩
  · nlinarith [hp.2 G hg h,hq.2 G hg h,ht.1,ht.2]

variable [FiniteDimensional ℝ E]

private lemma free_of_le (hf : Good r F)
    (hle : ∀ k a, 0 ≤ a → linear p k a - linear r k a ≤ excess r F k a) :
    L.free r F p := by
  let J : Set (E × ℝ) := (fun q => (q.site,q.score)) '' (↑(insert r F) : Set (Pair E))
  let R := ({p.site} : Set E) ×ˢ Set.Ici p.score
  suffices h : ¬ Disjoint (convexHull ℝ J) R by
    obtain ⟨⟨x,b⟩,hx,hx',hb⟩ := Set.not_disjoint_iff.mp h
    have e : p.site = x := (Set.mem_singleton_iff.mp hx').symm
    have hc : convexHull ℝ J ⊆ {z | L.free r F ⟨z.1,z.2⟩} := by
      apply convexHull_min
      · rintro _ ⟨q,hq,rfl⟩
        exact L.free_mem hf hq
      · rw [convex_iff_pairwise_pos]
        intro x hx y hy _ s t hs ht hst
        obtain rfl : s = 1-t := by linarith
        exact L.free_mix hx hy ⟨ht, by linarith⟩ rfl le_rfl
    have hq := hc hx
    exact L.free_mix hq hq (t:=1/2) ⟨by norm_num,by norm_num⟩
      (by simpa [← add_smul]) (by simpa [← add_mul] using hb)

  intro hd
  have hJ : J.Finite := (Finset.finite_toSet _).image _
  obtain ⟨f,u,v,hf1,hu,hf2⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ..) (hJ.isCompact_convexHull ℝ)
    ((convex_singleton _).prod (convex_Ici _))
    (isClosed_singleton.prod isClosed_Ici) hd
  have hp := hf2 (p.site,p.score) ⟨rfl,Set.self_mem_Ici⟩
  let a := f (0,1)
  have ha : 0 ≤ a := by
    by_contra! hn
    let b := (v - f (p.site,p.score)) / a
    have hb : 0 ≤ b := div_nonneg_of_nonpos (sub_nonpos.mpr hp.le) hn.le
    have h := hf2 ((p.site,p.score) + b • ((0,1) : E × ℝ)) (by simp [hb])
    rw [map_add,map_smul,smul_eq_mul,show b * _ = _ from div_mul_cancel₀ _ hn.ne] at h
    linarith
  let k := (InnerProductSpace.toDual ℝ E).symm (f.comp (ContinuousLinearMap.inl ℝ E ℝ))
  have e (q) : linear q k a = f (q.site,q.score) := by
    rw [linear,real_inner_comm, InnerProductSpace.toDual_symm_apply]
    change f (q.site,0) + q.score • f (0,1) = _
    rw [← map_smul, ← map_add]; simp
  obtain ⟨q,hq,eq⟩ := excess_attain r F k a
  have h := hle k a ha
  rw [eq,e p,e q] at h
  linarith [hf1 (q.site,q.score) (subset_convexHull ℝ J ⟨q,hq,rfl⟩)]

lemma U_excess_mono {G : Finset (Pair E)} (hf : Good r F) (hg : Good r G)
    (hle : ∀ k a, 0 ≤ a → excess r G k a ≤ excess r F k a) :
    L.U r G ≤ L.U r F := by
  have h (p) (hp : p ∈ G) : L.free r F p :=
    L.free_of_le hf (fun k a ha => (le_excess (Finset.mem_insert_of_mem hp) ..).trans (hle k a ha))
  refine (L.U_mono (hg.union hf) Finset.subset_union_left).trans ?_
  clear hle
  induction G using Finset.induction with
  | empty => exact (by simp)
  | insert p H _ ih =>
    have hh := hg.subset (Finset.subset_insert p H)
    rw [Finset.insert_union]
    exact ((h p (by simp)).2 _ (hh.union hf) Finset.subset_union_right).trans
      (ih hh fun q hq => h q (Finset.mem_insert_of_mem hq))

end Heat


lemma excess_sweep (hr : r ∈ F) (u : Pair E) (k : E) (a : ℝ) :
    excess r (F ∪ F.image (sweep u 1)) k a =
      excess r F k a + max (linear u k a) 0 := by
  let G := F ∪ F.image (sweep u 1)
  have e p : linear (sweep u 1 p) k a = linear p k a + linear u k a := by
    simp [linear,sweep,inner_add_left]; ring
  apply le_antisymm
  · obtain ⟨p,hp,ep⟩ := excess_attain r G k a
    rw [Finset.insert_eq_of_mem (Finset.mem_union_left _ hr)] at hp
    rw [ep]
    rcases Finset.mem_union.mp hp with h | h
    · exact (le_excess (Finset.mem_insert_of_mem h) ..).trans
        (le_add_of_nonneg_right (le_max_right ..))
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      rw [e]
      have hx := le_excess (r:=r) (Finset.mem_insert_of_mem hq) k a
      linarith [le_max_left (linear u k a) 0]
  · obtain ⟨q,hq,eq⟩ := excess_attain r F k a
    rw [Finset.insert_eq_of_mem hr] at hq
    have h1 : q ∈ G := Finset.mem_union_left _ hq
    have h2 : sweep u 1 q ∈ G := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
    rw [eq,add_max,add_zero]

    refine max_le ?_ (le_excess (Finset.mem_insert_of_mem h1) ..)
    rw [sub_add_eq_add_sub, ← e]
    exact le_excess (Finset.mem_insert_of_mem h2) ..


-- === RankCircuits/Bose/Represent.lean ===



open Conjectures.Bsd.SgCapacityScreenV1.Mom OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology MeasureTheory
open scoped Classical RealInnerProductSpace NNReal CompactlySupported

private abbrev Zone (E : Type) [NormedAddCommGroup E] :=
  Metric.sphere (0:E) 1 × ℝ≥0

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {r : Pair E} {F : Finset (Pair E)}

private def cap (hf : Good r F) : Zone E →C_c ℝ where
  toFun z := excess r F z.1 z.2
  continuous_toFun := excess_continuous (by fun_prop) (by fun_prop)
  hasCompactSupport' := by
    obtain ⟨C,hC,h⟩ := hf.cone
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ.prod (isCompact_Icc (a:=(0:ℝ≥0)) (b:=(⟨C,hC.le⟩ : ℝ≥0)))) ?_
    intro z hz
    refine ⟨trivial, bot_le, ?_⟩
    by_contra! hn
    exact hz (h _ _ (by simpa using show C ≤ (z.2:ℝ) from (lt_of_not_ge hn).le))


private theorem cap_mono {G} {hf : Good r F} {hg : Good r G} (h : cap hf ≤ cap hg)
    (k : E) (a : ℝ) (ha : 0 ≤ a) :
    excess r F k a ≤ excess r G k a := by
  by_cases hk : k = 0
  · obtain ⟨C,-,hv⟩ := hf.cone
    rw [hk,hv 0 _ (by simpa)]
    exact excess_nonneg ..
  have ht : 0 < ‖k‖⁻¹ := by positivity
  have hu : ‖k‖⁻¹ • k ∈ Metric.sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul, Real.norm_of_nonneg ht.le,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
  apply le_of_mul_le_mul_left _ ht
  rw [← excess_smul _ _ _ _ ht.le, ← excess_smul _ _ _ _ ht.le]
  exact h (⟨_,hu⟩, ⟨_,mul_nonneg ht.le ha⟩)

variable {ι : Type*} {K S : Type} [Field K] (L : Heat ι E K S)

private def Heat.graph (r : Pair E) : Set ((Zone E →C_c ℝ) × ℝ) :=
  {y | ∃ (F : Finset (Pair E)), r ∈ F ∧ ∃ h : Good r F, y = (cap h,L.U r F)}

variable [PgInst]


omit [PgInst] in
private theorem Heat.graph_zero (r : Pair E) : 0 ∈ L.graph r := by
  refine ⟨insert r ∅,Finset.mem_insert_self ..,by simp [Good],Prod.ext ?_ ?_⟩
  · ext; change 0 = excess _ _ _ _
    simp [excess]
  · exact (L.U_insert _ _ |>.trans (L.U_empty _)).symm

private theorem Heat.add_hinge {y} (hy : y ∈ L.graph r) (u : Pair E) (hu : u.score < 0) :
    ∃ x ∈ L.graph r, (∀ z, x.1 z = y.1 z + max 0 (linear u z.1 z.2)) ∧
      x.2 = y.2 + L.rate u := by
  obtain ⟨F,hr,h,rfl⟩ := hy
  have hg := h.union (by simpa using h.sweep hu zero_le_one :
    Good r (F.image (sweep u 1)))
  refine ⟨_,⟨_,Finset.mem_union_left _ hr,hg,rfl⟩,fun z => ?_, L.extrusion hr h hu⟩
  rw [max_comm]
  exact excess_sweep hr u ..

private theorem Heat.hinge (r : Pair E) (u : Pair E) (hu : u.score < 0) :
    ∃ x, Extends (L.graph r) x ∧ (∀ z, x.1 z = max 0 (linear u z.1 z.2)) ∧
      x.2 = L.rate u := by
  obtain ⟨x,-,hx,hx'⟩ := L.add_hinge (L.graph_zero r) u hu
  simp only [Prod.fst_zero, Prod.snd_zero, CompactlySupportedContinuousMap.zero_apply,zero_add] at hx hx'

  refine ⟨x,?_,hx,hx'⟩
  intro y hy t ht
  obtain ⟨w,hw,e,e'⟩ := L.add_hinge hy ⟨t • u.site,t*u.score⟩ (mul_neg_of_pos_of_neg ht hu)
  suffices eq : y + t • x = w by rw [eq]; exact hw
  apply Prod.ext
  · ext z
    change y.1 z + t * x.1 z = w.1 z
    rw [hx,e, mul_max_of_nonneg _ _ ht.le,mul_zero]
    simp [linear,real_inner_smul_left,mul_add,mul_assoc]
  · change y.2 + t*x.2 = _
    rw [hx',e']
    simp only [rate,hingeCost,norm_smul, Real.norm_of_nonneg ht.le,
      ← mul_neg, mul_div_assoc]
    rw [← mul_assoc, ← mul_div_assoc t, mul_div_mul_left _ _ ht.ne']

variable [MeasurableSpace E] [BorelSpace E]

private theorem Heat.polar (hf : Good r F) :
    ∃ μ : Measure (Zone E), IsLocallyFiniteMeasure μ ∧
      (∫ z, cap hf z ∂μ) = L.U r F ∧
      ∀ u : Pair E, u.score < 0 → ∃ f : Zone E →C_c ℝ,
        (∀ z, f z = max 0 (linear u z.1 z.2)) ∧ (∫ z, f z ∂μ) = L.rate u := by
  have h : (cap hf,L.U r F) ∈ L.graph r := by
    refine ⟨_, Finset.mem_insert_self .., hf.insert, Prod.ext ?_ (L.U_insert ..).symm⟩
    ext; exact (excess_insert ..).symm

  refine (representing (L.graph_zero r) h ?_ ?_).imp ?_
  · rintro _ ⟨G,-,hg,rfl⟩ _ ⟨H,-,hh,rfl⟩ hle
    exact L.U_excess_mono hh hg (cap_mono (hf:=hg) (hg:=hh) hle)
  · intro z
    obtain ⟨x,hx,e,-⟩ := L.hinge r ⟨((z.2 : ℝ)+1) • (z.1:E),-1⟩ (by norm_num)
    refine ⟨_,hx,fun w => (e w).symm ▸ (le_max_left _ _),?_⟩
    rw [e]
    simp [linear, real_inner_smul_left]
  · rintro μ ⟨hm,hg,he⟩
    refine ⟨hm,hg,fun u hu => ?_⟩
    obtain ⟨x,hx,e,e'⟩ := L.hinge r u hu
    exact ⟨_,e,(he x hx).trans e'⟩

omit [PgInst] [InnerProductSpace ℝ E] [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
private theorem Heat.rate_tendsto (x : E) :
    Tendsto (fun a => L.rate ⟨x,a⟩) atBot (𝓝 0) := by
  by_cases hx : x = 0
  · simp [Heat.rate,hingeCost,hx]
  simp only [Heat.rate, hingeCost, neg_div, neg_neg]
  have ht := Real.tendsto_exp_atBot.comp
    ((tendsto_id.atBot_div_const L.pos).atBot_div_const (norm_pos_iff.mpr hx))
  simpa using (((ht.const_sub 1).log (by norm_num)).neg.const_mul ‖x‖)

open TopologicalSpace

omit [PgInst] in
private theorem Heat.boundary {μ : Measure (Zone E)} [IsLocallyFiniteMeasure μ]
    (h : ∀ u : Pair E, u.score < 0 → ∃ f : Zone E →C_c ℝ,
        (∀ z, f z = max 0 (linear u z.1 z.2)) ∧ (∫ z, f z ∂μ) = L.rate u) :
    ∀ᵐ z ∂μ, z.2 ≠ 0 := by
  have each (x : E) : ∀ᵐ z ∂μ, z.2 = 0 → ⟪x,(z.1:E)⟫ ≤ 0 := by
    obtain ⟨f,hf,-⟩ := h ⟨x,-1⟩ (by norm_num)
    have hm : MeasurableSet {z : Zone E | z.2 = 0} := measurableSet_eq_fun measurable_snd measurable_const
    let g := {z : Zone E | z.2 = 0}.indicator (⇑f)
    have hg : 0 ≤ g := Set.indicator_nonneg fun z _ => (hf z).symm ▸ le_max_left ..
    have hi : Integrable g μ := f.integrable.indicator hm
    have hz : (∫ z, g z ∂μ) = 0 := by
      refine le_antisymm (ge_of_tendsto (L.rate_tendsto x) ?_) (integral_nonneg hg)
      filter_upwards [eventually_lt_atBot 0] with a ha
      obtain ⟨w,hw,e⟩ := h ⟨x,a⟩ ha
      rw [← e]
      apply integral_mono hi w.integrable
      intro z
      by_cases ez : z.2 = 0 <;> simp [g,ez,hf,hw,linear]

    filter_upwards [(integral_eq_zero_iff_of_nonneg hg hi).mp hz] with z ez h0
    simpa [g,h0,hf,linear] using ez.le
  filter_upwards [ae_all_iff.mpr fun n => each (denseSeq E n)] with z hz h0
  have h1 : ∀ x : E, ⟪x,(z.1:E)⟫ ≤ 0 :=
    fun x => (denseRange_denseSeq E).induction_on x
      (isClosed_le (by fun_prop) continuous_const) (fun n => hz n h0)
  exact (not_le.mpr zero_lt_one) (show (1:ℝ) ≤ 0 by simpa using h1 z.1)


lemma Heat.represent (hf : Good r F) :
    ∃ ν : Measure E, SFinite ν ∧ (∀ᵐ k ∂ν, k ≠ 0) ∧ Integrable (gain r F) ν ∧
      (∫ k, gain r F k ∂ν) = L.U r F ∧ ∀ x a, 0 < a →
        Integrable (fun k => max 0 (⟪x,k⟫ - a)) ν ∧
        (∫ k, max 0 (⟪x,k⟫ - a) ∂ν) = L.rate ⟨x, -a⟩ := by
  obtain ⟨μ,H,hf',hh⟩ := L.polar hf
  have hb := L.boundary hh
  let coord (z : Zone E) := (z.2 : ℝ)⁻¹ • (z.1:E)
  have hm : Measurable coord := by unfold coord; fun_prop
  let ν := (μ.withDensity fun z => (z.2:ENNReal)).map coord
  have hz : ∀ᵐ k ∂ν, k ≠ 0 := by
    unfold ν
    rw [ae_map_iff (p:=fun k => k ≠ 0) hm.aemeasurable (measurableSet_singleton _).compl,
      ae_withDensity_iff (by fun_prop)]
    filter_upwards [hb] with z hz _
    unfold coord
    refine smul_ne_zero (by simpa) ?_
    rw [← norm_ne_zero_iff]
    simp
  have transfer g (hg : Continuous g) (f : Zone E →C_c ℝ) b
      (hf : (∫ z, f z ∂μ) = b)
      (he : ∀ z, z.2 ≠ 0 → (z.2:ℝ) * g (coord z) = f z) :

      Integrable g ν ∧ (∫ k, g k ∂ν) = b := by
    have hae : (fun z => z.2 • g (coord z)) =ᵐ[μ] ⇑f := hb.mono he
    unfold ν
    rw [integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable,
      integrable_withDensity_iff_integrable_smul measurable_snd,
      integral_map hm.aemeasurable hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul measurable_snd]
    exact ⟨f.integrable.congr hae.symm,(integral_congr_ae hae).trans hf⟩
  have hv := transfer _ (gain_continuous r F) _ _ hf' (fun z h => by
    rw [gain,← excess_smul _ _ _ _ (NNReal.coe_nonneg z.2)]
    unfold coord
    rw [smul_smul,mul_inv_cancel₀ (by simpa), one_smul,mul_one]
    rfl)
  refine ⟨ν,inferInstance,hz,hv.1,hv.2,fun x a ha => ?_⟩
  obtain ⟨f,hf,hf'⟩ := hh ⟨x,-a⟩ (neg_neg_of_pos ha)
  refine transfer _ (by fun_prop) _ _ hf' (fun z h => ?_)
  rw [hf,mul_max_of_nonneg _ _ (NNReal.coe_nonneg z.2),mul_zero,mul_sub]
  unfold coord
  rw [real_inner_smul_right,← mul_assoc,mul_inv_cancel₀ (by simpa),one_mul]
  simp [linear,mul_comm,sub_eq_add_neg]


-- === RankCircuits/Bose/Hinge.lean ===




open MeasureTheory Filter Complex
open scoped RealInnerProductSpace ComplexConjugate

private def φ (t : ℝ) := exp (t*I)
private def J (t : ℝ) := 1 + t*I - φ t

private theorem kernel (t : ℝ) :
    (∫ a in Set.Ioi (0:ℝ), (max 0 (t-a) : ℝ) * φ a) = J (max 0 t) := by
  rcases le_or_gt t 0 with h | h
  · rw [max_eq_left h, show J 0 = 0 by simp [J,φ]]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro a ha
    rw [max_eq_left (sub_nonpos.mpr (le_trans h (Set.mem_Ioi.mp ha).le))]
    simp

  let f (a : ℝ) := -(1 + ((t-a : ℝ):ℂ)*I) * φ a
  rw [max_eq_right h.le,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Set.Ioc 0 t ⊆ Set.Ioi 0 from Set.Ioc_subset_Ioi_self) ?_,
    ← intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f)]
  · simp [f,J,φ]
    ring
  · intro a ha
    rw [max_eq_right (sub_nonneg.mpr ((Set.uIcc_of_le h.le ▸ ha :
      a ∈ Set.Icc 0 t)).2)]
    have hl := ((((hasDerivAt_id' a).const_sub t).ofReal_comp.mul_const I).const_add 1).neg
    have he := ((hasDerivAt_id' a).ofReal_comp.mul_const I).cexp
    convert! hl.mul he using 1
    dsimp [φ]
    push_cast
    linear_combination (t-a) * exp (a*I) * I_sq
  · apply Continuous.intervalIntegrable
    unfold φ
    fun_prop
  · intro a ha
    have hl : t ≤ a := le_of_not_ge (fun h => ha.2 ⟨ha.1,h⟩)
    rw [max_eq_left (sub_nonpos.mpr hl)]; simp


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

def Transform (μ : Measure E) (f : E → ℝ → ℝ) :=
  (∀ᵐ k ∂μ, k ≠ 0) ∧ ∀ x a, 0 < a →
    Integrable (fun k => max 0 (⟪x,k⟫ - a)) μ ∧
    (∫ k, max 0 (⟪x,k⟫ - a) ∂μ) = f x a

variable [BorelSpace E]
variable {μ : Measure E} [SFinite μ] {f : E → ℝ → ℝ}

private def A (f : E → ℝ → ℝ) (x : E) :=
  ∫ a in Set.Ioi 0, f x a * φ a

private def B (f : E → ℝ → ℝ) (x : E) := A f x + conj (A f (-x))

private theorem half (h : Transform μ f)
    (x : E) (hi : IntegrableOn (f x) (Set.Ioi 0)) :
    Integrable (fun k => J (max 0 ⟪x,k⟫)) μ ∧
    (∫ k, J (max 0 ⟪x,k⟫) ∂μ) = A f x := by
  have ha := ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))
  let g a k := (max 0 (⟪x,k⟫ - a) : ℝ) * φ a
  have hig : Integrable (Function.uncurry g) ((volume.restrict (Set.Ioi 0)).prod μ) := by

    rw [integrable_prod_iff (by unfold Function.uncurry g φ; fun_prop)]
    refine ⟨ha.mono fun a ha => (h.2 x a ha).1.ofReal.mul_const (φ a), hi.integrable.congr ?_⟩
    filter_upwards [ha] with a ha
    rw [← (h.2 x a ha).2]
    simp [Function.uncurry,g,φ,abs_of_nonneg]
  simp_rw [← kernel]
  refine ⟨hig.integral_prod_right, (integral_integral_swap hig).symm.trans ?_⟩
  apply integral_congr_ae
  filter_upwards [ha] with a ha
  simp only [g,integral_mul_const, integral_complex_ofReal, (h.2 x a ha).2]

private theorem transform_J (h : Transform μ f)
    (hi : ∀ x, IntegrableOn (f x) (Set.Ioi 0)) (x : E) :
    Integrable (fun k => J ⟪x,k⟫) μ ∧
    (∫ k, J ⟪x,k⟫ ∂μ) = B f x := by
  have e k : J ⟪x,k⟫ = J (max 0 ⟪x,k⟫) + conj (J (max 0 ⟪-x,k⟫)) := by
    rw [inner_neg_left]
    rcases le_total 0 ⟪x,k⟫ with h | h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
      simp [J,φ]
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]
      simp [J,φ, ← exp_conj]

  obtain ⟨hp,ep⟩ := half h x (hi _)
  obtain ⟨hn,en⟩ := half h (-x) (hi _)
  have hz : Integrable (fun k => conj (J (max 0 ⟪-x,k⟫))) μ := conjCLE.toContinuousLinearMap.integrable_comp hn
  simp_rw [e]
  exact ⟨hp.add hz, by rw [integral_add hp hz,integral_conj,ep,en]; rfl⟩

open scoped NNReal
private def weight (t : ℝ) : ℝ≥0 := ⟨2-2*Real.cos t,by linarith [Real.cos_le_one t]⟩

private theorem weight_φ (t s : ℝ) :
    (weight t) • (φ s) = J (s+t) + J (s-t) - 2 * J s := by
  have e : (weight t : ℂ) = 2 - φ t - φ (-t) := by
    change (↑(2 - 2 * Real.cos t):ℂ) = _
    unfold φ
    rw [exp_mul_I, exp_mul_I]
    push_cast
    rw [cos_neg,sin_neg]
    ring
  rw [NNReal.smul_def, real_smul,e]
  simp only [J,φ,sub_eq_add_neg,ofReal_add,ofReal_neg,add_mul,exp_add]
  ring


private def shade (μ : Measure E) (x : E) := μ.withDensity (fun k => weight ⟪x,k⟫)

private theorem continuous_weight : Continuous weight :=
  Continuous.subtype_mk (by fun_prop) _

private theorem Transform.shade_formula (h : Transform μ f)
    (hi : ∀ x, IntegrableOn (f x) (Set.Ioi 0)) (x : E) :
    IsFiniteMeasure (shade μ x) ∧
    ∀ y, charFun (shade μ x) y = B f (y+x) + B f (y-x) - 2 * B f y := by
  have hw : Measurable fun k => weight ⟪x,k⟫ :=
    continuous_weight.measurable.comp (by fun_prop)
  have both y : Integrable (fun k => φ ⟪k,y⟫) (shade μ x) ∧
      charFun (shade μ x) y = B f (y+x) + B f (y-x) - 2 * B f y := by
    unfold shade
    rw [charFun_apply]
    change Integrable _ _ ∧ (∫ k, φ ⟪k,y⟫ ∂(μ.withDensity (fun k => weight ⟪x,k⟫))) = _
    rw [integrable_withDensity_iff_integrable_smul hw,
      integral_withDensity_eq_integral_smul hw]

    have e k : weight ⟪x,k⟫ • φ ⟪k,y⟫ =
        J ⟪y+x,k⟫ + J ⟪y-x,k⟫ - 2 * J ⟪y,k⟫ := by
      rw [show ⟪k,y⟫ = ⟪y,k⟫ by exact real_inner_comm .., weight_φ,inner_add_left,inner_sub_left]
    simp_rw [e]
    obtain ⟨hp,ep⟩ := transform_J h hi (y+x)
    obtain ⟨hn,en⟩ := transform_J h hi (y-x)
    obtain ⟨hy,ey⟩ := transform_J h hi y
    refine ⟨(hp.add hn).sub (hy.const_mul _), ?_⟩
    rw [integral_sub,integral_add hp hn,integral_const_mul,ep,en,ey]
    · exact hp.add hn
    · exact hy.const_mul _
  refine ⟨?_,fun y => (both y).2⟩
  simpa [φ,integrable_const_iff] using (both 0).1


private def lit (x : E) := {k | weight ⟪x,k⟫ ≠ 0}

omit [SFinite μ] in
private theorem restrict_lit (x : E) :
    μ.restrict (lit x) =
      (shade μ x).withDensity (fun k => (weight ⟪x,k⟫:ENNReal)⁻¹) := by
  classical
  have hm : Measurable (fun k => weight ⟪x,k⟫) :=
    continuous_weight.measurable.comp (by fun_prop)
  have hml : MeasurableSet (lit x) := (measurableSet_eq_fun hm measurable_const).compl
  have e := withDensity_indicator (μ:=μ) hml 1
  rw [withDensity_one] at e
  rw [← e, shade, ← withDensity_mul]
  · apply congrArg
    funext k
    by_cases h : weight ⟪x,k⟫ = 0
    · simp [lit,h]
    · simp [lit,h,ENNReal.mul_inv_cancel]
  · exact hm.coe_nnreal_ennreal
  · exact hm.coe_nnreal_ennreal.inv

open TopologicalSpace
variable [SecondCountableTopology E] [CompleteSpace E]


theorem Transform.unique {ν : Measure E} [SFinite ν] (h : Transform μ f)
    (hn : Transform ν f) (hi : ∀ x, IntegrableOn (f x) (Set.Ioi 0)) :
    μ = ν := by
  have eq (x : E) : shade μ x = shade ν x := by
    obtain ⟨_,e⟩ := h.shade_formula hi x
    obtain ⟨_,e'⟩ := hn.shade_formula hi x
    exact Measure.ext_of_charFun (funext fun y => by rw [e,e'])
  have cov k (hk : k ≠ (0:E)) : k ∈ ⋃ n, lit (denseSeq E n) := by
    rw [Set.mem_iUnion]
    by_contra! hc
    have hzero (x : E) : weight ⟪x,k⟫ = 0 :=
      (denseRange_denseSeq E).induction_on x
        (isClosed_eq (continuous_weight.comp (by fun_prop)) continuous_const)
        (fun n => not_not.mp (hc n))
    have hπ := hzero ((Real.pi / ‖k‖^2) • k)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (by positivity)] at hπ
    have := congrArg NNReal.toReal hπ
    change 2 - 2 * Real.cos Real.pi = 0 at this
    norm_num at this
  rw [← Measure.restrict_eq_self_of_ae_mem (h.1.mono cov),
    ← Measure.restrict_eq_self_of_ae_mem (hn.1.mono cov),
    Measure.restrict_iUnion_congr]
  intro n
  rw [restrict_lit,restrict_lit,eq]


-- === RankCircuits/Bose/Formula.lean ===


open Conjectures.Bsd.SgCapacityScreenV1.Mom OAI.NumberTheory.ExtendedRiemannHypothesis Momentum MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

section Real

open Set Real


private lemma kernel_integrable :
    IntegrableOn (fun x => -Real.log (1 - Real.exp (-x))) (Ioi 0) := by
  have pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) := by simpa
  have nn {x : ℝ} (hx : 0 < x) : 0 ≤ -Real.log (1 - Real.exp (-x)) :=
    neg_nonneg.mpr (log_nonpos (pos hx).le (sub_le_self _ (Real.exp_pos _).le))
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun x => x - Real.log x) (Ioc 0 1) :=
      ((continuous_id.intervalIntegrable _ _).sub intervalIntegral.intervalIntegrable_log').1
    refine hi.integrable.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (nn hx.1)]
    have hl : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
      have hv := mul_le_mul_of_nonneg_right (add_one_le_exp x) (Real.exp_pos (-x)).le
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hv
      linarith
    have h := log_le_log (mul_pos hx.1 (Real.exp_pos _)) hl
    rw [log_mul hx.1.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    linarith
  · refine ((integrableOn_exp_neg_Ioi 1).integrable.const_mul 2).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have h0 := zero_lt_one.trans hx

    rw [Real.norm_of_nonneg (nn h0)]
    have h2 : 2 * Real.exp (-x) ≤ 1 := by
      rw [Real.exp_neg,← div_eq_mul_inv]
      exact div_le_one_of_le₀ (by linarith [add_one_le_exp x]) (Real.exp_pos _).le
    have h3 : (1 - Real.exp (-x))⁻¹ ≤ 1 + 2*Real.exp (-x) := by
      rw [← one_div]
      exact (div_le_iff₀ (pos h0)).mpr (by nlinarith [Real.exp_pos (-x)])
    linarith [one_sub_inv_le_log_of_pos (pos h0)]

end Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} {K S : Type} [Field K]

theorem Heat.formula (L : Heat ι E K S) {r F} (hf : Good r F) :
    Integrable (gain r F) (ν E L.T) ∧
      L.U r F = (∫ k, gain r F k ∂ν E L.T) := by
  obtain ⟨μ,hμ,h0,hi,hg,hh⟩ := L.represent hf
  suffices e : μ = ν E L.T by rw [← e]; exact ⟨hi,hg.symm⟩
  have h : Transform μ (fun x a => L.rate ⟨x,-a⟩) := ⟨h0,hh⟩
  have dd (a b c : ℝ) : a / b / c = a / (b*c) := by ring
  apply h.unique

  · refine ⟨?_,fun x a ha => ⟨integrable_hinge_ν x ha L.pos,?_⟩⟩
    · have hν : ν E L.T {0} = 0 := le_antisymm
        ((ν_le_Λ _ _ _).trans_eq (Λ_singleton_zero _)) bot_le
      simpa [ae_iff,Set.ofPred_eq_eq_singleton] using hν
    · rw [integral_hinge_ν x ha L.pos]
      simp [Heat.rate, hingeCost,neg_div,dd]
  · intro x
    by_cases hx : x = 0
    · simp [Heat.rate,hingeCost,hx]
    have hj := (integrableOn_Ioi_comp_mul_left_iff
      (fun y => -Real.log (1-Real.exp (-y))) 0
      (inv_pos.mpr (mul_pos L.pos (norm_pos_iff.mpr hx)))).mpr (by
        rw [mul_zero]; exact kernel_integrable)
    simpa only [Heat.rate,hingeCost,neg_neg,neg_div,dd,inv_mul_eq_div,IntegrableOn]
      using hj.integrable.const_mul ‖x‖

theorem Air.formula (A : Air ι E K S) {t : ι → ℝ} {T : ℝ}
    (hp : 0 < T) (ht : Tendsto t A.u (𝓝 T)) {r F} (hf : Good r F) :
    Integrable (gain r F) (ν E T) ∧
      Tendsto (fun i => thermal (A.price i) (A.site i) (t i) r F) A.u
        (𝓝 (∫ k, gain r F k ∂ν E T)) :=
  let L : Heat ι E K S := ⟨A,t,T,hp,ht⟩
  ⟨(L.formula hf).1, (L.formula hf).2 ▸ L.tendsto_thermal hf⟩

def Air.const {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) (σ : E → S)
    (h : ∀ x y, p.d (σ x) (σ y) = dist x y) :
    Air Unit E K S where
  u := pure ()
  site := fun _ => σ
  av := fun _ => v
  width := fun _ => W
  price := fun _ => p
  metric := fun x y => by simpa only [h] using tendsto_const_nhds


theorem thermal_formula {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) (σ : E → S)
    (h : ∀ x y, p.d (σ x) (σ y) = dist x y)
    {r F} (hf : Good r F) {T} (hp : 0 < T) :
    Integrable (gain r F) (ν E T) ∧
      thermal p σ T r F = ∫ k, gain r F k ∂ν E T :=
  let ⟨hi,ht⟩ := (Air.const p σ h).formula hp tendsto_const_nhds hf
  ⟨hi,tendsto_nhds_unique tendsto_const_nhds ht⟩

theorem model_formula {W : Finset E → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) (h : ∀ x y, p.d x y = dist x y)
    {r F} (hf : Good r F) :
    model p r F = (↑(∫ k, gain r F k ∂ν E 1) : EReal) := by
  rw [← (thermal_formula p id h hf zero_lt_one).2,
    coe_thermal _ hf _ zero_lt_one]
  have e : billPair (id : E → E) 1 = id := by
    funext p
    simp [billPair]
  rw [e, Finset.image_id]
  rfl

omit [PgInst] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma gain_le_iff (r : Pair E) (F : Finset (Pair E)) (k : E) (s : ℝ) :
    gain r F k ≤ s ↔ 0 ≤ s ∧
      ∀ p ∈ F, ⟪p.site - r.site, k⟫ + p.score - r.score ≤ s := by
  have e (p : Pair E) : linear p k 1 - linear r k 1 =
      ⟪p.site - r.site, k⟫ + p.score - r.score := by
    rw [inner_sub_left,linear,linear]; ring
  simp [gain,excess, Finset.sup'_le_iff,e]



end Conjectures.Bsd.SgCapacityScreenV1.Bose
