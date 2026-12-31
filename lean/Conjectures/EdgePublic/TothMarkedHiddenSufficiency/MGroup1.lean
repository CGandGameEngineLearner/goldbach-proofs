import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup0

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset CyclicFourierFejer

variable {d l r m k : ℕ}

lemma gap_spec (root : Fin r → X d l) (σ : Perm (X d l)) (i : Fin r) :
    1 ≤ gap root σ i ∧ gap root σ i ≤ len d l σ (root i) ∧
    (∃ j : Fin r, d0 σ (root i) (gap root σ i) = root j) ∧
    ∀ t : ℕ, 0 < t → t < gap root σ i → ∀ j : Fin r, d0 σ (root i) t ≠ root j := by
  exact outLen_spec σ root i

lemma gap_le (root : Fin r → X d l) (σ : Perm (X d l)) (i : Fin r) :
    gap root σ i ≤ V d l :=
  (gap_spec root σ i).2.1.trans (len_spec d l σ (root i)).2.1

lemma gap_mem (root : Fin r → X d l) (σ : Perm (X d l)) (i : Fin r) :
    (gap root σ i : ℝ)/V d l ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (V_pos d l))).mpr (by exact_mod_cast gap_le root σ i)⟩

lemma residual_mem (root : Fin r → X d l) (σ : Perm (X d l)) (i : ℕ) :
    residual root σ i ∈ Set.Icc (0:ℝ) 1 := by
  unfold residual
  dsimp only
  refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (V_pos d l))).mpr (Nat.cast_le.mpr ?_)⟩
  apply Finset.sup_le
  intro j hj
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)

lemma d0_add (σ : Perm (X d l)) (x : X d l) (s t : ℕ) :
    d0 σ x (s+t) = d0 σ (d0 σ x s) t := by
  unfold d0
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma lifted_until {T : Fin k → X d l} (hT : Function.Injective T) (τ : Perm (Fin k))
    {σ : Perm (X d l)} {x : X d l} {t : ℕ}
    (h : ∀ u, u < t → d0 σ x u ∉ Set.range T) :
    d0 (σ * liftPerm T hT τ) x t = d0 σ x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [d0_add, d0_add σ x]
    rw [ih fun u hu => h u (Nat.lt_succ_of_lt hu)]
    change σ (liftPerm T hT τ (d0 σ x t)) = σ (d0 σ x t)
    rw [liftPerm_apply_not_mem hT τ (fun j hj => h t (Nat.lt_succ_self _) ⟨j,hj⟩)]

lemma safe_d {root : Fin r → X d l} {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l}
    (hT : Function.Injective T) (h : Safe root cut σ T) (τ : Perm (Fin k))
    (i : Fin r) (t : ℕ) (ht : t ≤ cut) :
    d0 (σ * liftPerm T hT τ) (root i) t = d0 σ (root i) t :=
  lifted_until hT τ fun s hs => h.1 i s (hs.le.trans ht)

lemma gap_agree {root : Fin r → X d l} {cut : ℕ} {σ σ' : Perm (X d l)}
    (i : Fin r) (h : ∀ t ≤ cut, d0 σ' (root i) t = d0 σ (root i) t)
    (hg : gap root σ i ≤ cut) :
    gap root σ' i = gap root σ i := by
  obtain ⟨ha, _, ⟨j,hj⟩, hn⟩ := gap_spec root σ i
  obtain ⟨ha', _, ⟨j',hj'⟩, hn'⟩ := gap_spec root σ' i
  rcases lt_trichotomy (gap root σ' i) (gap root σ i) with hlt | he | hgt
  · exact (hn _ ha' hlt j' ((h _ (hlt.le.trans hg)).symm.trans hj')).elim
  · exact he
  · exact (hn' _ ha hgt j ((h _ hg).trans hj)).elim

lemma safe_short {root : Fin r → X d l} {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l}
    (hT : Function.Injective T) (h : Safe root cut σ T) (τ : Perm (Fin k)) (i : Fin r) :
    gap root (σ * liftPerm T hT τ) i ≤ cut ↔ gap root σ i ≤ cut := by
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · exact (gap_agree i (fun t ht => (safe_d hT h τ i t ht).symm) hi).trans_le hi
  · exact (gap_agree i (safe_d hT h τ i) hi).trans_le hi

lemma safe_J {root : Fin r → X d l} {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l}
    (hT : Function.Injective T) (h : Safe root cut σ T) (τ : Perm (Fin k)) :
    J root cut (σ * liftPerm T hT τ) = J root cut σ := by
  funext i j
  unfold J ends
  simp only [safe_short hT h τ]
  by_cases hi : gap root σ i ≤ cut
  · rw [gap_agree i (safe_d hT h τ i) hi, safe_d hT h τ i _ hi]
    congr 1
  · simp [hi]

lemma safe_event {root : Fin r → X d l} {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l}
    (hT : Function.Injective T) (h : Safe root cut σ T) (a b : Fin m → Fin r) (τ : Perm (Fin k)) :
    event root cut a b (σ * liftPerm T hT τ) ↔ event root cut a b σ := by
  unfold event
  simp only [safe_J hT h τ, ← not_le, safe_short hT h τ]

lemma seg_sqrt (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) (j : Fin k) :
    segWeight σ T hT j ≤ Real.sqrt (∑ i : Fin k, (segWeight σ T hT i)^2) :=
  (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
    (Real.sqrt_le_sqrt (single_le_sum (f := fun i => (segWeight σ T hT i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j))))

lemma gap_no_cut {root : Fin r → X d l} (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (i : Fin r)
    (h : ∀ t : ℕ, t < gap root σ i → d0 σ (root i) t ∉ Set.range T) :
    (gap root σ i : ℝ) / V d l ≤
       maxUncut σ T + Real.sqrt (∑ j : Fin k, (segWeight σ T hT j)^2) := by
  by_cases hx : ∃ j, T j ∈ cycleFinset σ (root i)
  · have hmem : root i ∈ (univ : Finset (Fin k)).biUnion (inArc σ T hT) := by
      rw [biUnion_inArc_eq]
      exact mem_filter.mpr ⟨mem_univ _, hx⟩
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hmem
    obtain ⟨u,hu,hu'⟩ := mem_image.mp hj
    have hle := (mem_Icc.mp hu).2
    have hw : d0 σ (root i) (inLen σ T hT j - u) = T j := by
      rw [← hu']
      change d0 σ (d0 σ _ u) _ = _
      rw [← d0_add, Nat.add_sub_of_le hle]
      exact iterate_inLen_eq σ T hT j
    have hlen : gap root σ i ≤ inLen σ T hT j := by
      by_contra! he
      exact h _ (lt_of_le_of_lt (Nat.sub_le _ _) he) ⟨j,hw.symm⟩
    have hg : (gap root σ i : ℝ) / V d l ≤ segWeight σ T hT j :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
    exact hg.trans ((seg_sqrt σ T hT j).trans
      (le_add_of_nonneg_left (by unfold maxUncut; positivity)))
  · refine le_add_of_le_of_nonneg ?_ (Real.sqrt_nonneg _)
    unfold maxUncut
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    exact (gap_spec root σ i).2.1.trans (le_sup (f := len d l σ) (mem_filter.mpr
      ⟨mem_univ _, fun j hj => hx ⟨j,hj⟩⟩))

end
end Mark783

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset CyclicFourierFejer

variable {d l r m k : ℕ}

variable {root : Fin r → X d l} {σ : Perm (X d l)} {T : Fin k → X d l}
  {hT : Function.Injective T} {cut : ℕ}

def point (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (j : Fin k) (t : ℕ) : X d l :=
  d0 σ (T ((segPerm σ T hT)⁻¹ j)) t

lemma point_last (j : Fin k) :
    point σ T hT j (inLen σ T hT j) = T j := iterate_inLen_eq σ T hT j

lemma point_step (j : Fin k) (t u : ℕ) :
    d0 σ (point σ T hT j t) u = point σ T hT j (t+u) :=
  (d0_add σ _ t u).symm

lemma point_not_cut (j : Fin k) (s : ℕ) (hs : 0 < s) (h : s < inLen σ T hT j) :
    point σ T hT j s ∉ Set.range T := by
  rintro ⟨i,hi⟩
  exact (outLen_spec σ T ((segPerm σ T hT)⁻¹ j)).2.2.2 s hs h i hi.symm

lemma point_mem {j : Fin k} {s : ℕ} (hs : 0 < s) (h : s ≤ inLen σ T hT j) :
    point σ T hT j s ∈ inArc σ T hT j := mem_image.mpr ⟨s, mem_Icc.mpr ⟨hs,h⟩, rfl⟩

def Marked (root : Fin r → X d l) (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (j : Fin k) := ∃ i, root i ∈ inArc σ T hT j

def positions (root : Fin r → X d l) (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (j : Fin k) :=
  (Icc 1 (inLen σ T hT j)).filter (fun t => ∃ i, point σ T hT j t = root i)

lemma pos_ne {j : Fin k} (hj : Marked root σ T hT j) :
    (positions root σ T hT j).Nonempty := by
  obtain ⟨i,hi⟩ := hj
  obtain ⟨s,hs,hs'⟩ := mem_image.mp hi
  exact ⟨s,mem_filter.mpr ⟨hs,i,hs'⟩⟩

lemma safe_zero (h : Safe root cut σ T) (i : Fin r) : root i ∉ Set.range T :=
  h.1 i 0 (Nat.zero_le _)

lemma point_diff (h : Safe root cut σ T) {j : Fin k} {i : Fin r} {s : ℕ}
    (hs : s ≤ inLen σ T hT j) (hi : point σ T hT j s = root i) :
    cut < inLen σ T hT j - s := by
  by_contra! hw
  apply h.1 i _ hw
  refine ⟨j, ?_⟩
  rw [← hi, point_step, Nat.add_sub_of_le hs, point_last]

lemma point_to_end {j : Fin k} {s : ℕ} (hs : s ≤ inLen σ T hT j) :
    d0 σ (point σ T hT j s) (inLen σ T hT j - s) = T j := by
  rw [point_step, Nat.add_sub_of_le hs, point_last]

lemma long_mem (hT : Function.Injective T) (h : Safe root cut σ T) {i : Fin r}
    (hi : cut < gap root σ i) : ∃ j, root i ∈ inArc σ T hT j := by
  obtain ⟨t,_,j,hj⟩ := h.2 i hi
  have hz : T j ∈ cycleFinset σ (root i) :=
    (mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨t,hj.symm⟩
  have hmem : root i ∈ (univ : Finset (Fin k)).biUnion (inArc σ T hT) := by
    rw [biUnion_inArc_eq]
    exact mem_filter.mpr ⟨mem_univ _, j, hz⟩
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hmem
  exact ⟨x,hx⟩

lemma long_last (h : Safe root cut σ T) {i : Fin r} {j : Fin k} {s : ℕ}
    (hi : cut < gap root σ i) (hs : 0 < s) (hu : s ≤ inLen σ T hT j)
    (hp : point σ T hT j s = root i) :
    inLen σ T hT j - s < gap root σ i := by
  obtain ⟨t,ht,hh⟩ := h.2 i hi
  by_contra! hw
  rw [← hp,point_step] at hh
  exact point_not_cut j (s+t) (by omega) (by omega) hh

lemma last_long (h : Safe root cut σ T) {i : Fin r} {j : Fin k} {s : ℕ}
    (hs : 0 < s) (hu : s ≤ inLen σ T hT j)
    (hp : point σ T hT j s = root i)
    (hmax : ∀ t ∈ positions root σ T hT j, t ≤ s) :
    cut < gap root σ i := by
  have hw := point_diff h hu hp
  obtain ⟨ht,_,⟨a,ha⟩,_⟩ := gap_spec root σ i
  by_contra! hg
  rw [← hp,point_step] at ha
  have ht' := hmax _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,a,ha⟩)
  omega

lemma long_unique (hroot : Function.Injective root) (h : Safe root cut σ T)
    {i i' : Fin r} {j : Fin k} (hi : cut < gap root σ i) (hi' : cut < gap root σ i')
    (ha : root i ∈ inArc σ T hT j) (hb : root i' ∈ inArc σ T hT j) :
    i = i' := by
  obtain ⟨s,hs,he⟩ := mem_image.mp ha
  obtain ⟨s',hs',he'⟩ := mem_image.mp hb
  change point σ T hT j s = root i at he
  change point σ T hT j s' = root i' at he'
  obtain ⟨hs,hu⟩ := mem_Icc.mp hs
  obtain ⟨hs',hu'⟩ := mem_Icc.mp hs'
  have hw := long_last h hi hs hu he
  have hw' := long_last h hi' hs' hu' he'
  rcases lt_trichotomy s s' with hh | hh | hh
  · apply False.elim
    apply (gap_spec root σ i).2.2.2 (s'-s) (by omega) (by omega) i'
    rw [← he,point_step,Nat.add_sub_of_le hh.le,he']
  · exact hroot (he.symm.trans ((congrArg _ hh).trans he'))
  · apply False.elim
    apply (gap_spec root σ i').2.2.2 (s-s') (by omega) (by omega) i
    rw [← he',point_step,Nat.add_sub_of_le hh.le,he]

lemma first_long (h : Safe root cut σ T) {i : Fin r} {j : Fin k} {s : ℕ}
    (hs : 0 < s) (hu : s ≤ inLen σ T hT j)
    (hp : point σ T hT j s = root i)
    (hmin : ∀ t ∈ positions root σ T hT j, s ≤ t) :
    ∀ a : Fin r, J root cut σ a i = 0 := by
  intro a
  unfold J
  apply ite_eq_right
  rintro ⟨hle,he⟩
  unfold ends at he
  have hg := (gap_spec root σ a).1
  by_cases hcmp : gap root σ a < s
  · have hw : point σ T hT j (s - gap root σ a) = root a := by
      apply σ.injective.iterate (gap root σ a)
      change d0 σ _ _ = d0 σ _ _
      rw [point_step,Nat.sub_add_cancel hcmp.le,hp,he]
    have ht := hmin _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,a,hw⟩)
    omega
  · have hw : d0 σ (root a) (gap root σ a - s) = T ((segPerm σ T hT)⁻¹ j) := by
      apply σ.injective.iterate s
      change d0 σ (d0 σ (root a) _) s = point σ T hT j s
      rw [← d0_add,Nat.sub_add_cancel (le_of_not_gt hcmp),he,hp]
    exact h.1 a _ (by omega : gap root σ a - s ≤ cut) ⟨_, hw.symm⟩

end
end Mark783

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset CyclicFourierFejer

variable {d l r m k : ℕ}

variable {root : Fin r → X d l} {σ : Perm (X d l)} {T : Fin k → X d l}
  {hT : Function.Injective T} {cut : ℕ} {a b : Fin m → Fin r}

def FirstIn (root : Fin r → X d l) (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (j : Fin k) (i : Fin r) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ s ≤ inLen σ T hT j ∧ point σ T hT j s = root i ∧
    ∀ t ∈ positions root σ T hT j, s ≤ t

lemma first_mem {i : Fin r} {j : Fin k} (hi : FirstIn root σ T hT j i) :
    root i ∈ inArc σ T hT j := by
  obtain ⟨s,hs,hu,hx,_⟩ := hi
  rw [← hx]
  exact point_mem hs hu

lemma first_exists (h : Safe root cut σ T) (he : event root cut a b σ)
    {j : Fin k} (hj : Marked root σ T hT j) :
    ∃ i : Fin m, FirstIn root σ T hT j (b i) := by
  let A := positions root σ T hT j
  have hA : A.Nonempty := pos_ne hj
  let s := A.min' hA
  obtain ⟨hs,i,hi⟩ := mem_filter.mp (A.min'_mem hA)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hs
  have hm : ∀ t ∈ A, s ≤ t := fun t ht => A.min'_le t ht
  obtain ⟨v,hv⟩ := (he.2 i).mp (first_long h hl hu hi hm)
  exact ⟨v,s,hl,hu,hi.trans (congrArg root hv.symm),hm⟩

lemma last_exists (h : Safe root cut σ T) (he : event root cut a b σ)
    {j : Fin k} (hj : Marked root σ T hT j) :
    ∃ i : Fin m, root (a i) ∈ inArc σ T hT j := by
  let A := positions root σ T hT j
  have hA : A.Nonempty := pos_ne hj
  let s := A.max' hA
  obtain ⟨hs,i,hi⟩ := mem_filter.mp (A.max'_mem hA)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hs
  have hm : ∀ t ∈ A, t ≤ s := fun t ht => A.le_max' t ht
  obtain ⟨v,hv⟩ := (he.1 i).mp (last_long h hl hu hi hm)
  refine ⟨v, ?_⟩
  rw [hv, ← hi]
  exact point_mem hl hu

lemma port_eq {i : Fin r} {j z : Fin k} (hj : root i ∈ inArc σ T hT j)
    (hz : root i ∈ inArc σ T hT z) : j = z :=
  by_contra fun h => disjoint_left.mp (inArc_disjoint σ T hT h) hj hz

lemma ports (hroot : Function.Injective root) (ha : Function.Injective a)
    (hT : Function.Injective T) (h : Safe root cut σ T) (he : event root cut a b σ) :
    ∃ (start stop : Fin m → Fin k) (_ : Function.Injective start) (_ : Function.Injective stop)
      (_ : Set.range start = Set.range stop),
      (∀ j, j ∈ Set.range start ↔ Marked root σ T hT j) ∧
      (∀ i, root (a i) ∈ inArc σ T hT (start i)) ∧
      (∀ i, FirstIn root σ T hT (stop i) (b i)) := by
  have hl (i : Fin m) : cut < gap root σ (a i) := (he.1 _).mpr ⟨i,rfl⟩
  choose start hs using fun i : Fin m => long_mem hT h (hl i)
  have hsi : Function.Injective start := by
    intro i j hij
    apply ha
    apply long_unique hroot h (hl i) (hl j) (hs i)
    rw [hij]
    exact hs j
  have hmark (j) : j ∈ Set.range start ↔ Marked root σ T hT j := by
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨a i,hs i⟩
    · intro hj
      obtain ⟨i,hi⟩ := last_exists h he hj
      exact ⟨i,port_eq (hs i) hi⟩
  choose f hf using fun i : Fin m => first_exists h he ((hmark _).mp ⟨i,rfl⟩)
  have hfi : Function.Injective f := by
    intro i j hij
    apply hsi
    apply port_eq (first_mem (hf i))
    rw [hij]
    exact first_mem (hf j)
  let g := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  let stop := start ∘ g.symm
  have hr : Set.range start = Set.range stop := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨g i,congrArg start (g.symm_apply_apply i)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨g.symm i,rfl⟩
  refine ⟨start,stop,hsi,hsi.comp g.symm.injective,hr,hmark,hs,?_⟩
  intro i
  have heq : f (g.symm i) = i := g.apply_symm_apply i
  have hx := hf (g.symm i)
  rw [heq] at hx
  exact hx

end
end Mark783

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset CyclicFourierFejer

variable {d l r m k : ℕ}

variable {root : Fin r → X d l} {σ : Perm (X d l)} {T : Fin k → X d l}
  {hT : Function.Injective T} {cut : ℕ} {π : Perm (Fin k)}

def rejoin (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (π : Perm (Fin k)) := σ * liftPerm T hT ((segPerm σ T hT)⁻¹ * π)

lemma lift_point (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (π : Perm (Fin k)) (j : Fin k) {t : ℕ} (ht : 1 ≤ t) (hu : t ≤ inLen σ T hT (π j)) :
    d0 (rejoin σ T hT π) (T j) t = point σ T hT (π j) t := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      change σ (liftPerm T hT ((segPerm σ T hT)⁻¹ * π) (T j)) =
        σ (T ((segPerm σ T hT)⁻¹ (π j)))
      rw [liftPerm_apply_mem]
      rfl
    | succ t =>
      rw [d0_add, ih (by omega) (by omega), ← point_step (π j) (t+1) 1]
      change σ (liftPerm T hT ((segPerm σ T hT)⁻¹ * π) _) = σ _
      rw [liftPerm_apply_not_mem hT _ (fun i hi =>
        point_not_cut (hT:=hT) (σ:=σ) (π j) (t+1) (by omega) (by omega) ⟨i,hi⟩)]

def Clear (root : Fin r → X d l) (σ : Perm (X d l))
    (x y : X d l) (s : ℕ) : Prop :=
  d0 σ x s = y ∧ ∀ t, 0 < t → t ≤ s → ∀ i, d0 σ x t ≠ root i

lemma Clear.comp {x y z : X d l} {s t : ℕ}
    (h : Clear root σ x y s) (g : Clear root σ y z t) : Clear root σ x z (s+t) := by
  constructor
  · rw [d0_add,h.1,g.1]
  intro u hu hu' i
  by_cases hh : u ≤ s
  · exact h.2 u hu hh i
  · rw [show u = s + (u-s) by omega, d0_add, h.1]
    exact g.2 _ (by omega) (by omega) i

lemma Clear.gap_eq {i j : Fin r} {y : X d l} {s t : ℕ}
    (h : Clear root σ (root i) y s) (ht : 1 ≤ t)
    (hy : d0 σ y t = root j)
    (hz : ∀ v, 0 < v → v < t → ∀ a, d0 σ y v ≠ root a) :
    gap root σ i = s + t ∧ ends root σ i j := by
  have he : d0 σ (root i) (s+t) = root j := by rw [d0_add,h.1,hy]
  have ha : ∀ w, 0 < w → w < s+t → ∀ a, d0 σ (root i) w ≠ root a := by
    intro w hw hw' a
    by_cases hh : w ≤ s
    · exact h.2 w hw hh a
    · rw [show w = s+(w-s) by omega,d0_add,h.1]
      exact hz _ (by omega) (by omega) a
  have hgap : gap root σ i = s+t := by
    obtain ⟨hp,_,⟨v,hv⟩,hn⟩ := gap_spec root σ i
    rcases lt_trichotomy (gap root σ i) (s+t) with hs|hs|hs
    · exact (ha _ hp hs v hv).elim
    · exact hs
    · exact (hn _ (by omega) hs j he).elim
  exact ⟨hgap, (congrArg (d0 σ (root i)) hgap).trans he⟩

lemma clear_first (h : Safe root cut σ T) {i : Fin r} {j : Fin k}
    (hi : cut < gap root σ i) (hx : root i ∈ inArc σ T hT j)
    (π : Perm (Fin k)) :
    ∃ t : ℕ, t ≤ inLen σ T hT j ∧ Clear root (rejoin σ T hT π) (root i) (T j) t := by
  obtain ⟨s,hs,hx⟩ := mem_image.mp hx
  obtain ⟨hs,hu⟩ := mem_Icc.mp hs
  change point σ T hT j s = root i at hx
  let t := inLen σ T hT j - s
  have ht : t < gap root σ i := long_last h hi hs hu hx
  have hd (u : ℕ) (hup : u ≤ t) : d0 (rejoin σ T hT π) (root i) u = d0 σ (root i) u := by
    apply lifted_until
    intro v hv
    rw [← hx,point_step]
    exact point_not_cut _ _ (by omega) (by unfold t at hup; omega)
  refine ⟨t,Nat.sub_le _ _,?_,?_⟩
  · rw [hd _ le_rfl, ← hx]
    exact point_to_end hu
  · intro u hp hv
    rw [hd _ hv]
    exact (gap_spec root σ i).2.2.2 _ hp (lt_of_le_of_lt hv ht)

lemma clear_last {i a : Fin r} {j : Fin k} {s : ℕ}
    (hh : Clear root (rejoin σ T hT π) (root i) (T j) s)
    (hf : FirstIn root σ T hT (π j) a) :
    ∃ t : ℕ, t ≤ inLen σ T hT (π j) ∧
      gap root (rejoin σ T hT π) i = s+t ∧ ends root (rejoin σ T hT π) i a := by
  obtain ⟨t,ht,hu,hx,hm⟩ := hf
  refine ⟨t,hu,hh.gap_eq ht ((lift_point σ T hT π j ht hu).trans hx) ?_⟩
  intro v hv hv' x he
  rw [lift_point σ T hT π j hv (hv'.le.trans hu)] at he
  exact (not_le_of_gt hv') (hm v (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hv,hv'.le.trans hu⟩,x,he⟩))

lemma clear_arc {j : Fin k} (hj : ¬ Marked root σ T hT (π j)) :
    Clear root (rejoin σ T hT π) (T j) (T (π j)) (inLen σ T hT (π j)) := by
  refine ⟨(lift_point σ T hT π j (inLen_pos σ T hT _) le_rfl).trans (point_last _),?_⟩
  intro t ht hu i hi
  rw [lift_point σ T hT π j ht hu] at hi
  exact hj ⟨i, hi ▸ point_mem ht hu⟩

lemma clear_chain {n : ℕ} (a : Fin n → Fin k) (x : Fin k)
    (ha : ∀ i, (π : Fin k → Fin k)^[i.val+1] x = a i)
    (hn : ∀ i, ¬ Marked root σ T hT (a i)) :
    Clear root (rejoin σ T hT π) (T x) (T ((π : Fin k → Fin k)^[n] x))
      (∑ i, inLen σ T hT (a i)) := by
  induction n generalizing x with
  | zero =>
    rw [Fintype.sum_empty]
    exact ⟨rfl,by intros; omega⟩
  | succ n ih =>
    have h0 : π x = a 0 := ha 0
    rw [Fin.sum_univ_succ, ← h0, Function.iterate_succ_apply]
    refine (clear_arc (j:=x) (π:=π) (by rw [h0]; exact hn 0)).comp ?_
    apply ih (fun i => a i.succ) (π x) _ (fun i => hn i.succ)
    intro i
    rw [← Function.iterate_succ_apply]
    exact ha i.succ

end
end Mark783
