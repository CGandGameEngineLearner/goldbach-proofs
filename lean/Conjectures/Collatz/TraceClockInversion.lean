import Mathlib

open Finset

namespace ClockAverage

abbrev D (N : ℕ) := Icc 1 N

variable {N : ℕ}

theorem pos (i : ↥(D N)) : 0 < i.val := (mem_Icc.mp i.property).1

def drop (d : ↥(D N)) (t : ℕ) : ↥(D N) :=
  ⟨d.val / d.val.gcd t, mem_Icc.mpr ⟨Nat.div_gcd_pos_of_pos_left t (pos d),
    (Nat.div_le_self _ _).trans (mem_Icc.mp d.property).2⟩⟩

theorem drop_dvd (d : ↥(D N)) (j t : ℕ) : (drop d t).val ∣ j ↔ d.val ∣ j * t := by
  have h := Nat.gcd_pos_of_pos_left t (pos d)
  rw [← dvd_mul_gcd_iff_dvd_mul, ← Nat.mul_dvd_mul_iff_right h]
  change d.val / d.val.gcd t * d.val.gcd t ∣ _ ↔ _
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  rfl

theorem drop_fixed (d : ↥(D N)) (t : ℕ) : drop d t = d ↔ d.val.Coprime t := by
  rw [Subtype.ext_iff, Nat.Coprime]
  change d.val / d.val.gcd t = d.val ↔ _
  rw [Nat.div_eq_self, or_iff_right (pos d).ne']

def lower (N : ℕ) : Matrix ↥(D N) ↥(D N) ℝ :=
  fun j i => if i.val ∣ j.val then 1 else 0

def upper (N : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) : Matrix ↥(D N) ↥(D N) ℝ :=
  fun i d => ∑ t ∈ S, if drop d t = i then w t * d.val else 0

theorem det_lower (N : ℕ) : (lower N).det = 1 := by
  have h : (lower N).IsLowerTriangular := by
    intro j i hji
    exact ite_eq_right (fun h => (not_le_of_gt (show j.val < i.val from hji))
      (Nat.le_of_dvd (pos j) h))
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [lower]

theorem det_upper (N : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ t ∈ S, 0 < w t) :
    (upper N S w).det ≠ 0 ↔ ∀ d ∈ D N, ∃ t ∈ S, Nat.Coprime d t := by
  have h : (upper N S w).IsUpperTriangular := by
    intro i d hdi
    refine sum_eq_zero fun t _ => ite_eq_right ?_
    intro hd
    exact (not_le_of_gt (show d.val < i.val from hdi))
      (by rw [← hd]; exact Nat.div_le_self _ _)
  rw [Matrix.det_of_isUpperTriangular h, prod_ne_zero_iff]
  constructor
  · intro hd d hm
    specialize hd ⟨d,hm⟩ (mem_univ _)
    by_contra! hn
    refine hd (sum_eq_zero fun t ht => ite_eq_right ?_)
    exact mt (drop_fixed _ _).mp (hn t ht)
  · intro hall d _
    obtain ⟨t, ht, hc⟩ := hall d.val d.property
    apply ne_of_gt
    refine sum_pos' (fun a ha => ?_) ⟨t, ht, ?_⟩
    · split
      · exact mul_nonneg (hw a ha).le (Nat.cast_nonneg _)
      exact le_rfl
    rw [ite_eq_left ((drop_fixed d t).mpr hc)]
    exact mul_pos (hw t ht) (by exact_mod_cast pos d)

theorem injective_iff (N : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ t ∈ S, 0 < w t) :
    Function.Injective (lower N * upper N S w).mulVec ↔
      ∀ d ∈ D N, ∃ t ∈ S, Nat.Coprime d t := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, Matrix.det_mul, det_lower, one_mul, det_upper _ _ _ hw]

def evalC (S : Finset ℕ) (w : ℕ → ℝ) (N : ℕ) (c : ℕ → ℝ) (j : ℕ) :=
  ∑ t ∈ S, w t * ∑ d ∈ D N, if d ∣ j*t then (d : ℝ) * c d else 0

theorem expansion (S : Finset ℕ) (w : ℕ → ℝ) (c : ℕ → ℝ) (j : ↥(D N)) :
    (lower N * upper N S w).mulVec (fun d => c d.val) j = evalC S w N c j.val := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, lower, upper, evalC, mul_sum, sum_mul]
  rw [sum_comm (s := S)]
  rw [sum_subtype (D N) (fun d => Iff.rfl : ∀ d, d ∈ D N ↔ d ∈ D N)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single (drop d t)]
  · simp only [drop_dvd, ite_true]
    split <;> ring
  · intro b _ hne
    rw [ite_eq_right (Ne.symm hne), mul_zero, zero_mul]
  · simp

theorem inversion (N : ℕ) (S : Finset ℕ) (w b : ℕ → ℝ)
    (hw : ∀ t ∈ S, 0 < w t) :
    (∀ c : ℕ → ℝ, (∀ j ∈ D N, evalC S w N c j = evalC S w N b j) →
      ∀ d ∈ D N, c d = b d) ↔ ∀ d ∈ D N, ∃ t ∈ S, Nat.Coprime d t := by
  let M := lower N * upper N S w
  let u : ↥(D N) → ℝ := fun d => b d.val
  rw [← injective_iff _ _ _ hw]
  constructor
  · intro h x y he
    let c : ℕ → ℝ := fun d => if hd : d ∈ D N then (x-y+u) ⟨d,hd⟩ else 0
    have hc : (fun d : ↥(D N) => c d.val) = x-y+u := by
      ext d
      exact dite_eq_left d.property
    have hh : M.mulVec (x-y+u) = M.mulVec u := by
      rw [Matrix.mulVec_add, Matrix.mulVec_sub, show M.mulVec x = M.mulVec y from he,
        sub_self, zero_add]
    have H := h c (by
      intro j hj
      rw [← expansion S w c (⟨j,hj⟩ : ↥(D N)), ← expansion S w b (⟨j,hj⟩ : ↥(D N)), hc]
      exact congrFun hh ⟨j,hj⟩)
    have hu : x-y+u = u := by
      rw [← hc]
      exact funext fun d => H d.val d.property
    exact sub_eq_zero.mp (add_right_cancel (hu.trans (zero_add _).symm))
  · intro hi c h d hd
    have h' : M.mulVec (fun i => c i.val) = M.mulVec (fun i => b i.val) := by
      ext i
      unfold M
      rw [expansion, expansion]
      exact h _ i.property
    exact congrFun (hi h') ⟨d,hd⟩

open Function

def invSets (F : ℕ → ℕ) (E : Finset ℕ) := E.powerset.filter fun S => S.image F = S

def cycles (F : ℕ → ℕ) (E : Finset ℕ) :=
  (invSets F E).filter fun S =>
    S.Nonempty ∧ ∀ U ∈ invSets F E, U.Nonempty → U ⊆ S → U = S

noncomputable def orbit (F : ℕ → ℕ) (x : ℕ) :=
  (range (minimalPeriod F x)).image fun i => F^[i] x

variable {F : ℕ → ℕ} {S E V : Finset ℕ} {x k : ℕ}

theorem mem_inv : S ∈ invSets F E ↔ S ⊆ E ∧ S.image F = S := by
  simp only [invSets, mem_filter, mem_powerset]

theorem mem_cyc : S ∈ cycles F E ↔ S ∈ invSets F E ∧ S.Nonempty ∧
    ∀ U ∈ invSets F E, U.Nonempty → U ⊆ S → U = S := mem_filter

theorem stay (h : S.image F = S) (hx : x ∈ S) (i : ℕ) : F^[i] x ∈ S := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [iterate_succ_apply']
    exact h ▸ mem_image_of_mem F ih

theorem periodic (h : S.image F = S) (hx : x ∈ S) : 0 < minimalPeriod F x := by
  let f : ↥S → ↥S := fun y => ⟨F y, stay h y.property 1⟩
  have hs : Surjective f := by
    intro y
    obtain ⟨u, hu, he⟩ := mem_image.mp (show y.val ∈ S.image F by rw [h]; exact y.property)
    exact ⟨⟨u, hu⟩, Subtype.ext he⟩
  have hm : Semiconj Subtype.val f F := fun _ => rfl
  obtain ⟨d, hd, hp⟩ := mem_periodicPts.mp
    ((Finite.injective_iff_surjective.mpr hs).mem_periodicPts ⟨x,hx⟩)
  apply IsPeriodicPt.minimalPeriod_pos hd
  exact ((hm.iterate_right d) ⟨x,hx⟩).symm.trans (congrArg Subtype.val hp)

theorem orbit_all (hm : 0 < minimalPeriod F x) (i : ℕ) : F^[i] x ∈ orbit F x :=
  mem_image.mpr ⟨i % minimalPeriod F x, mem_range.mpr (Nat.mod_lt _ hm),
    iterate_mod_minimalPeriod_eq⟩

theorem orbit_card (F : ℕ → ℕ) (x : ℕ) : (orbit F x).card = minimalPeriod F x := by
  unfold orbit
  rw [card_image_of_injOn, card_range]
  intro a ha b hb eq
  exact iterate_injOn_Iio_minimalPeriod (mem_range.mp ha) (mem_range.mp hb) eq

theorem orbit_cycle (hm : 0 < minimalPeriod F x) (he : orbit F x ⊆ E) :
    orbit F x ∈ cycles F E := by
  have hx : x ∈ orbit F x := orbit_all hm 0
  refine mem_cyc.mpr ⟨mem_inv.mpr ⟨he, ?_⟩, ⟨x,hx⟩, ?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      rw [← iterate_succ_apply' F]
      exact orbit_all hm _
    · intro hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      let k := i + minimalPeriod F x - 1
      refine mem_image.mpr ⟨F^[k] x, orbit_all hm k, ?_⟩
      rw [← iterate_succ_apply' F, show k.succ = i + minimalPeriod F x by dsimp [k]; omega]
      exact iterate_add_minimalPeriod_eq
  · rintro U hu ⟨y,hy⟩ hs
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (hs hy)
    have hh := (mem_inv.mp hu).2
    have hu' := stay hh hy (minimalPeriod F x - i)
    rw [← iterate_add_apply, Nat.sub_add_cancel (mem_range.mp hi).le,
      iterate_minimalPeriod] at hu'
    refine Subset.antisymm hs fun z hz => ?_
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    exact stay hh hu' j

theorem identify (hs : S ∈ cycles F E) (hx : x ∈ S) : orbit F x = S := by
  obtain ⟨hi, _, h⟩ := mem_cyc.mp hs
  obtain ⟨he, hh⟩ := mem_inv.mp hi
  have ho : orbit F x ⊆ S := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact stay hh hx i
  have hc := mem_cyc.mp (orbit_cycle (periodic hh hx) (ho.trans he))
  exact h _ hc.1 hc.2.1 ho

theorem separate (F : ℕ → ℕ) (E : Finset ℕ) :
    (↑(cycles F E) : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro S hs U hu hne
  exact disjoint_left.mpr fun _ hx hy => hne ((identify hs hx).symm.trans (identify hu hy))

open scoped Classical in
noncomputable def points (F : ℕ → ℕ) (V : Finset ℕ) (k : ℕ) :=
  V.filter fun x => F^[k] x = x ∧ ∀ i : ℕ, i < k → F^[i] x ∈ V

theorem covers (he : E ⊆ V) (hv : ∀ y ∈ V, F y ∈ V → y ∈ E) (hk : 0 < k) :
    points F V k = ((cycles F E).filter fun s => s.card ∣ k).biUnion id := by
  classical
  ext x
  rw [points, mem_filter, mem_biUnion]
  constructor
  · rintro ⟨_, h, hall⟩
    have hp : IsPeriodicPt F k x := h
    have hm := hp.minimalPeriod_pos hk
    have ho : orbit F x ⊆ V := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact hall _ (lt_of_lt_of_le (mem_range.mp hi) (hp.minimalPeriod_le hk))
    have hE : orbit F x ⊆ E := by
      intro y hy
      refine hv _ (ho hy) (ho ?_)
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      rw [← iterate_succ_apply' F]
      exact orbit_all hm _
    exact ⟨orbit F x, mem_filter.mpr ⟨orbit_cycle hm hE,
      by rw [orbit_card]; exact hp.minimalPeriod_dvd⟩, orbit_all hm 0⟩
  · rintro ⟨S, hS, hx⟩
    obtain ⟨hs, hd⟩ := mem_filter.mp hS
    obtain ⟨h₁, h₂⟩ := mem_inv.mp (mem_cyc.mp hs).1
    have hh : minimalPeriod F x ∣ k := by rwa [← orbit_card, identify hs hx]
    exact ⟨he (h₁ hx), isPeriodicPt_iff_minimalPeriod_dvd.mpr hh,
      fun i _ => he (h₁ (stay h₂ hx i))⟩

theorem trace (he : E ⊆ V) (hv : ∀ y ∈ V, F y ∈ V → y ∈ E) (hk : 0 < k) :
    (points F V k).card = ∑ S ∈ cycles F E, if S.card ∣ k then S.card else 0 := by
  rw [covers he hv hk, card_biUnion, ← sum_filter]
  · rfl
  · exact fun _ hx _ hy h => separate F E (mem_filter.mp hx).1 (mem_filter.mp hy).1 h

def count (F : ℕ → ℕ) (E : Finset ℕ) (d : ℕ) :=
  ((cycles F E).filter fun U => U.card = d).card

theorem clocks (he : E ⊆ V) (hv : ∀ y ∈ V, F y ∈ V → y ∈ E) (hk : 0 < k) :
    ((points F V k).card : ℝ) =
      ∑ d ∈ D E.card, if d ∣ k then (d : ℝ) * (count F E d : ℝ) else 0 := by
  have ht : ∀ S ∈ cycles F E, S.card ∈ D E.card := by
    intro S hs
    obtain ⟨hi, hn, _⟩ := mem_cyc.mp hs
    exact mem_Icc.mpr ⟨card_pos.mpr hn, card_le_card (mem_inv.mp hi).1⟩
  rw [trace he hv hk, ← sum_fiberwise_of_maps_to (g := Finset.card) ht, Nat.cast_sum]
  refine sum_congr rfl fun d _ => ?_
  have hu (S : Finset ℕ) (hs : S ∈ (cycles F E).filter fun U => U.card = d) :
      (if S.card ∣ k then S.card else 0) = if d ∣ k then d else 0 := by
    rw [(mem_filter.mp hs).2]
  rw [sum_congr rfl hu, sum_const, smul_eq_mul]
  split <;> simp [count, mul_comm]

theorem sampling (he : E ⊆ V) (hv : ∀ y ∈ V, F y ∈ V → y ∈ E)
    (hn : E.card = N) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ t ∈ S, 0 < t ∧ 0 < w t) :
    (∀ c : ℕ → ℝ, (∀ j ∈ D N, evalC S w N c j =
      ∑ t ∈ S, w t * ((points F V (j*t)).card : ℝ)) →
      ∀ d ∈ D N, c d = (count F E d : ℝ)) ↔
        ∀ d ∈ D N, ∃ t ∈ S, Nat.Coprime d t := by
  subst N
  have h (j) (hj : j ∈ D E.card) :
      (∑ t ∈ S, w t * ((points F V (j*t)).card : ℝ)) =
      evalC S w E.card (fun d => (count F E d : ℝ)) j := by
    have hj' : 0 < j := (mem_Icc.mp hj).1
    exact sum_congr rfl fun t ht =>
      congrArg (w t * ·) (clocks he hv (Nat.mul_pos hj' (hw t ht).1))
  rw [← inversion E.card S w (fun d => (count F E d : ℝ)) (fun t ht => (hw t ht).2)]
  apply forall_congr'
  intro c
  refine imp_congr ?_ Iff.rfl
  exact forall_congr' fun j => forall_congr' fun hj => by rw [h j hj]

theorem card_edges (n : ℕ) :
    ((Icc 3 (6*n+2)).filter (fun x : ℕ =>
      (if x % 2 = 0 then x/2 else (3*x+1)/2) ≤ 6*n+2)).card = 5*n := by
  let f : ℕ → ℕ := fun i => 4*n+3+2*i
  have hf : Function.Injective f := by
    intro i j hh
    unfold f at hh
    omega
  have hs : (range n).image f ⊆ Icc 3 (6*n+2) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    rw [mem_Icc]
    unfold f
    omega
  have h : (Icc 3 (6*n+2)).filter (fun x : ℕ =>
      (if x % 2 = 0 then x/2 else (3*x+1)/2) ≤ 6*n+2) =
      Icc 3 (6*n+2) \ (range n).image f := by
    ext x
    simp only [mem_filter, mem_Icc, mem_sdiff, mem_image, mem_range, f]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨hx, ?_⟩
      rintro ⟨i, hi, rfl⟩
      split at hy <;> omega
    · rintro ⟨hx, hy⟩
      refine ⟨hx, ?_⟩
      split
      · omega
      by_contra h'
      exact hy ⟨(x-(4*n+3))/2, by omega, by omega⟩
  rw [h, card_sdiff_of_subset hs, card_image_of_injective _ hf, card_range, Nat.card_Icc]
  omega

end ClockAverage

theorem Conjectures.Collatz.TraceClockInversion : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); let C : ℕ → Finset (Finset ℕ) := fun n => (I n).filter (fun s => s.Nonempty ∧ ∀ t ∈ I n, t.Nonempty → t ⊆ s → t = s); let q : ℕ → ℕ → ℕ := fun n d => ((V n).filter (fun x => T^[d] x = x ∧ ∀ i : ℕ, i < d → T^[i] x ∈ V n)).card; ∀ (n : ℕ) (S : Finset ℕ) (w : ℕ → ℝ), (∀ t ∈ S, 0 < t ∧ 0 < w t) →
    let D := Finset.Icc 1 (5*n)
    let b : ℕ → ℕ := fun d => ((C n).filter (fun U => U.card = d)).card
    ((∀ c : ℕ → ℝ,
      (∀ j ∈ D, (∑ t ∈ S, w t * ∑ d ∈ D, (if d ∣ j*t then (d : ℝ) * c d else 0)) =
                ∑ t ∈ S, w t * (q n (j*t) : ℝ)) →
      (∀ d ∈ D, c d = (b d : ℝ))) ↔
     (∀ d ∈ D, ∃ t ∈ S, Nat.Coprime d t)))) := by
  intro T V E I C q n S w hw D b
  have he : E n ⊆ V n := Finset.filter_subset _ _
  have hv : ∀ y ∈ V n, T y ∈ V n → y ∈ E n :=
    fun y hy h => Finset.mem_filter.mpr ⟨hy, (Finset.mem_Icc.mp h).2⟩
  have hc : (E n).card = 5*n := ClockAverage.card_edges n
  exact ClockAverage.sampling he hv hc S w hw
