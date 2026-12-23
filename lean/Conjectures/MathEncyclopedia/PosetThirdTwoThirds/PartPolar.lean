import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartWords
import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartAFFacetConnectivity

/- Minkowski -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open MeasureTheory Set Function AFEquality
open scoped Classical Pointwise NNReal

noncomputable section
namespace RankSection.Deletion

variable {α ι : Type} (D : Deletion α ι) (R : α → α → Prop)

theorem zero_space (u t : ℝ) (h : u + t = 0) {v : ι → ℝ}
    (hv : v ∈ D.slice R u t) : v = 0 := by
  ext i
  have hb := hv.1 (D.label i)
  rw [D.at_label,h] at hb
  exact le_antisymm hb.2 hb.1

theorem scale_member {u t r : ℝ} (hr : 0 ≤ r) {v : ι → ℝ}
    (hv : v ∈ D.slice R u t) : r • v ∈ D.slice R (r*u) (r*t) := by
  constructor
  · intro a
    rw [D.fill_smul, Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact ⟨mul_nonneg hr (hv.1 a).1,mul_le_mul_of_nonneg_left (hv.1 a).2 hr⟩
  · intro a b hab
    rw [D.fill_smul]
    exact mul_le_mul_of_nonneg_left (hv.2 a b hab) hr

theorem scale {u t r : ℝ} (hr : 0 ≤ r) (hne : (D.slice R u t).Nonempty) :
    r • D.slice R u t = D.slice R (r*u) (r*t) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact D.scale_member R hr hv
  intro v hv
  rcases hr.eq_or_lt with e|l
  · obtain ⟨w,hw⟩ := hne
    exact ⟨w,hw,by rw [D.zero_space R _ _ (by rw [← e]; ring) hv,← e];exact zero_smul ℝ w⟩
  · refine ⟨r⁻¹ • v, ?_,smul_inv_smul₀ l.ne' v⟩
    simpa only [← mul_assoc, inv_mul_cancel₀ l.ne', one_mul] using
      D.scale_member R (inv_nonneg.mpr hr) hv

theorem split (u t : ℝ) (_hu : 0 ≤ u) (ht : 0 ≤ t) :
    D.slice R u 0 + D.slice R 0 t = D.slice R u t := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,w,hw,rfl⟩
    have eq : D.fill t (v+w) = D.fill 0 v + D.fill t w := by
      simpa only [zero_add] using D.fill_add 0 t v w
    constructor
    · intro a
      rw [eq,Pi.add_apply]
      exact ⟨add_nonneg (hv.1 _).1 (hw.1 _).1,
        by simpa only [zero_add,add_zero] using add_le_add (hv.1 a).2 (hw.1 a).2⟩
    · intro a b hab
      rw [eq]
      exact add_le_add (hv.2 _ _ hab) (hw.2 _ _ hab)
  intro v hv
  let w := D.fill t v
  let z := v (D.idx D.x)
  let inner : α → ℝ := fun i => min t (max 0 (w i - z))
  let outer : α → ℝ := fun i => w i - inner i
  have h1 : w D.x = z := D.at_x t v
  have h2 : w D.y = z + t := D.at_y t v
  have h3 : inner D.x = 0 := by simp [inner,h1,min_eq_right ht]
  have h4 : inner D.y = t := by simp [inner,h2,max_eq_right ht]
  have h5 : outer D.y = outer D.x + 0 := by
    simp [outer,h2,h1,h4,h3]
  have h6 : inner D.y = inner D.x + t := by rw [h4,h3,zero_add]
  have hz : 0 ≤ z ∧ z ≤ u := by
    have h0 : 0 ≤ w D.x := (hv.1 _).1
    have hy : w D.y ≤ u+t := (hv.1 _).2
    rw [h1] at h0
    rw [h2] at hy
    exact ⟨h0,le_of_add_le_add_right hy⟩
  refine ⟨outer ∘ D.label,?_,inner ∘ D.label,?_,?_⟩
  · constructor
    · intro a
      rw [D.restore h5]
      have hh : 0 ≤ w a ∧ w a ≤ u+t := hv.1 _
      unfold outer inner
      simp only [min_def,max_def]
      split_ifs <;> constructor <;> linarith
    · intro a b hab
      rw [D.restore h5]
      have hh : w a ≤ w b := hv.2 a b hab
      unfold outer inner
      simp only [min_def,max_def]
      grind
  · constructor
    · intro a
      rw [D.restore h6,zero_add]
      exact ⟨le_min ht (le_max_left _ _), min_le_left _ _⟩
    · intro a b hab
      rw [D.restore h6]
      exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right (hv.2 a b hab) z))
  · ext i
    simp only [Pi.add_apply,comp_apply,outer,sub_add_cancel,w,D.at_label]

theorem base_zero : (D.slice R 1 0).Nonempty := by
  refine ⟨0,?_⟩
  have h (a : α) : D.fill 0 0 a = 0 := by simp [fill]
  exact ⟨fun i => by simp [h], fun i j _ => by simp [h]⟩

theorem base_one {p : α → ℕ} (hp : ∀ a b, R a b → p a < p b) (h : p D.x < p D.y) :
    (D.slice R 0 1).Nonempty := by
  let a : α → ℝ := fun i => if p i < p D.y then 0 else 1
  have he : a D.y = a D.x + 1 := by simp [a,h]
  refine ⟨a ∘ D.label, fun i => ?_, fun i j h' => ?_⟩
  · rw [D.restore he]; unfold a; split <;> norm_num
  · rw [D.restore he]; have := hp i j h'; unfold a; grind

variable {n : ℕ}

def poly (D : Deletion α (Fin n)) (u t : ℝ) (h : (D.slice R u t).Nonempty) : Body n where
  carrier := WithLp.ofLp ⁻¹' D.slice R u t
  convex' := by
    intro v hv w hw a b ha hb he
    exact D.slice_convex R u t hv hw ha hb he
  isCompact' := by
    have hh : (WithLp.ofLp ⁻¹' D.slice R u t : Set (Space n)) =
        WithLp.toLp 2 '' D.slice R u t := by
      ext v
      exact ⟨fun hv => ⟨v.ofLp,hv,rfl⟩,by rintro ⟨z,hz,rfl⟩;exact hz⟩
    rw [hh]
    exact (D.slice_compact R u t).image (PiLp.continuous_toLp _ _)
  nonempty' := by
    obtain ⟨w, hw⟩ := h
    exact ⟨WithLp.toLp 2 w, hw⟩


variable (D' : Deletion α (Fin n))

theorem poly_mem {u t : ℝ} {hn : (D'.slice R u t).Nonempty}
    {z : Space n} {c : ℝ≥0} :
    z ∈ c • D'.poly R u t hn ↔ z.ofLp ∈ D'.slice R (c*u) (c*t) := by
  erw [← D'.scale R (r := (c : ℝ)) c.coe_nonneg hn]
  change z ∈ c • ((D'.poly R u t hn) : Set (Space n)) ↔ _
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w.ofLp,hw,rfl⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨WithLp.toLp 2 w,hw,congrArg (WithLp.toLp 2) h⟩

theorem poly_volume (u t : ℕ) (hn : (D'.slice R 0 1).Nonempty) :
    bodyVolume (u • D'.poly R 1 0 (D'.base_zero R) + t • D'.poly R 0 1 hn) =
       volume.real (D'.slice R u t) := by
  let K := D'.poly R 1 0 (D'.base_zero R)
  let L := D'.poly R 0 1 hn
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hm : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have he : (↑(u • K + t • L) : Set (Space n)) = e ⁻¹' D'.slice R u t := by
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0 u K,← Nat.cast_smul_eq_nsmul ℝ≥0 t L,ConvexBody.coe_add,
      ← D'.split R u t (by positivity) (by positivity)]
    have a (v : Space n) : v ∈ (u : ℝ≥0) • K ↔ v.ofLp ∈ D'.slice R u 0 := by
      simpa only [NNReal.coe_natCast, mul_one, mul_zero] using
        D'.poly_mem R (hn := D'.base_zero R) (z := v) (c := u)
    have b (v : Space n) : v ∈ (t : ℝ≥0) • L ↔ v.ofLp ∈ D'.slice R 0 t := by
      simpa only [NNReal.coe_natCast, mul_one, mul_zero] using
        D'.poly_mem R (hn := hn) (z := v) (c := t)
    ext v
    constructor
    · rintro ⟨z,hz,w,hw,rfl⟩
      exact ⟨z.ofLp,(a z).mp hz,w.ofLp,(b w).mp hw,rfl⟩
    · rintro ⟨z,hz,w,hw,heq⟩
      exact ⟨WithLp.toLp 2 z,(a _).mpr hz,WithLp.toLp 2 w,(b _).mpr hw,congrArg (WithLp.toLp 2) heq⟩
  change volume.real (↑(u • K + t • L) : Set (Space n)) = _
  rw [he,measureReal_def,hm.measure_preimage_equiv,measureReal_def]

end RankSection.Deletion
end
end

/- Polar -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open AFEquality Function
open scoped Classical

noncomputable section
namespace RankSection

private def term (a k : ℕ) (x : ℝ) :=
  ((fwdDiff (1 : ℝ))^[k] (fun z : ℝ => z ^ a / a.factorial)) x

private theorem term_next (a k : ℕ) (x : ℝ) :
    term a (k+1) x = term a k (x+1) - term a k x := by
  rw [term,iterate_succ_apply']
  rfl

private theorem term_norm (a k : ℕ) (x : ℝ) (le : a ≤ k) :
    term a k x = if a = k then 1 else 0 := by
  have he : (fun z : ℝ => z ^ a / a.factorial) =
      ((a.factorial : ℝ)⁻¹ • (fun z : ℝ => z ^ a)) := by
    funext z
    rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [term,he,fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
  rcases le.eq_or_lt with rfl|lt
  · rw [fwdDiff_iter_eq_factorial, ite_eq_left rfl]
    simp [Nat.factorial_ne_zero]
  · simp [fwdDiff_iter_pow_eq_zero_of_lt lt,lt.ne]

variable {d : ℕ} (K L : Body d) {δ : Type} (I : Finset δ) (a b : δ → ℕ)

private theorem expansion
    (vol : ∀ u t : ℕ, bodyVolume (u • K + t • L) = ∑ i ∈ I,
      ((t : ℝ) ^ b i / (b i).factorial) * ((u : ℝ) ^ a i / (a i).factorial))
    (r s u t : ℕ) :
    volumeDifferences (List.replicate r K ++ List.replicate s L) (u • K + t • L) =
      ∑ i ∈ I, term (b i) s t * term (a i) r u := by
  induction r generalizing u with
  | zero =>
    simp only [List.replicate_zero,List.nil_append]
    induction s generalizing t with
    | zero => exact vol u t
    | succ s ih =>
      rw [List.replicate_succ]
      change volumeDifferences (List.replicate s L) (u • K + t • L + L) -
        volumeDifferences (List.replicate s L) (u • K + t • L) = _
      rw [add_assoc, ← succ_nsmul,ih,ih,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_succ,term_next,sub_mul]
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append]
    change volumeDifferences (List.replicate r K ++ _) (u • K + t • L + K) -
        volumeDifferences (List.replicate r K ++ _) (u • K + t • L) = _
    rw [add_right_comm,← succ_nsmul,ih,ih,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_succ,term_next,mul_sub]

def pol (r s : ℕ) := volumeDifferences (List.replicate r K ++ List.replicate s L) 0

theorem pol_counts
    (vol : ∀ u t : ℕ, bodyVolume (u • K + t • L) = ∑ i ∈ I,
      ((t : ℝ) ^ b i / (b i).factorial) * ((u : ℝ) ^ a i / (a i).factorial))
    (h : ∀ i ∈ I, b i + a i = d) (r s : ℕ) (hrs : r+s=d) :
    pol K L r s = ((I.filter fun i => b i = s).card : ℝ) := by
  have hh := expansion K L I a b vol r s 0 0
  rw [zero_nsmul K,zero_nsmul L,add_zero] at hh
  simp only [Nat.cast_zero] at hh
  rw [pol,hh,← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i hi
  have := h i hi
  rcases lt_trichotomy (b i) s with l|e|g
  · rw [term_norm _ _ _ l.le,ite_eq_right l.ne,zero_mul]
  · have ha : a i = r := by omega
    rw [e,ha,term_norm s s _ le_rfl,term_norm r r _ le_rfl]
    simp
  · have ha : a i < r := by omega
    rw [term_norm _ _ _ ha.le,ite_eq_right ha.ne,mul_zero,ite_eq_right g.ne']

private theorem two_front {β : Type} (x y : β) (xs ys : List β) :
    (xs ++ x :: y :: ys).Perm (x :: y :: (xs ++ ys)) :=
  (List.perm_middle).trans (List.Perm.cons x List.perm_middle)

private theorem list_as_fn {β : Type} (xs : List β) {n : ℕ} (h : xs.length = n) :
    ∃ f : Fin n → β, List.ofFn f = xs := by
  subst n
  exact ⟨xs.get,List.ofFn_get _⟩

theorem pol_ineq (r s : ℕ) (h : r + s + 2 = d) :
    pol K L (r+2) s * pol K L r (s+2) ≤ pol K L (r+1) (s+1) ^ 2 := by
  subst d
  let tail := List.replicate r K ++ List.replicate s L
  obtain ⟨C,hC⟩ : ∃ C : Fin (r+s) → Body (r+s+2), List.ofFn C = tail := by
    have hl : tail.length = r+s := by simp [tail]
    exact list_as_fn tail hl
  have hmix := alexandrov_fenchel (r+s) K L C
  unfold afVolume mixedVolume at hmix
  simp only [List.ofFn_cons,hC] at hmix
  have eq1 : volumeDifferences (K :: K :: tail) 0 = pol K L (r+2) s := by
    simp only [pol,List.replicate_succ,List.cons_append,tail]
  have eq2 : volumeDifferences (L :: L :: tail) 0 = pol K L r (s+2) := by
    rw [pol,List.replicate_succ,List.replicate_succ,volumeDifferences_perm (two_front _ _ _ _)]
  have eq3 : volumeDifferences (K :: L :: tail) 0 = pol K L (r+1) (s+1) := by
    rw [pol,List.replicate_succ,List.replicate_succ,List.cons_append,
      volumeDifferences_perm (List.Perm.cons _ List.perm_middle)]
  rw [eq1,eq2,eq3,div_mul_div_comm,div_pow,sq ((Nat.factorial (r+s+2) : ℝ))] at hmix
  exact (div_le_div_iff_of_pos_right (by positivity)).mp hmix

end RankSection
end
end

/- KahnSaks -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open MeasureTheory Set Function AFEquality
open scoped Classical

noncomputable section
namespace RankSection

variable {α δ : Type} [Fintype α] {R : α → α → Prop} {I : Finset δ} {r : δ → α → ℕ}

def tally (I : Finset δ) (r : δ → α → ℕ) (x y : α) (j : ℕ) : ℝ :=
  ((I.filter fun w => r w x + j = r w y).card : ℝ)

theorem Deletion.mixed_counts {n : ℕ} {D : Deletion α (Fin n)}
    (C : Catalog D.x D.y R I r) (w : δ) (hw : w ∈ I)
    (i j : ℕ) (hij : i + j = n) :
    pol (D.poly R 1 0 (D.base_zero R)) (D.poly R 0 1 (D.base_one R
        (C.respects w hw) (C.before w hw))) i j = tally I r D.x D.y (j+1) := by
  have h0 := D.base_zero R
  have h1 := D.base_one R (C.respects w hw) (C.before w hw)
  let K := D.poly R 1 0 h0
  let L := D.poly R 0 1 h1
  refine (pol_counts K L I (fun z => D.countOut (r z)) (fun z => D.countIn (r z))
    (fun u t => (D.poly_volume R u t h1).trans
      (Deletion.tile_volume C ⟨w,hw⟩ (Nat.cast_nonneg u) (Nat.cast_nonneg t)))
    (fun z _ => by simpa using D.total (r z)) i j hij).trans ?_
  unfold tally
  congr 2
  apply Finset.filter_congr
  intro v hv
  rw [Deletion.inner_count C hv]
  have := C.before v hv
  omega

theorem gap_logconcave {x y : α} (C : Catalog x y R I r) (s : ℕ) :
    tally I r x y (s+1) * tally I r x y (s+3) ≤ tally I r x y (s+2) ^ 2 := by
  by_cases hn : (I.filter fun w => r w x + (s+3) = r w y).Nonempty
  · obtain ⟨w,hw⟩ := hn
    obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
    have hxy : x ≠ y := fun h => (C.before w hw).ne (congrArg _ h)
    let n := Fintype.card {a : α // a ≠ y}
    let e : Fin n ≃ {a : α // a ≠ y} := (Fintype.equivFin _).symm
    let D := dropped hxy e
    have cn : Catalog D.x D.y R I r := C
    have hd : D.countIn (r w) + D.countOut (r w) = n := by simpa using D.total (r w)
    rw [Deletion.inner_count cn hw] at hd
    change r w y - r w x - 1 + _ = n at hd
    let k := n - (s+2)
    have hks : k + s + 2 = n := by unfold k;omega
    have hmix := pol_ineq (D.poly R 1 0 (D.base_zero R))
      (D.poly R 0 1 (D.base_one R (cn.respects w hw) (cn.before w hw))) k s hks
    rw [Deletion.mixed_counts cn w hw (k+2) s (by omega),
      Deletion.mixed_counts cn w hw k (s+2) (by omega),
      Deletion.mixed_counts cn w hw (k+1) (s+1) (by omega)] at hmix
    exact hmix
  · have hz : tally I r x y (s+3) = 0 := by
      rw [tally,Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,Nat.cast_zero]
    rw [hz,mul_zero]
    exact sq_nonneg _

end RankSection
end
end

/- RankWords -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function RankSection
open scoped Classical

noncomputable section
namespace Balance

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y : P}

def precedes (S : Finset P) (x y : P) :=
  (orders S).filter (fun w => w.idxOf x < w.idxOf y)

def number (S : Finset P) (x y : P) (j : ℕ) : ℝ :=
  (((orders S).filter fun w => w.idxOf x + j = w.idxOf y).card : ℝ)

theorem catalog (hx : x ∈ S) (hy : y ∈ S) :
    Catalog (⟨x,hx⟩ : S) ⟨y,hy⟩ (· < ·) (precedes S x y) (fun w a => w.idxOf a.val) := by
  have ok (w : List P) (hw : w ∈ precedes S x y) : Ext S w :=
    mem_orders.mp (Finset.mem_filter.mp hw).1
  refine ⟨fun w hw a b he => ?_,fun w hw => (Finset.mem_filter.mp hw).2,?_,?_,?_,?_⟩
  · exact Subtype.ext (((ok w hw).inj a.2).mp he)
  · exact fun w hw a b hab => (ok w hw).respects a.2 b.2 hab
  · intro w hw n _ hny
    have hn : n < w.length := hny.trans ((ok w hw).pos hy)
    exact ⟨⟨w[n],(ok w hw).letter hn⟩,(ok w hw).at_index hn⟩
  · intro w hw v hv h
    exact (ok w hw).eq (ok v hv) (fun a ha b hb => h ⟨a,ha⟩ ⟨b,hb⟩)
  · intro p hp hxy hm
    obtain ⟨w,hw,halign⟩ := sorted_word S hp hm
    refine ⟨w,Finset.mem_filter.mpr ⟨mem_orders.mpr hw,?_⟩,halign⟩
    apply lt_of_not_ge
    intro hn
    rcases hn.eq_or_lt with e|l
    · exact hxy.ne (congrArg p (Subtype.ext ((hw.inj hx).mp e.symm)))
    · exact hxy.not_gt (halign ⟨y,hy⟩ ⟨x,hx⟩ l)

theorem tally_eq (hx : x ∈ S) (hy : y ∈ S) (j : ℕ) :
    tally (precedes S x y) (fun w (a : S) => w.idxOf a.val) ⟨x,hx⟩ ⟨y,hy⟩ (j+1) =
      number S x y (j+1) := by
  unfold tally number precedes
  congr 2
  ext w
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ Nat.lt_add_of_pos_right (Nat.succ_pos j)⟩,h.2⟩⟩

theorem kahn_saks (hx : x ∈ S) (hy : y ∈ S) (s : ℕ) :
    number S x y (s+1) * number S x y (s+3) ≤ number S x y (s+2) ^ 2 := by
  have h := gap_logconcave (catalog hx hy) s
  rwa [tally_eq hx hy s,tally_eq hx hy (s+2),tally_eq hx hy (s+1)] at h

end Balance
end
end

/- Blocks -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance
variable {α β γ : Type} {I : Finset α} {J : Finset β} {K : Finset γ}

theorem assign (R : α → β → Prop)
    (cover : ∀ a ∈ I, ∃ b ∈ J, R a b)
    (unique : ∀ ⦃b⦄, b ∈ J → ∀ ⦃a c⦄, R a b → R c b → a = c) :
    I.card ≤ J.card := by
  have h : ∀ a : I, ∃ b : J, R a b := fun a => by
    obtain ⟨b,hb,he⟩ := cover a a.2
    exact ⟨⟨b,hb⟩,he⟩
  choose f hf using h
  have hi : Injective f := by
    intro a c e
    exact Subtype.ext (unique (f c).2 (e ▸ hf a : R a (f c)) (hf c))
  simpa using Fintype.card_le_of_injective f hi

theorem assign₂ (R : α → β → Prop) (T : α → γ → Prop)
    (cover : ∀ a ∈ I, (∃ b ∈ J, R a b) ∨ (∃ c ∈ K, T a c))
    (ul : ∀ ⦃b⦄, b ∈ J → ∀ ⦃a c⦄, R a b → R c b → a = c)
    (ur : ∀ ⦃b⦄, b ∈ K → ∀ ⦃a c⦄, T a b → T c b → a = c) :
    I.card ≤ J.card + K.card := by
  rw [← card_disjSum]
  apply assign (fun a => Sum.elim (R a) (T a))
  · intro a ha
    rcases cover _ ha with ⟨b,hb,he⟩ | ⟨c,hc,he⟩
    · exact ⟨.inl b, inl_mem_disjSum.mpr hb,he⟩
    · exact ⟨.inr c, inr_mem_disjSum.mpr hc,he⟩
  · rintro (b|c) h
    · exact @ul b (inl_mem_disjSum.mp h)
    · exact @ur c (inr_mem_disjSum.mp h)

variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S : Finset P} {u v w m t : List P} {x y z : P}

namespace Ext
theorem idx (h : Ext S (u ++ x :: v)) :
    (u ++ x :: v).idxOf x = u.length := by
  have hn : x ∉ u := fun hx => (legal.append.mp h.ok).2.2 x hx x (by simp) le_rfl
  rw [List.idxOf_append_of_notMem hn, List.idxOf_cons_self,Nat.add_zero]

theorem cut_eq (h : Ext S (u ++ x :: v)) (e : u ++ x :: v = m ++ x :: t) :
    u = m ∧ v = t := by
  have he := h.idx
  rw [e,(show Ext S (m ++ x :: t) from e ▸ h).idx] at he
  exact (List.append_inj e he.symm).imp_right fun h' => (List.cons.inj h').2

theorem gap (h : Ext S (u ++ x :: m ++ y :: v)) :
    (u ++ x :: m ++ y :: v).idxOf x + (m.length + 1) =
      (u ++ x :: m ++ y :: v).idxOf y := by
  rw [h.idx]
  have h' : Ext S (u ++ x :: (m ++ y :: v)) := by simpa only [List.append_assoc,List.cons_append] using h
  rw [List.append_assoc,List.cons_append,h'.idx]
  simp

theorem factor (h : Ext S w) (hx : x ∈ S) (hy : y ∈ S) {j : ℕ}
    (he : w.idxOf x + (j + 1) = w.idxOf y) :
    ∃ u m v, w = u ++ x :: m ++ y :: v ∧ m.length = j := by
  obtain ⟨u,t,rfl,hxu⟩ := List.eq_append_cons_of_mem (h.mem.mpr hx)
  have ht : y ∈ t := by
    rw [h.idx] at he
    have hm := h.mem.mpr hy
    rcases List.mem_append.mp hm with hl|hr
    · rw [List.idxOf_append_of_mem hl] at he
      have := List.idxOf_lt_length_iff.mpr hl
      omega
    · rcases List.mem_cons.mp hr with rfl|hy'
      · rw [h.idx] at he;omega
      exact hy'
  obtain ⟨m,v,rfl⟩ := List.mem_iff_append.mp ht
  rw [← List.cons_append,← List.append_assoc] at h he
  exact ⟨u,m,v,by simp,by have := h.gap;omega⟩

theorem changeBlock (h : Ext S (u ++ m ++ v))
    (hmem : ∀ a, a ∈ t ↔ a ∈ m) (ht : legal t) : Ext S (u ++ t ++ v) := by
  constructor
  · obtain ⟨hh,hv,hr⟩ := legal.append.mp h.ok
    obtain ⟨hu,_,hl⟩ := legal.append.mp hh
    refine legal.append.mpr ⟨legal.append.mpr ⟨hu,ht,fun a ha b hb => hl a ha b ((hmem b).mp hb)⟩,
      hv, fun a ha => hr a ?_⟩
    simpa only [List.mem_append,hmem] using ha
  · rw [← h.letters]
    ext a
    simp only [List.mem_toFinset,List.mem_append,hmem]

theorem flip (h : Ext S (u ++ x :: y :: v)) (hy : ¬x ≤ y) :
    Ext S (u ++ y :: x :: v) := by
  have hw : Ext S (u ++ [x,y] ++ v) := by simpa using h
  have h' : Ext S (u ++ [y,x] ++ v) := hw.changeBlock
    (by simp [or_comm]) (by simp [legal,hy])
  simpa using h'
end Ext

def gaps (S : Finset P) (x y : P) (j : ℕ) :=
  (orders S).filter fun w => w.idxOf x + j = w.idxOf y

theorem in_gaps {j : ℕ} :
    w ∈ gaps S x y j ↔ Ext S w ∧ w.idxOf x + j = w.idxOf y := by
  simp only [gaps,mem_filter,mem_orders]

theorem Ext.in_one (h : Ext S (u ++ x :: y :: v)) :
    u ++ x :: y :: v ∈ gaps S x y 1 := by
  have h' : Ext S (u ++ x :: [] ++ y :: v) := by simpa using h
  exact in_gaps.mpr ⟨h, by simpa using h'.gap⟩

theorem Ext.in_three {a : P} (h : Ext S (u ++ x :: z :: y :: a :: v)) :
    u ++ x :: z :: y :: a :: v ∈ gaps S x a 3 := by
  have h' : Ext S (u ++ x :: [z,y] ++ a :: v) := by simpa using h
  exact in_gaps.mpr ⟨h, by simpa using h'.gap⟩
end Balance
end
end

/- Neighbors -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S : Finset P} {u v w m t : List P} {x y z : P}

theorem Ext.first_not (h : Ext S (u ++ x :: y :: v)) : ¬ y ≤ x :=
  (legal.cons.mp (legal.append.mp h.ok).2.1).1 _ (by simp)

theorem Ext.suffix (h : Ext S (u ++ x :: v)) : Ext S (u ++ [x] ++ v) := by simpa using h

theorem Ext.second_not (h : Ext S (u ++ x :: y :: z :: v)) : ¬ z ≤ y :=
  h.suffix.first_not

theorem Ext.flip₂ (h : Ext S (u ++ x :: y :: z :: v)) (hz : ¬y ≤ z) :
    Ext S (u ++ x :: z :: y :: v) := by simpa using h.suffix.flip hz

theorem gap_one (hx : x ∈ S) (hy : y ∈ S) (hw : w ∈ gaps S x y 1) :
    ∃ u v, w = u ++ x :: y :: v := by
  obtain ⟨h,he⟩ := in_gaps.mp hw
  obtain ⟨u,m,v,rfl,hm⟩ := h.factor hx hy he
  exact ⟨u,v,by simp [List.eq_nil_of_length_eq_zero hm]⟩

theorem gap_two (hx : x ∈ S) (hy : y ∈ S) (hw : w ∈ gaps S x y 2) :
    ∃ u z v, w = u ++ x :: z :: y :: v := by
  obtain ⟨h,he⟩ := in_gaps.mp hw
  obtain ⟨u,m,v,rfl,hm⟩ := h.factor hx hy (j := 1) he
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hm
  exact ⟨u,z,v,by simp⟩

theorem first_le (hx : x ∈ S) (hy : y ∈ S) (hxy : ¬x ≤ y) :
    (gaps S x y 1).card ≤ (gaps S y x 1).card := by
  apply assign (fun a b => ∃ u v, a = u ++ x :: y :: v ∧ b = u ++ y :: x :: v)
  · intro w hw
    obtain ⟨u,v,rfl⟩ := gap_one hx hy hw
    exact ⟨_,((in_gaps.mp hw).1.flip hxy).in_one,u,v,rfl,rfl⟩
  · rintro _ hb _ _ ⟨u,v,rfl,rfl⟩ ⟨u',v',rfl,e⟩
    obtain ⟨rfl,h⟩ := (in_gaps.mp hb).1.cut_eq e
    rw [(List.cons.inj h).2]

theorem first_eq (hx : x ∈ S) (hy : y ∈ S) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x) :
    number S x y 1 = number S y x 1 :=
  congrArg Nat.cast (le_antisymm (first_le hx hy hxy) (first_le hy hx hyx))

variable {α : Type}
def viaLeft (x y : P) (f : List P → P → List P → α) (a : α) (w : List P) :=
  ∃ u z v, w = u ++ z :: x :: y :: v ∧ a = f u z v

def viaRight (x y : P) (f : List P → P → List P → α) (a : α) (w : List P) :=
  ∃ u z v, w = u ++ x :: y :: z :: v ∧ a = f u z v

theorem uniqueLeft {f : List P → P → List P → α} {a b : α}
    (hw : w ∈ gaps S x y 1) (ha : viaLeft x y f a w) (hb : viaLeft x y f b w) :
    a = b := by
  obtain ⟨u,z,v,rfl,rfl⟩ := ha
  obtain ⟨u',z',v',e,rfl⟩ := hb
  have h : u ++ [z] ++ x :: y :: v = u' ++ [z'] ++ x :: y :: v' := by simpa using e
  obtain ⟨h₁,h₂⟩ := (in_gaps.mp hw).1.suffix.cut_eq h
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp h₁
  rw [(List.cons.inj h₂).2]

theorem uniqueRight {f : List P → P → List P → α} {a b : α}
    (hw : w ∈ gaps S x y 1) (ha : viaRight x y f a w) (hb : viaRight x y f b w) :
    a = b := by
  obtain ⟨u,z,v,rfl,rfl⟩ := ha
  obtain ⟨u',z',v',e,rfl⟩ := hb
  obtain ⟨rfl,h⟩ := (in_gaps.mp hw).1.cut_eq e
  simp only [List.cons.injEq] at h
  rw [h.2.1,h.2.2]

theorem two_sides_card (hx : x ∈ S) (hy : y ∈ S) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x) :
    (gaps S x y 2).card + (gaps S y x 2).card ≤
      (gaps S x y 1).card + (gaps S x y 1).card := by
  rw [← card_disjSum]
  let f (u : List P) (z : P) (v : List P) : List P ⊕ List P :=
    if z ≤ x then .inr (u ++ y :: z :: x :: v) else .inl (u ++ x :: z :: y :: v)
  let g (u : List P) (z : P) (v : List P) : List P ⊕ List P :=
    if x ≤ z then .inl (u ++ x :: z :: y :: v) else .inr (u ++ y :: z :: x :: v)
  refine assign₂ (viaLeft x y f) (viaRight x y g) ?_
    (fun _ hw _ _ => uniqueLeft hw) (fun _ hw _ _ => uniqueRight hw)
  rintro (w|w) hw
  · have h := inl_mem_disjSum.mp hw
    obtain ⟨u,z,v,rfl⟩ := gap_two hx hy h
    have he := (in_gaps.mp h).1
    by_cases h₁ : x ≤ z
    · right
      exact ⟨_,(he.flip₂ (fun h₂ => hxy (h₁.trans h₂))).in_one,u,z,v,rfl,by simp [g,h₁]⟩
    · left
      refine ⟨_,(he.flip h₁).suffix.in_one,u,z,v,by simp,by simp [f,he.first_not]⟩
  · have h := inr_mem_disjSum.mp hw
    obtain ⟨u,z,v,rfl⟩ := gap_two hy hx h
    have he := (in_gaps.mp h).1
    by_cases h₁ : z ≤ x
    · left
      exact ⟨_,((he.flip fun h₂ => hyx (h₂.trans h₁)).suffix.flip hyx).in_one,
        u,z,v,by simp,by simp [f,h₁]⟩
    · right
      exact ⟨_,((he.flip₂ h₁).flip hyx).in_one,u,z,v,rfl,by simp [g,he.second_not]⟩

theorem two_sides (hx : x ∈ S) (hy : y ∈ S) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x) :
    number S x y 2 + number S y x 2 ≤ 2 * number S x y 1 := by
  rw [two_mul]
  unfold number
  exact_mod_cast two_sides_card hx hy hxy hyx

end Balance
end
end

/- Three -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S : Finset P} {u v w : List P} {x y z : P}

def canRetreat (x : P) (w : List P) : Prop :=
  ∃ u z v, w = u ++ z :: x :: v ∧ ¬ z ≤ x

theorem two_three_card (hx : x ∈ S) (hy : y ∈ S) (hxy : ¬x ≤ y) :
    (gaps S x y 2).card ≤ (gaps S x y 1).card + (gaps S x y 3).card := by
  let f (u : List P) (z : P) (v : List P) := u ++ x :: z :: y :: v
  apply assign₂ (fun a w => if canRetreat x w then viaLeft x y f a w else viaRight x y f a w)
    (fun a w => ∃ u b c v, w = u ++ x :: b :: c :: y :: v ∧ a = u ++ b :: x :: c :: y :: v)
  · intro w hw
    obtain ⟨u,z,v,rfl⟩ := gap_two hx hy hw
    have he := (in_gaps.mp hw).1
    by_cases h₁ : x ≤ z
    · have hm := he.flip₂ fun h₂ => hxy (h₁.trans h₂)
      by_cases h : canRetreat x (u ++ x :: y :: z :: v)
      · right
        obtain ⟨l,b,r,e,hb⟩ := h
        have h' : u ++ x :: y :: z :: v = l ++ [b] ++ x :: r := by simpa using e
        obtain ⟨rfl,rfl⟩ := hm.cut_eq h'
        have hs : Ext S (l ++ b :: x :: z :: y :: v) := by simpa using he
        exact ⟨_,(hs.flip hb).in_three,l,b,z,v,rfl,by simp⟩
      · left
        refine ⟨_,hm.in_one,?_⟩
        rw [ite_eq_right h]
        exact ⟨u,z,v,rfl,rfl⟩
    · left
      have h : canRetreat x (u ++ [z] ++ x :: y :: v) := ⟨u,z,y::v,by simp,he.first_not⟩
      refine ⟨_,(he.flip h₁).suffix.in_one,?_⟩
      rw [ite_eq_left h]
      exact ⟨u,z,v,by simp,rfl⟩
  · intro w hw a c
    by_cases h : canRetreat x w
    · simp only [ite_eq_left h]
      exact uniqueLeft hw
    · simp only [ite_eq_right h]
      exact uniqueRight hw
  · rintro _ hw _ _ ⟨u,b,c,v,rfl,rfl⟩ ⟨u',b',c',v',e,rfl⟩
    obtain ⟨rfl,hr⟩ := (in_gaps.mp hw).1.cut_eq e
    simp only [List.cons.injEq] at hr
    rw [hr.1,hr.2.1,hr.2.2.2]

theorem two_three (hx : x ∈ S) (hy : y ∈ S) (hxy : ¬x ≤ y) :
    number S x y 2 ≤ number S x y 1 + number S x y 3 := by
  unfold number
  exact_mod_cast two_three_card hx hy hxy

end Balance
end
end

/- Support -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S : Finset P} {u v w m t : List P} {x y z : P}

theorem num_nonneg (S : Finset P) (x y : P) (j : ℕ) : 0 ≤ number S x y j := Nat.cast_nonneg _

theorem num_pos {j : ℕ} : 0 < number S x y j ↔ (gaps S x y j).Nonempty := by
  simp only [number, Nat.cast_pos, card_pos, gaps]

theorem num_first (hx : x ∈ S) (hy : y ∈ S) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x) :
    0 < number S x y 1 := by
  let B := S.filter fun a => a < x ∨ a < y
  have hb : Lower S B := by
    refine ⟨filter_subset _ _,fun a ha b hb h => mem_filter.mpr ⟨ha,?_⟩⟩
    exact (mem_filter.mp hb).2.imp (lt_of_le_of_lt h) (lt_of_le_of_lt h)
  have h₁ : available (S \ B) x := by
    refine ⟨mem_sdiff.mpr ⟨hx,fun h => ?_⟩,fun a ha h => ?_⟩
    · exact (mem_filter.mp h).2.elim (lt_irrefl _) fun hh => hxy hh.le
    · obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
      exact h.eq_or_lt.resolve_right fun hl => h₂ (mem_filter.mpr ⟨h₁,.inl hl⟩)
  have h₂ : available ((S \ B).erase x) y := by
    refine ⟨mem_erase.mpr ⟨fun e => hyx e.le,mem_sdiff.mpr ⟨hy,fun h => ?_⟩⟩,fun a ha h => ?_⟩
    · exact (mem_filter.mp h).2.elim (fun hh => hyx hh.le) (lt_irrefl _)
    · obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (mem_erase.mp ha).2
      exact h.eq_or_lt.resolve_right fun hl => h₂ (mem_filter.mpr ⟨h₁,.inr hl⟩)
  obtain ⟨u,hu⟩ := exists_ext B
  obtain ⟨v,hv⟩ := exists_ext (((S \ B).erase x).erase y)
  exact num_pos.mpr ⟨_,(Ext.append hb hu (Ext.prepend h₁ (Ext.prepend h₂ hv))).in_one⟩

theorem Ext.move_front (h : Ext S (u ++ m ++ z :: v))
    (hz : ∀ a ∈ m, ¬ a ≤ z) : Ext S (u ++ (z :: m) ++ v) := by
  have h' : Ext S (u ++ (m ++ [z]) ++ v) := by simpa using h
  have hm := (legal.append.mp (legal.append.mp h'.ok).1).2.1
  exact h'.changeBlock (by simp [or_comm]) (legal.cons.mpr ⟨hz,(legal.append.mp hm).1⟩)

omit [DecidableEq P] in
theorem first_free (x : P) (l : List P) :
    (∀ a ∈ l, x ≤ a) ∨ ∃ u z v, l = u ++ z :: v ∧ ¬x ≤ z ∧ ∀ a ∈ u, x ≤ a := by
  induction l with
  | nil => left;simp
  | cons a l ih =>
    by_cases h : x ≤ a
    · rcases ih with h' | ⟨u,z,v,rfl,hz,hu⟩
      · left; simpa [h] using h'
      · right; exact ⟨a::u,z,v,rfl,hz,by simpa [h] using hu⟩
    · right; exact ⟨[],a,l,rfl,h,by simp⟩

theorem close_gap (h : Ext S (u ++ x :: m ++ y :: v))
    (hxy : ¬x ≤ y) (hn : m ≠ []) :
    0 < number S x y m.length := by
  apply num_pos.mpr
  rcases first_free x m with h' | ⟨l,z,r,rfl,hz,hl⟩
  · obtain ⟨l,z,e⟩ : ∃ l z, m = l ++ [z] :=
      ⟨m.dropLast,m.getLast hn,(List.dropLast_append_getLast hn).symm⟩
    subst m
    have hz : ¬z ≤ y := fun h₁ => hxy ((h' z (by simp)).trans h₁)
    have hs : Ext S (u ++ x :: l ++ z :: y :: v) := by simpa using h
    have ht := hs.flip hz
    exact ⟨_,in_gaps.mpr ⟨ht,by rw [List.length_append];exact ht.gap⟩⟩
  · have ha : ∀ a ∈ x :: l, ¬a ≤ z := by
      intro a ha ha'
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hz ha'
      · exact hz ((hl a ha).trans ha')
    have hs : Ext S (u ++ (x :: l) ++ z :: (r ++ y :: v)) := by simpa using h
    have ht : Ext S (u ++ [z] ++ x :: (l ++ r) ++ y :: v) := by
      simpa using hs.move_front ha
    exact ⟨_,in_gaps.mpr ⟨ht,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht.gap⟩⟩

theorem num_prev (hx : x ∈ S) (hy : y ∈ S) (hxy : ¬x ≤ y) {j : ℕ}
    (hp : 0 < number S x y (j+2)) : 0 < number S x y (j+1) := by
  obtain ⟨w,hw⟩ := num_pos.mp hp
  obtain ⟨h,he⟩ := in_gaps.mp hw
  obtain ⟨u,m,v,rfl,hm⟩ := h.factor hx hy (j := j+1) he
  rw [← hm]
  exact close_gap h hxy (by intro he; simp [he] at hm)
end Balance
end
end
