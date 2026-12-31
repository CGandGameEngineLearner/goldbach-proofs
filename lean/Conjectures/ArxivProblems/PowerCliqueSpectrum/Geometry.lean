import Mathlib
import Conjectures.ArxivProblems.PowerCliqueSpectrum.Torus

/-!
# Clique geometry and precision estimates

A reciprocal chart preserves maximality when its pole belongs to the
clique. Use it to measure the intersection with the base line. The
moment bound controls the number of exterior orbits. Simultaneous
counting then separates successive levels, including for constructions
in characteristic two.
-/

noncomputable section

namespace PowerLimit

open Finset PaleyLimit

variable {E : Type*} [Field E] {p q a c m k l : ℕ}
  {x y v w z : E} {S T U V : Finset E}

def Allowed (q c : ℕ) (x : E) := x^c = (x^q)^c

namespace Allowed

lemma mul (hx : Allowed q c x) (hy : Allowed q c y) : Allowed q c (x*y) := by
  rw [Allowed,mul_pow,mul_pow,mul_pow,hx,hy]

lemma div (hx : Allowed q c x) (hy : Allowed q c y) : Allowed q c (x/y) := by
  rw [Allowed,div_pow,div_pow,div_pow,hx,hy]

lemma inv (hx : Allowed q c x) : Allowed q c x⁻¹ := by
  rw [Allowed,inv_pow,inv_pow,inv_pow,hx]

end Allowed

def Club (S : Finset E) (q c : ℕ) := ∀ x ∈ S, ∀ y ∈ S, Allowed q c (x-y)

structure Whole (S : Finset E) (q c : ℕ) : Prop where
  clique : Club S q c
  closed : ∀ x, (∀ y ∈ S, Allowed q c (x-y)) → x ∈ S

theorem Whole.maximal (hS : Whole S q c) (V : Finset E) (hV : Club V q c)
    (hs : S ⊆ V) : V = S :=
  Subset.antisymm (fun x hx => hS.closed _ (fun y hy => hV x hx y (hs hy))) hs

def Maximal (S : Finset E) (a : ℕ) :=
  let C := fun U : Finset E => ∀ x ∈ U, ∀ y ∈ U, ∃ z : E, z^a = x-y
  C S ∧ ∀ V, C V → S ⊆ V → V = S

namespace Axis

variable (D : Axis T q a c)
include D

lemma test : Allowed q c (x-y) ↔ Adj q c x y := by
  rw [Allowed,Adj,D.frob]

lemma negative : Allowed q c (-1:E) := by
  have hq : 0 < q := by have := D.hq; omega
  have h : (-1:E)^q = -1 := by simpa [zero_pow hq.ne'] using D.frob 0 1
  rw [Allowed,h]

lemma zero : (0:E) ∈ T := D.fixed.mpr (zero_pow (by have := D.hq; omega))

lemma one : (1:E) ∈ T := D.fixed.mpr (one_pow _)

theorem line : Club T q c := by
  intro u hu v hv
  rw [D.test,Adj,D.fixed.mp hu,D.fixed.mp hv]

theorem whole (hS : Club S q c) (hm : ∀ V, Club V q c → S ⊆ V → V = S) :
    Whole S q c := by
  classical
  refine ⟨hS,fun x hx => ?_⟩
  have hi : Club (insert x S) q c := by
    intro u hu v hv
    rcases mem_insert.mp hu with rfl | ha <;> rcases mem_insert.mp hv with rfl | hb
    · rw [D.test,Adj,sub_self,sub_self]
    · exact hx v hb
    · simpa using D.negative.mul (hx u ha)
    exact hS u ha v hb
  have he := hm (insert x S) hi (subset_insert ..)
  simpa only [he] using mem_insert_self x S

variable [Fintype E]

theorem extend (hS : Club S q c) : ∃ V, Whole V q c ∧ S ⊆ V := by
  classical
  have hn : (univ.filter fun V => Club V q c ∧ S ⊆ V).Nonempty :=
    ⟨S,mem_filter.mpr ⟨mem_univ _,hS,Subset.rfl⟩⟩
  obtain ⟨V,hv,hm⟩ := exists_maximal hn
  obtain ⟨_,hV,hs'⟩ := mem_filter.mp hv
  exact ⟨V, D.whole hV (fun U hU hu =>
    Subset.antisymm (hm (mem_filter.mpr ⟨mem_univ _,hU,hs'.trans hu⟩) hu) hu),hs'⟩

lemma card : Fintype.card E = q^2 := by rw [← Nat.card_eq_fintype_card,D.order]

theorem membership (x : E) : (∃ y : E, y^a = x) ↔ Allowed q c x :=
  SquareSupport.power_pair D.card D.hq (by have := D.ha; omega) D.hc D.hac x

theorem maximal : Maximal S a ↔ Whole S q c := by
  have iffC (V : Finset E) : (∀ x ∈ V, ∀ y ∈ V, ∃ z : E, z^a = x-y) ↔ Club V q c :=
    ⟨fun h x hx y hy => (D.membership _).mp (h x hx y hy),
     fun h x hx y hy => (D.membership _).mpr (h x hx y hy)⟩
  simp only [Maximal,iffC]
  exact ⟨fun h => D.whole h.1 h.2, fun h => ⟨h.clique,h.maximal⟩⟩

end Axis


end PowerLimit
end

noncomputable section

namespace PowerLimit

open Polynomial Finset

variable {K : Type*} [Field K]
variable {T V W : Finset K} {p e q w k l d : ℕ}

open PaleyChart PaleyMixed
open scoped Classical

variable {S : Finset K} {a u v : K}

/-- Inversion with the pole sent to zero replaces the point at infinity by
the pole. This preserves maximality when the pole is a clique vertex. -/
theorem Whole.invert (hS : Whole S q w) (ha : a ∈ S) (hneg : Allowed q w (-1:K)) :
    Whole (S.image (invAt a)) q w := by
  have hi : invAt a a = 0 := by simp [invAt]
  refine ⟨?_,?_⟩
  · intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    by_cases h : z = a
    · rw [h,hi,zero_sub]
      simpa [invAt] using hneg.mul (hS.clique w hw a ha).inv
    by_cases h' : w = a
    · rw [h',hi,sub_zero]
      exact (hS.clique z hz a ha).inv
    rw [inv_diff a h h']
    exact (hS.clique w hw z hz).div ((hS.clique z hz a ha).mul (hS.clique w hw a ha))
  intro x hx
  let z := x⁻¹+a
  have he : invAt a z = x := by simp [invAt,z]
  refine mem_image.mpr ⟨z,hS.closed z ?_, he⟩
  have hs : Allowed q w (z-a) := by
    have hr := hx _ (mem_image_of_mem (invAt a) ha)
    rw [hi,sub_zero] at hr
    simpa [z] using hr.inv
  intro y hy
  by_cases hz : z = a
  · rw [hz]; exact hS.clique _ ha _ hy
  by_cases h : y = a
  · rwa [h]
  have hd := hx _ (mem_image_of_mem (invAt a) hy)
  rw [← he,inv_diff a hz h] at hd
  have ht := hd.mul (hs.mul (hS.clique y hy a ha))
  rw [div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr hz) (sub_ne_zero.mpr h))] at ht
  simpa using hneg.mul ht

theorem Whole.scale (hS : Whole S q w) (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    Whole (S.image (rescale u v)) q w := by
  have ht := hS.clique v hv u hu
  have hn : v-u ≠ 0 := sub_ne_zero.mpr hne.symm
  refine ⟨?_,?_⟩
  · intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [rescale_diff]
    exact (hS.clique _ hz _ hw).div ht
  intro x hx
  let z := x*(v-u)+u
  have he : rescale u v z = x := by
    rw [rescale,show z-u = x*(v-u) by simp [z],mul_div_cancel_right₀ _ hn]
  refine mem_image.mpr ⟨z,hS.closed z ?_, he⟩
  intro y hy
  have hd := hx _ (mem_image_of_mem (rescale u v) hy)
  rw [← he,rescale_diff] at hd
  simpa only [div_mul_cancel₀ _ hn] using hd.mul ht

theorem Whole.chart (hS : Whole S q w) (ha : a ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hneg : Allowed q w (-1:K)) (hne : u ≠ v) :
    Whole (S.image (coord a u v)) q w := by
  have hi := (hS.invert ha hneg).scale (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)
    ((inv_injective a).ne hne)
  rw [image_image] at hi
  exact hi

variable {L : Type*} [Field L]

/-- A Möbius correspondence over any overfield can be used on the
original field by taking ratios of differences in a reciprocal chart. -/
theorem chart_from_mobius {r : ℕ} {ι : Type*} [Fintype ι] (φ : K →+* L)
    (σ : L →+* L) (hσ : ∀ z, σ z = z^q) (B : Axis T q d w)
    (hS : Whole S q w) (f : ι → K) (hf : Function.Injective f)
    (hs : ∀ i, f i ∈ S) (hsize : r+3 ≤ Fintype.card ι)
    (hm : HasMobius (fun i => φ (f i)) q) :
    ∃ S' : Finset K, Whole S' q w ∧ S'.card = S.card ∧ r < (S' ∩ T).card := by
  obtain ⟨a,b,c,d,had,_,hm⟩ := hm
  obtain ⟨i,hi⟩ := (card_pos.mp (show 0 < (univ : Finset ι).card by rw [card_univ];omega))
  let U := (univ : Finset ι).erase i
  have he : U.card+1 = Fintype.card ι := (card_erase_add_one hi).trans (card_univ)
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have hg (m : ι) : σ (φ (f m))*(c*φ (f m)+d) = a*φ (f m)+b := by
    rw [hσ];exact hm m
  let g := coord (f i) (f j) (f k)
  have hin : Function.Injective g := coord_injective _ (hf.ne hjk)
  refine ⟨_,hS.chart (hs i) (hs j) (hs k) B.negative (hf.ne hjk),
    card_image_of_injective _ hin,?_⟩
  have ha : U.image (g ∘ f) ⊆ S.image g ∩ T := by
    intro x hx
    obtain ⟨m,hmu,rfl⟩ := mem_image.mp hx
    refine mem_inter.mpr ⟨mem_image_of_mem _ (hs m), B.fixed.mpr ?_⟩
    apply φ.injective
    rw [map_pow,Function.comp_apply,PaleyLimit.map_coord,← hσ]
    have ff := φ.injective.comp hf
    exact (coord_fixed σ (hg i) had (hg j) (hg k)
      (ff.ne (mem_erase.mp hj).1) (ff.ne (mem_erase.mp hk).1) (ff.ne hjk.symm)
      (ff.ne (mem_erase.mp hmu).1)).mpr (hg m)
  have hb := card_le_card ha
  rw [card_image_of_injective _ (hin.comp hf)] at hb
  exact lt_of_lt_of_le (by omega) hb

end PowerLimit
end

noncomputable section

namespace PowerLimit

open Finset PaleyLimit

variable {E : Type*} [Field E] {p q a c m k l : ℕ}
  {x y v w z : E} {S T U V : Finset E}

open scoped Classical

namespace Axis

variable (D : Axis T q a c)
include D

lemma saturated (hs : U ⊆ sat q V) : nb T V q c ⊆ nb T U q c := by
  intro x hx
  obtain ⟨ht,hx⟩ := mem_nb.mp hx
  refine mem_nb.mpr ⟨ht,fun u hu => ?_⟩
  rcases mem_union.mp (hs hu) with h|h
  · exact hx _ h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  have h := hx _ hv
  rw [Adj,D.fixed.mp ht] at h
  rw [Adj,D.period,D.fixed.mp ht,h]

theorem intersection (hS : Whole S q c) :
    S ∩ T = nb T (S \ T) q c := by
  ext x
  rw [mem_inter,mem_nb]
  refine ⟨fun hx => ⟨hx.2, fun v hv => D.test.mp
    (hS.clique x hx.1 _ (mem_sdiff.mp hv).1)⟩, fun hx => ⟨hS.closed x ?_,hx.1⟩⟩
  intro v hv
  by_cases ht : v ∈ T
  · exact D.line _ hx.1 _ ht
  exact D.test.mpr (hx.2 v (mem_sdiff.mpr ⟨hv,ht⟩))

theorem decompose (hS : Whole S q c) :
    ∃ V, Reps q V ∧ S ∩ T = nb T V q c ∧ S.card ≤ (S ∩ T).card + 2*V.card := by
  obtain ⟨V,hs,hV,hc⟩ := representatives (q := q) (W := S \ T)
    (fun _ hv he => (mem_sdiff.mp hv).2 (D.fixed.mpr he.symm)) (fun _ _ => D.period _)
  refine ⟨V,hV,(D.intersection hS).trans (Subset.antisymm (nb_anti hs) (D.saturated hc)),?_⟩
  have ho := (card_le_card hc).trans card_sat
  have := card_sdiff_add_card_inter S T
  omega

/-- Taking representatives after translation also works in characteristic two,
where two points on the translate can form a conjugate pair. -/
theorem translate [Fintype E] {t : ℕ} (ht : 2*t ≤ q) :
    ∃ V : Finset E, Club V q c ∧ Reps q V ∧ V.card = t := by
  have := D.hq
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
    (s := T) (t := univ) (by rw [card_univ,D.size,D.card]; nlinarith)
  let W := T.image (b-·)
  have he : W.card = q := by
    rw [show W = _ from rfl,card_image_of_injective _ (fun _ _ h => sub_right_injective h),D.size]
  have hf : ∀ x ∈ W, x ≠ x^q := by
    intro x hx h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [D.frob,D.fixed.mp hu] at h
    exact hb (D.fixed.mpr (sub_left_inj.mp h.symm))
  obtain ⟨U,hs,hU,hc⟩ := representatives hf (fun _ _ => D.period _)
  have := (card_le_card hc).trans card_sat
  obtain ⟨V,hv,hV⟩ := exists_subset_card_eq (show t ≤ U.card by omega)
  refine ⟨V,?_,hU.sub hv,hV⟩
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (hs (hv hx))
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (hs (hv hy))
  rw [sub_sub_sub_cancel_left]
  exact D.line _ hv _ hu

lemma combine (hV : Club V q c) : Club (V ∪ nb T V q c) q c := by
  intro x hx y hy
  rcases mem_union.mp hx with hu|hu <;> rcases mem_union.mp hy with hv|hv
  · exact hV _ hu _ hv
  · simpa using D.negative.mul (D.test.mpr ((mem_nb.mp hv).2 x hu))
  · exact D.test.mpr ((mem_nb.mp hu).2 y hv)
  exact D.line _ (mem_nb.mp hu).1 _ (mem_nb.mp hv).1

end Axis


end PowerLimit
end

noncomputable section

namespace PowerLimit

open Finset PaleyLimit

variable {E : Type*} [Field E] {p q a c m k l : ℕ}
  {x y v w z : E} {S T U V : Finset E}

open Filter

def length (a k : ℕ) := 4*k*a^2 + k + 1

def rich (a : ℕ) := 64*a + 2*corr a

def allowance (a k t : ℕ) := (k+4) * (error a t + a^t*(2*t))

structure Budget (a k q : ℕ) : Prop where
  enough : 2*length a k ≤ q
  fits : ∀ t ≤ length a k+1, radius a t ≤ q.sqrt ∧ allowance a k t ≤ q.sqrt

lemma affordable (a k : ℕ) : ∀ᶠ q : ℕ in atTop, Budget a k q := by
  have h : ∀ᶠ q : ℕ in atTop, ∀ t ∈ range (length a k+2),
      radius a t ≤ q.sqrt ∧ allowance a k t ≤ q.sqrt := by
    rw [eventually_all_finset]
    intro t _
    filter_upwards [eventually_ge_atTop (radius a t * radius a t),
      eventually_ge_atTop (allowance a k t * allowance a k t)] with q h₁ h₂
    exact ⟨Nat.le_sqrt.mpr h₁,Nat.le_sqrt.mpr h₂⟩
  filter_upwards [eventually_ge_atTop (2*length a k),h] with q h₁ h₂
  exact ⟨h₁,fun t ht => h₂ t (mem_range.mpr (by omega))⟩

def Near (k q D n : ℕ) := k*(D*n) ≤ k*q+D*q ∧ k*q ≤ k*(D*n)+D*q

lemma near_iff {D n : ℕ} : Near k q D n ↔ k * Nat.dist (D*n) q ≤ D*q := by
  unfold Near Nat.dist
  rw [Nat.mul_add,Nat.mul_sub,Nat.mul_sub]
  omega

lemma small {D n : ℕ} (hn : k*n ≤ q) (hd : k ≤ D) : Near k q D n := by
  constructor
  · rw [mul_left_comm]
    exact (Nat.mul_le_mul_left D hn).trans (Nat.le_add_left _ _)
  · exact (Nat.mul_le_mul_right q hd).trans (Nat.le_add_left _ _)

lemma level (ha : 2 ≤ a) (k : ℕ) : k+1 ≤ a^(length a k) :=
  (show k+1 ≤ 2^k from Nat.lt_two_pow_self).trans
    ((Nat.pow_le_pow_left ha k).trans (Nat.pow_le_pow_right (by omega) (by unfold length;omega)))

variable {t n d r : ℕ}

/-- A uniform bound on the number of exterior pairs. The two lower
bounds for r absorb the error term and then the exterior points. -/
lemma few_pairs (hq : 0 < q) (h : q < k*n)
    (hr : rich a*q.sqrt < r) (hn : n ≤ r + 2*t)
    (hi : r*t ≤ a^2*q + corr a*q.sqrt*t) :
    t ≤ length a k := by
  unfold rich at hr
  have := Nat.zero_le (a*q.sqrt)
  have := Nat.zero_le (corr a*q.sqrt)
  have h₁ : 2*(corr a*q.sqrt) ≤ r := by linarith
  have h₂ : r*t ≤ 2*a^2*q := by linarith only [hi,Nat.mul_le_mul_right t h₁]
  have h₃ : 4*a*q.sqrt ≤ r := by linarith
  have hw := Nat.sqrt_pos.mpr hq
  have hq' : q ≤ (2*q.sqrt)^2 := by
    rw [sq]
    exact (Nat.lt_succ_sqrt _).le.trans (Nat.mul_le_mul (by omega) (by omega))
  have h₄ : 2*t ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
    linarith only [Nat.mul_le_mul h₃ h₃,h₂,Nat.mul_le_mul_left (4*a^2) hq']
  have h₅ : q ≤ 2*k*r := by linarith only [h,Nat.mul_le_mul_left k hn,Nat.mul_le_mul_left k h₄]
  refine le_trans (b := 4*k*a^2) (Nat.le_of_mul_le_mul_left ?_ hq) (by unfold length;omega)
  linarith only [Nat.mul_le_mul_right t h₅,Nat.mul_le_mul_left (2*k) h₂]


end PowerLimit
end

noncomputable section

namespace PowerLimit

open Finset PaleyLimit

variable {E : Type*} [Field E] {p q a c m k l : ℕ}
  {x y v w z : E} {S T U V : Finset E}

variable {t n r d u : ℕ}

def Accurate (k q d n : ℕ) := k*(d*n) ≤ k*q+q ∧ k*q ≤ k*(d*n)+q

lemma Accurate.near (h : Accurate k q d n) (hd : 0 < d) : Near k q d n := by
  have := Nat.le_mul_of_pos_left q hd
  exact ⟨h.1.trans (by omega),h.2.trans (by omega)⟩

lemma Accurate.tiny (h : Accurate k q d n) (hd : k+1 ≤ d) : k*n ≤ q := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
  linarith only [Nat.mul_le_mul_right (k*n) hd,h.1]

lemma Accurate.shrink (h : Accurate 4 q d r) (h' : Accurate 4 q (d*a) n)
    (hq : 0 < q) (ha : 2 ≤ a) : n < r := by
  by_contra! hle
  have h₁ := Nat.mul_le_mul_left d (Nat.mul_le_mul ha hle)
  linarith only [h.2,h'.1,hq,h₁]

namespace Axis

variable [Fintype E] [Fact p.Prime] [CharP E p]
    (D : Axis T q a c)
include D

lemma precision (hpow : q = p^m) (H : Budget a k q) (hV : Reps q V)
    (ht : V.card ≤ length a k+1)
    (hl : (nb T V q c).card ≤ n) (hu : n ≤ (nb T V q c).card + 2*V.card)
    (hu' : u ≤ k+4) :
    Accurate u q (a^V.card) n := by
  obtain ⟨hr,he⟩ := H.fits _ ht
  have h := D.estimate hpow hV hr
  have hs : u * (error a V.card*q.sqrt + a^V.card * (2*V.card)) ≤ q := by
    have hw : 1 ≤ q.sqrt := Nat.sqrt_pos.mpr (by have := D.hq; omega)
    apply le_trans _ (Nat.sqrt_le _)
    refine le_trans ?_ (Nat.mul_le_mul_right q.sqrt he)
    rw [allowance,mul_assoc,add_mul (error a V.card)]
    exact Nat.mul_le_mul hu' (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hw) _)
  constructor
  · linarith only [Nat.mul_le_mul_left (u*a^V.card) hu,Nat.mul_le_mul_left u h.1,hs]
  · linarith only [Nat.mul_le_mul_left (u*a^V.card) hl,Nat.mul_le_mul_left u h.2,hs,
      Nat.zero_le (u*a^V.card*(2*V.card))]

open scoped Classical

theorem exclusion (hpow : q = p^m) (H : Budget a k q) (hS : Whole S q c)
    (h : q < k*S.card) (hr : rich a*q.sqrt < (S ∩ T).card) :
    ∃ t, Near k q (a^t) S.card := by
  obtain ⟨V,hV,he,hc⟩ := D.decompose hS
  have hl : (nb T V q c).card ≤ S.card := by rw [← he]; exact card_le_card inter_subset_left
  rw [he] at hc hr
  have hs : 2 ≤ length a k+1 := by unfold length;omega
  have hi := D.incidence_bound hpow (H.fits 1 (by omega)).1 (H.fits 2 hs).1 hV
  have ht := few_pairs (by have := D.hq;omega) h hr hc hi
  exact ⟨V.card,(D.precision hpow H hV (by omega) hl hc (Nat.le_add_right k 4)).near
    (pow_pos (by have := D.ha;omega) _)⟩

end Axis


end PowerLimit
end

noncomputable section

namespace PowerLimit

open Finset PaleyLimit

variable {E : Type*} [Field E] {p q a c m k l : ℕ}
  {x y v w z : E} {S T U V : Finset E}

open scoped Classical

namespace Axis

variable [Fintype E] [Fact p.Prime] [CharP E p]
    (D : Axis T q a c)
include D

/-- No maximal extension can introduce a new exterior pair. -/
theorem confined (hpow : q = p^m) (H : Budget a k q)
    (hV : Reps q V) (hl : V.card ≤ length a k)
    (hS : Club S q c) (hs : V ∪ nb T V q c ⊆ S) :
    S ⊆ nb T V q c ∪ sat q V := by
  intro x hx
  have hv : V ⊆ S := subset_union_left.trans hs
  by_cases ht : x ∈ T
  · exact mem_union_left _ (mem_nb.mpr ⟨ht, fun v hvm =>
      D.test.mp (hS _ hx _ (hv hvm))⟩)
  apply mem_union_right
  by_contra hn
  have hg := hV.grow (v := x) (fun he => ht (D.fixed.mpr he.symm)) (D.period _) hn
  have he : (insert x V).card = V.card+1 := card_insert_of_notMem (fun hc => hn (sat_contains hc))
  have h₁ := D.precision hpow H hV (by omega) le_rfl (Nat.le_add_right ..) (show 4 ≤ k+4 by omega)
  have h₂ := D.precision hpow H hg (by omega) le_rfl (Nat.le_add_right ..) (show 4 ≤ k+4 by omega)
  rw [he,pow_succ] at h₂
  apply not_le.mpr (h₁.shrink h₂ (by have := D.hq; omega) D.ha)
  apply card_le_card
  intro y hy
  obtain ⟨ht',hb⟩ := mem_nb.mp hy
  refine mem_nb.mpr ⟨ht',fun v hv' => ?_⟩
  rcases mem_insert.mp hv' with rfl|hu
  · exact D.test.mp (hS _ (hs (mem_union_right _ hy)) _ hx)
  exact hb _ hu

theorem realize (hpow : q = p^m) (H : Budget a k q) (t : ℕ) :
    ∃ S : Finset E, Whole S q c ∧ Near k q (a^t) S.card := by
  obtain ⟨V,hc,hV,he⟩ := D.translate (t := min t (length a k)) (by have := H.enough; omega)
  obtain ⟨S,hS,hs⟩ := D.extend (D.combine hc)
  have hb := card_le_card (D.confined hpow H hV (by omega) hS.clique hs)
  have hr := card_le_card (subset_union_right.trans hs : nb T V q c ⊆ S)
  have hu := hb.trans ((card_union_le ..).trans (Nat.add_le_add_left card_sat _))
  refine ⟨S,hS,?_⟩
  have h := D.precision hpow H hV (by omega) hr hu (Nat.le_add_right k 4)
  rw [he] at h
  have ha := D.ha
  rcases le_total t (length a k) with ht|ht
  · rw [min_eq_left ht] at h
    exact h.near (pow_pos (by omega) _)
  rw [min_eq_right ht] at h
  exact small (h.tiny (level ha k))
    ((Nat.le_succ k).trans ((level ha k).trans (Nat.pow_le_pow_right (by omega) ht)))

end Axis


end PowerLimit
end
