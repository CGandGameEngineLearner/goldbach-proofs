import Mathlib
import Conjectures.ArxivProblems.PaleyJointWeights.Components
import Conjectures.ArxivProblems.PaleyJointWeights.Patterns
import Conjectures.ArxivProblems.PaleyJointWeights.Counting

/-!
# Recovering the common modes by pivots

Given a small set in the projective line, enlarge it by its rich circles.
A nonzero remainder over the field can be detected at an exclusive mark
of a circle of the right sign. This transfers the result to a space of
complex words while retaining all the prescribed zeros.
-/

/-!
# From bilinear components to circles

Invert about the prescribed point. Clearing the denominators leaves a
linear relation between the reciprocal and its conjugate. Two different
values suffice to recover a full affine line in this chart.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {x y z c u v : E} (D : OrderData E p)

open Polynomial Polynomial.Bivariate PaleyCurve

omit [Fintype E] [DecidableEq E] in
lemma bilinear {G : E[X][Y]} (hx : xdeg G = 1) (hy : G.natDegree = 1) :
    ∃ a b c d : E, (c ≠ 0 ∨ d ≠ 0) ∧
      ∀ x y : E, G.evalEval x y = a+b*x+(c+d*x)*y := by
  let s := G.coeff 0
  let t := G.coeff 1
  have hr (f : E[X]) (h : f.natDegree ≤ 1) (z : E) :
      f.eval z = f.coeff 0 + f.coeff 1*z := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le h)]
    simp [sum_range_succ]
  have hu : t.natDegree ≤ 1 := (coeff_bound G 1).trans hx.le
  have hv : s.natDegree ≤ 1 := (coeff_bound G 0).trans hx.le
  refine ⟨s.coeff 0,s.coeff 1,t.coeff 0,t.coeff 1,?_,?_⟩
  · by_contra! h
    have ht : t = 0 := by
      ext i
      rw [coeff_zero]
      by_cases hi : i ≤ 1
      · interval_cases i <;> tauto
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hg : G ≠ 0 := by intro h; simp [h] at hy
    exact (leadingCoeff_ne_zero.mpr hg) (by rw [leadingCoeff,hy]; exact ht)
  intro x y
  rw [← map_evalRingHom_eval,eval_eq_sum_range' (natDegree_map_le.trans_lt
    (Nat.lt_succ_of_le hy.le))]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one,
    coeff_map,coe_evalRingHom]
  rw [hr _ hv,hr _ hu]

include D

lemma linear_part {G : E[X][Y]} (hx : xdeg G = 1) (hy : G.natDegree = 1)
    (hz : Grid.atMark p G z = 0) :
    ∃ b c d : E, (c ≠ 0 ∨ d ≠ 0) ∧ ∀ x : E, x ≠ z → Grid.atMark p G x = 0 →
      b*((x-z)⁻¹)^p + c*(x-z)⁻¹ + d = 0 := by
  obtain ⟨a,b,c,d,hn,he⟩ := bilinear hx hy
  rw [Grid.atMark,he] at hz
  refine ⟨b+d*z^p,c+d*z,d,?_,?_⟩
  · by_cases hd : d = 0
    · exact Or.inl (by simpa [hd] using hn.resolve_right (not_not.mpr hd))
    exact Or.inr hd
  intro x hxh h
  rw [Grid.atMark,he] at h
  rw [inv_pow,D.sub]
  have h₁ := sub_ne_zero.mpr hxh
  have h₂ : x^p-z^p ≠ 0 := by rw [← D.sub]; exact pow_ne_zero _ h₁
  field_simp
  linear_combination h - hz

lemma translated {b c d : E} {S : Finset E}
    (hb : c ≠ 0 ∨ d ≠ 0) (hz : ∀ t ∈ S, b*((t-z)⁻¹)^p + c*(t-z)⁻¹ + d = 0)
    (hn : 1 < S.card) :
    ∃ u v : E, v ≠ 0 ∧ ∀ t ∈ S, z+(t-z)⁻¹ ∈ flat p u v := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hn
  let f (t : E) := (t-z)⁻¹
  let v := f x-f y
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h => hxy (sub_left_inj.mp (inv_injective h))
  have h (t : E) (ht : t ∈ S) : b*((f t)^p-(f y)^p) = -c*(f t-f y) := by
    dsimp only [f]
    linear_combination hz t ht - hz y hy
  have h₀ : b ≠ 0 := by
    intro he
    have hc := h x hx
    rw [he,zero_mul,eq_comm,mul_eq_zero,neg_eq_zero] at hc
    have hh := hz x hx
    simp only [he,hc.resolve_right hv,zero_mul,zero_add] at hh
    exact hb.elim (fun hn => hn (hc.resolve_right hv)) (fun hn => hn hh)
  have h₁ : b*v^(p-1) = -c := by
    apply mul_right_cancel₀ hv
    rw [mul_assoc,pow_sub_one_mul D.power.one_lt.ne_zero,
      show v = f x-f y from rfl,D.sub,h x hx]
  refine ⟨z+f y,v,hv,?_⟩
  intro t ht
  rw [flat_dir D hv,← D.sub,add_sub_add_left_eq_sub]
  apply mul_left_cancel₀ h₀
  rw [← mul_assoc,h₁,D.sub]
  exact (h t ht).symm

variable [Fact p.Prime] [CharP E p]

lemma through_bilinear {G : E[X][Y]} {S : Finset E}
    (hx : xdeg G = 1) (hy : G.natDegree = 1) (hz : Grid.atMark p G z = 0)
    (hs : Grid.Van p S G) (hn : 2 < S.card) :
    ∃ A, Circle p A ∧ some z ∈ A ∧ affine S ⊆ A := by
  obtain ⟨b,c,d,hb,he⟩ := linear_part D hx hy hz
  obtain ⟨u,v,hv,ht⟩ := translated D (z := z) hb (S := S.erase z)
    (fun t h => he t (mem_erase.mp h).1 (hs _ (mem_erase.mp h).2))
    (by rw [card_erase_eq_ite];split <;> omega)
  refine ⟨_,(line_circle D u hv).change (some z) D,?_,?_⟩
  · simp [flipAt]
  intro i hi
  obtain _|t := i
  · exact (none_affine hi).elim
  rw [mem_affine] at hi
  rw [in_chart,flipAt]
  split
  · exact end_completed
  exact in_completed.mpr (ht t (mem_erase.mpr ⟨by assumption,hi⟩))

lemma rich_off {w : Option E → E} {a : ℕ} (h : Law 0 w)
    (hz : w none = 0) (hc : (marks w).card < (a+1)^2) (hp : 30*a < p)
    {t : Option E} (ht : t ∈ marks w) :
    ∃ A, Circle p A ∧ t ∈ A ∧ p+1 ≤ (A ∩ marks w).card+6*a := by
  have hm := off_marks hz
  obtain _|x := t
  · exact ((marked _ _).mp ht hz).elim
  rw [← hm] at hc ht
  rw [card_affine] at hc
  obtain ⟨G,S,_,hx,hy,hs,hb,hg,he⟩ := Grid.through D hc hp (off_kernel hz h) (mem_affine.mp ht)
  obtain ⟨A,hA,ha,hs'⟩ := through_bilinear D hx hy he hg (by have := D.large; omega)
  refine ⟨A,hA,ha,le_trans hb (Nat.add_le_add_right ?_ _)⟩
  rw [← card_affine S,← hm]
  exact card_le_card (subset_inter hs' (Finset.map_subset_map.mpr hs))

/-- Intrinsic form of the residual rank and contact bound. -/
theorem rich {w : Option E → E} {a : ℕ} (h : Law 0 w)
    (hc : (marks w).card < (a+1)^2) (hp : 30*a < p)
    {t : Option E} (ht : t ∈ marks w) :
    ∃ A, Circle p A ∧ t ∈ A ∧ p+1 ≤ (A ∩ marks w).card+6*a := by
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show (marks w).card < (univ : Finset (Option E)).card by
      rw [card_univ,Fintype.card_option,D.size]
      nlinarith [Nat.pow_le_pow_left (by omega : a+1 ≤ p) 2])
  rw [marked,not_not] at hz
  have hz' : twist z w none = 0 := by simp [twist,hz]
  obtain ⟨A,hA,hx,hb⟩ := rich_off D (h.change z D) hz' (by rwa [twist_marks,chart_size]) hp
    (t := flipAt z t) (by rwa [twist_marks,in_chart,flip_twice])
  refine ⟨_,hA.change z D,(in_chart _ _).mpr hx,?_⟩
  rwa [twist_marks,← chart_size z (A ∩ _),chart_inter,chart_twice] at hb


end PaleyJoint
end

/-!
# Packing and private marks

A circle in the pool may miss a small number of points of the given set.
Its private marks avoid every other member, so a disjoint count still
bounds the total size of the pool.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {k : ℕ} {S : Finset (Option E)}
    {F : Finset (Finset (Option E))} {x : Option E}

def shadow {I : Type*} [DecidableEq I] (F : Finset (Finset I)) := F.biUnion id

@[simp] lemma mem_shadow {I : Type*} [DecidableEq I] {F : Finset (Finset I)} {x : I} :
    x ∈ shadow F ↔ ∃ A ∈ F, x ∈ A := mem_biUnion

def Family (p : ℕ) (F : Finset (Finset (Option E))) : Prop :=
  ∀ A ∈ F, Circle p A

lemma Family.volume (H : Family p F) : (shadow F).card ≤ F.card * (p+1) := by
  refine card_biUnion_le.trans ?_
  simp only [id_eq]
  rw [sum_congr rfl (fun i hi => (H i hi).size)]
  simp

lemma Family.cross (D : OrderData E p) (H : Family p F) (hA : Circle p A) (ha : A ∉ F) :
    (A ∩ shadow F).card ≤ 2*F.card := by
  rw [shadow,inter_biUnion]
  apply card_biUnion_le.trans
  refine le_trans (sum_le_sum fun i hi => hA.bound D (H i hi) (by rintro rfl;exact ha hi)) ?_
  simp [mul_comm]

lemma Family.erase (H : Family p F) (A : Finset (Option E)) : Family p (F.erase A) :=
  fun B hB => H B (mem_erase.mp hB).2

lemma Family.overlap (D : OrderData E p) (H : Family p F) (ha : A ∈ F) :
    (A ∩ shadow (F.erase A)).card ≤ 2*(F.card-1) := by
  have := (H.erase A).cross D (H A ha) (notMem_erase _ _)
  rwa [card_erase_of_mem ha] at this

lemma Family.available (D : OrderData E p) (H : Family p F) (ha : A ∈ F)
    (hs : 2*(F.card-1) < (A ∩ S).card) :
    ∃ x ∈ A, x ∈ S ∧ x ∉ shadow (F.erase A) := by
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card ((H.overlap D ha).trans_lt hs)
  obtain ⟨hx',hs'⟩ := mem_inter.mp hx
  exact ⟨x,hx',hs',fun h => hn (mem_inter.mpr ⟨hx',h⟩)⟩

def pool (p b : ℕ) (S : Finset (Option E)) : Finset (Finset (Option E)) := by
  classical
  exact univ.filter (fun A => Circle p A ∧ (A \ S).card ≤ b)

lemma in_pool {b : ℕ} : A ∈ pool p b S ↔ Circle p A ∧ (A \ S).card ≤ b := by
  classical
  simp [pool]

lemma pool_family (p b : ℕ) (S : Finset (Option E)) : Family p (pool p b S) :=
  fun _ h => (in_pool.mp h).1

lemma count_private (D : OrderData E p) {b : ℕ} (h : F ⊆ pool p b S)
    (hf : F.card = k+1) : (k+1)*(p+1) ≤ S.card + (k+1)*(b+2*k) := by
  let U (A : Finset (Option E)) := (A ∩ S) \ shadow (F.erase A)
  have hF : Family p F := fun _ ha => (in_pool.mp (h ha)).1
  have he (A : Finset (Option E)) (ha : A ∈ F) : p+1 ≤ (U A).card+(b+2*k) := by
    have hl := hF.overlap D ha
    rw [hf,Nat.add_sub_cancel] at hl
    have ht := card_le_card (show (A ∩ S) ∩ shadow (F.erase A) ⊆ A ∩ shadow (F.erase A) from
      fun _ hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩)
    have hw := card_sdiff_add_card_inter (A ∩ S) (shadow (F.erase A))
    have h₀ := card_sdiff_add_card_inter A S
    rw [(hF A ha).size] at h₀
    have h₁ := (in_pool.mp (h ha)).2
    unfold U
    omega
  have hd : (F : Set (Finset (Option E))).PairwiseDisjoint U := by
    intro A ha B hb hn
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_shadow.mpr
      ⟨B,mem_erase.mpr ⟨Ne.symm hn,hb⟩,(mem_inter.mp (mem_sdiff.mp hy).1).1⟩)
  have hs : F.biUnion U ⊆ S := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp (mem_sdiff.mp hi).1).2
  have ht := sum_le_sum he
  rw [sum_const,sum_add_distrib,sum_const,← card_biUnion hd,smul_eq_mul,smul_eq_mul,hf] at ht
  exact ht.trans (Nat.add_le_add_right (card_le_card hs) _)

lemma pool_small (D : OrderData E p) (H : Plenty k p) (hs : S.card ≤ k*(p+1)) :
    (pool p (slack k p) S).card ≤ k := by
  by_contra! h
  obtain ⟨F,hf,hc⟩ := le_card_iff_exists_subset_card.mp h
  have he := count_private D hf hc
  nlinarith [H.allowance]

lemma enlarge {b : ℕ} (h : F ⊆ pool p b S) :
    (S ∪ shadow F).card ≤ S.card + F.card*b := by
  let U (A : Finset (Option E)) := A \ S
  have hu : S ∪ shadow F ⊆ S ∪ F.biUnion U := by
    intro x hx
    by_cases hs : x ∈ S
    · exact mem_union_left _ hs
    obtain ⟨A,ha,hx'⟩ := mem_shadow.mp ((mem_union.mp hx).resolve_left hs)
    exact mem_union_right _ (mem_biUnion.mpr ⟨A,ha,mem_sdiff.mpr ⟨hx',hs⟩⟩)
  refine (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ((sum_le_sum (s := F)
    (fun _ ha => (in_pool.mp (h ha)).2)).trans ?_)
  simp

lemma pool_volume (H : Plenty k p) (hs : S.card ≤ k*(p+1))
    (h : F ⊆ pool p (slack k p) S) (hf : F.card ≤ k) :
    (S ∪ shadow F).card ≤ (k+1)*(p+1) := by
  have he := enlarge h
  have h₁ : F.card * slack k p ≤ (k+1)*(slack k p + 2*k) := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.succ_mul]
  have := H.allowance
  omega

lemma listed (D : OrderData E p) (F : Finset (Finset (Option E)))
    (h : F ⊆ pool p (slack k p) S) (hf : F.card ≤ k) (hA : Circle p A)
    {T : Finset (Option E)} (ht : T ⊆ S ∪ shadow F)
    (hm : p+1 ≤ (A ∩ T).card+6*scaleBound k p) :
    A ∈ pool p (slack k p) S := by
  by_cases ha : A ∈ F
  · exact h ha
  have hF : Family p F := fun _ hi => (in_pool.mp (h hi)).1
  have he := hF.cross D hA ha
  have hu : A ∩ T ⊆ (A ∩ S) ∪ (A ∩ shadow F) := by
    intro x hx
    obtain ⟨hx',hxt⟩ := mem_inter.mp hx
    rw [mem_union,mem_inter,mem_inter]
    exact or_iff_not_imp_left.mpr fun hn => ⟨hx',
      (mem_union.mp (ht hxt)).resolve_left fun ht' => hn ⟨hx',ht'⟩⟩
  refine in_pool.mpr ⟨hA,?_⟩
  have := (card_le_card hu).trans (card_union_le _ _)
  have hh := card_sdiff_add_card_inter A S
  rw [hA.size] at hh
  unfold slack
  omega


end PaleyJoint
end

/-!
# Recovering the sign

After subtracting a standard mode a positive proportion of missing
entries makes its entire line unnecessary. The value at infinity then
identifies the original sign.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {k : ℕ} {S : Finset (Option E)}
    {F : Finset (Finset (Option E))} {x : Option E}

variable [Fact p.Prime] [CharP E p] (D : OrderData E p) (H : Plenty k p)
    {w : Option E → E}

include D H

lemma concentration (hw : Law 0 w) (hf : Family p F) (hc : F.card ≤ k)
    (ha : Circle p A) (hz : marks w ⊆ A ∪ shadow F)
    (hmiss : 6*scaleBound k p < (A \ marks w).card) : marks w ⊆ shadow F := by
  let G := insert A F
  have hg : Family p G := by
    intro B hB
    rcases mem_insert.mp hB with rfl|h₁
    · exact ha
    exact hf B h₁
  have hu : G.card ≤ k+1 := (card_insert_le _ _).trans (by omega)
  have ht : marks w ⊆ shadow G := by simpa [G,shadow,biUnion_insert] using hz
  have hv := (card_le_card ht).trans (hg.volume.trans (Nat.mul_le_mul_right _ hu))
  intro x hx
  by_contra h
  obtain ⟨B,hB,hx',hr⟩ := rich D hw (hv.trans_lt (Plenty.support k p)) (by have := H.rough; omega) hx
  have hb : B ∈ G := by
    by_contra h₀
    have hh := hg.cross D hB h₀
    have := card_le_card (show B ∩ marks w ⊆ B ∩ shadow G from
      fun _ hz' => mem_inter.mpr ⟨(mem_inter.mp hz').1,ht (mem_inter.mp hz').2⟩)
    have := H.rough
    omega
  rcases mem_insert.mp hb with rfl|h₁
  · have h₂ := card_sdiff_add_card_inter B (marks w)
    rw [hB.size] at h₂
    omega
  exact h (mem_shadow.mpr ⟨B,h₁,hx'⟩)

omit H in
lemma on_parallel (hw : Reduced p e w) {c v d x : E} (hd : d ≠ 0) (hs : quadraticChar E d = -e)
    (hz : marks w ⊆ completed p c v ∪ shadow F)
    (ht : ∀ y ∈ flat p x d, (y ∈ flat p c v → x = y) ∧ ∀ A ∈ F, some y ∉ A) :
    w (some x) = (e:E)*w none := by
  rw [← hw.sum_line D x hd hs,sum_eq_single x]
  · intro y hy hne
    by_contra hn
    have h := hz ((marked _ _).mpr hn)
    rcases mem_union.mp h with h|h
    · exact hne ((ht y hy).1 (in_completed.mp h)).symm
    obtain ⟨A,hA,ha⟩ := mem_shadow.mp h
    exact (ht y hy).2 A hA ha
  intro h
  exact (h ((flat_iff hd).mpr (by rw [sub_self,zero_div,zero_pow D.power.one_lt.ne_zero]))).elim

/-- At an exclusive point at infinity the weight forces both the sign and
all other exclusive entries of this line. -/
lemma forced_line (hw : Reduced p e w) (he : PM e) (hn : w none ≠ 0)
    (hf : Family p F) (hc : F.card ≤ k) (ha : none ∉ shadow F)
    {c v : E} (hv : v ≠ 0) (hz : marks w ⊆ completed p c v ∪ shadow F) :
    HasMode p e (completed p c v) ∧
      ∀ t ∈ completed p c v, t ∉ shadow F → w t ≠ 0 := by
  obtain ⟨hp,hr⟩ := H.projection hc
  have hF : ∀ A ∈ F, none ∉ A := fun A hA h' => ha (mem_shadow.mpr ⟨A,hA,h'⟩)
  obtain ⟨d,hd,hs,T,hT,ht,hp'⟩ := avoiding D hf hF c hv he hp hr
  let g := standard p c v
  let b := (e:E)*w none
  let z := fun x => w x - b * (g x:E)
  have hg : Mode p (quadraticChar E v) g := standard_mode D c hv
  have hm : marks g = completed p c v := standard_marks p c hv
  have h₀ : marks z ⊆ completed p c v ∪ shadow F := by
    intro x hx
    by_cases hy : x ∈ marks w
    · exact hz hy
    apply mem_union_left
    rw [← hm,marked]
    rw [marked,not_not] at hy
    rw [marked] at hx
    intro h₁
    exact hx (by simp [z,h₁,hy])
  have h₁ : affine T ⊆ completed p c v \ marks z := by
    intro t h
    cases t with
    | none => exact (none_affine h).elim
    | some x =>
      rw [mem_affine] at h
      have hy := on_parallel D hw hd hs hz (hp' x h)
      refine mem_sdiff.mpr ⟨in_completed.mpr (hT h),?_⟩
      simp [z,b,g,standard,hT h,hy]
  have h₂ := concentration D H (hw.kernel.diff hg.kernel b) hf hc (line_circle D c hv) h₀
    (lt_of_lt_of_le (by rwa [card_affine]) (card_le_card h₁))
  have h₃ (x : Option E) (hx : x ∉ shadow F) : w x = b*(g x:E) :=
    sub_eq_zero.mp (by
      change z x = 0
      by_contra hx'
      exact hx (h₂ ((marked _ _).mpr hx')))
  have hsign : quadraticChar E v = e := by
    have h₄ := h₃ none ha
    have h₅ : (quadraticChar E v:E) = (e:E) := by
      change w none = (e:E)*w none*(quadraticChar E v:E) at h₄
      apply mul_left_cancel₀ (mul_ne_zero he.cast_ne hn)
      rw [← h₄,mul_right_comm,← Int.cast_mul,he.sq,Int.cast_one,one_mul]
    have hpm : PM (quadraticChar E v) := quadraticChar_dichotomy hv
    have hne := two_ne D
    rcases hpm with h'|h' <;> rcases he with rfl|rfl <;> rw [h'] at h₅ ⊢
    · exfalso
      apply hne
      push_cast at h₅
      linear_combination h₅
    · exfalso
      apply hne
      push_cast at h₅
      linear_combination -h₅
  refine ⟨⟨g,hsign ▸ hg,hm⟩,?_⟩
  intro t ht' hn'
  rw [h₃ t hn']
  rw [← hm,marked] at ht'
  exact mul_ne_zero (mul_ne_zero he.cast_ne hn) (hg.signed _ ht').cast_ne

end PaleyJoint
end

/-!
# Projective pivots

All coordinates are controlled at once. Choose the pool using the input
set alone and allow the remainder to spread onto this whole pool. Its
integer relations still force nonvanishing at a pivot.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {k : ℕ} {S : Finset (Option E)}
    {F : Finset (Finset (Option E))} {x : Option E}

variable [Fact p.Prime] [CharP E p] (D : OrderData E p) (H : Plenty k p)
    {w : Option E → E}

include D H

theorem forced_circle (hw : Reduced p e w) (he : PM e)
    (hf : Family p F) (hc : F.card ≤ k) (ha : A ∈ F)
    (hz : marks w ⊆ shadow F)
    (hx : x ∈ A) (hex : x ∉ shadow (F.erase A)) (hn : w x ≠ 0) :
    HasMode p e A ∧ ∀ t ∈ A, t ∉ shadow (F.erase A) → w t ≠ 0 := by
  let G := (F.erase A).image (chart x)
  have hg : Family p G := by
    intro B hb
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hb
    exact ((hf.erase A) C hC).change x D
  have hvol : G.card ≤ k := card_image_le.trans (card_erase_le.trans hc)
  have hmem (z : Option E) : z ∈ shadow G ↔ flipAt x z ∈ shadow (F.erase A) := by
    simp [G,mem_shadow]
  have h₀ : none ∉ shadow G := by rwa [hmem,flip_none]
  obtain ⟨c,v,hv,hL⟩ := ((hf _ ha).change x D).line D (by rwa [in_chart,flip_none])
  have ht : marks (twist x w) ⊆ completed p c v ∪ shadow G := by
    intro y hy
    rw [twist_marks,in_chart] at hy
    obtain ⟨B,hB,hB'⟩ := mem_shadow.mp (hz hy)
    rw [mem_union,← hL,hmem,in_chart]
    by_cases heq : B = A
    · exact Or.inl (heq ▸ hB')
    exact Or.inr (mem_shadow.mpr ⟨B,mem_erase.mpr ⟨heq,hB⟩,hB'⟩)
  have hn' : twist x w none ≠ 0 := by
    rw [twist,flip_none]
    exact mul_ne_zero (multiplier_pm _ _).cast_ne hn
  obtain ⟨hl,he'⟩ := forced_line D H (hw.change x D) he hn' hg hvol h₀ hv ht
  rw [← hL] at hl he'
  have h := hl.change x D
  rw [chart_twice] at h
  refine ⟨h,?_⟩
  intro t ht' ht₀ heq
  exact he' (flipAt x t) (by rwa [in_chart,flip_twice]) (by rwa [hmem,flip_twice])
    (by rw [twist,flip_twice,heq,mul_zero])

/-- Enlarging a small set by its own pool preserves a common list of
possible circles for every nonzero element of the reduced kernel. -/
lemma belongs (hs : S.card ≤ k*(p+1)) (hw : Law 0 w)
    (hz : marks w ⊆ S ∪ shadow (pool p (slack k p) S)) (hx : x ∈ marks w) :
    ∃ A ∈ pool p (slack k p) S, x ∈ A ∧ p+1 ≤ (A ∩ marks w).card + 6*scaleBound k p := by
  have hv := pool_small D H hs
  have he := (card_le_card hz).trans (pool_volume H hs Subset.rfl hv)
  obtain ⟨A,hA,ha,hb⟩ := rich D hw (he.trans_lt (Plenty.support k p)) (by have := H.rough;omega) hx
  exact ⟨A,listed D _ Subset.rfl hv hA hz hb,ha,hb⟩

/-- Vanishing at one private point on each circle with the required sign
rules out any nonzero reduced word in the enlarged support. -/
lemma no_remainder (hs : S.card ≤ k*(p+1)) (hw : Reduced p e w) (he : PM e)
    (hz : marks w ⊆ S ∪ shadow (pool p (slack k p) S))
    (hpiv : ∀ A ∈ pool p (slack k p) S, HasMode p e A →
      ∃ z ∈ A, z ∉ shadow ((pool p (slack k p) S).erase A) ∧ w z = 0) : w = 0 := by
  by_contra hn
  let L := pool p (slack k p) S
  have hv : L.card ≤ k := pool_small D H hs
  have hl : Family p L := pool_family _ _ _
  have hc : marks w ⊆ shadow L := by
    intro x hx
    obtain ⟨A,hA,ha,_⟩ := belongs D H hs hw.kernel hz hx
    exact mem_shadow.mpr ⟨A,hA,ha⟩
  obtain ⟨x,hx⟩ := has_mark hn
  obtain ⟨A,hA,_,hr⟩ := belongs D H hs hw.kernel hz hx
  obtain ⟨t,ht,ht',ht₀⟩ := hl.available D hA
    (S := marks w) (by have := H.rough; omega)
  obtain ⟨hg,hex⟩ := forced_circle D H hw he hl hv hA hc ht ht₀ ((marked _ _).mp ht')
  obtain ⟨z,hz₁,hz₂,hz₃⟩ := hpiv A hA hg
  exact hex z hz₁ hz₂ hz₃

lemma uniqueness (hs : S.card ≤ k*(p+1)) {f : Option E → ℂ}
    (hf : Eigen p e f) (he : PM e)
    (hz : marks f ⊆ S ∪ shadow (pool p (slack k p) S))
    (hpiv : ∀ A ∈ pool p (slack k p) S, HasMode p e A →
      ∃ z ∈ A, z ∉ shadow ((pool p (slack k p) S).erase A) ∧ f z = 0) : f = 0 := by
  by_contra hn
  obtain ⟨w,hn',hw,hsub⟩ := transfer D he hf hn
  refine hn' (no_remainder D H hs hw he (hsub.trans hz) ?_)
  intro A hA ha
  obtain ⟨z,hz₁,hz₂,hz₃⟩ := hpiv A hA ha
  refine ⟨z,hz₁,hz₂,?_⟩
  by_contra hx
  exact (marked _ _).mp (hsub ((marked _ _).mpr hx)) hz₃

end PaleyJoint
end

/-!
# Lifting to a common list of generators

Choose a point of the original support on each usable circle, private
even among the circles of the other sign. These pivots simultaneously
determine every column, so no generic choices of coefficients are needed.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {ι : Type*} [Fintype ι] {k r : ℕ} {f : Option E → Fin r → ℂ}
    {g : ι → Option E → ℤ} {a : ι → Fin r → ℂ}

variable [Fact p.Prime] [CharP E p] (D : OrderData E p) (H : Plenty k p)

include D H

omit [Fact p.Prime] [CharP E p] in
lemma private_point (hs : (marks f).card ≤ k*(p+1))
    (ha : A ∈ pool p (slack k p) (marks f)) :
    ∃ x ∈ A, x ∈ marks f ∧ x ∉ shadow ((pool p (slack k p) (marks f)).erase A) := by
  have he := pool_small D H hs
  refine (pool_family _ _ _).available D ha ?_
  have ht := card_sdiff_add_card_inter A (marks f)
  obtain ⟨hc,hb⟩ := in_pool.mp ha
  rw [hc.size] at ht
  have := H.rough
  unfold slack at hb
  omega

/-- Scalar uniqueness applied to a simultaneous interpolation. The list
of candidate circles includes all signs, while the modes subtracted
from the word have only its own sign. -/
theorem express {z : ι → Option E} (hf : Lives p e f) (he : PM e) (hs : (marks f).card ≤ k*(p+1))
    (hg : ∀ i, Mode p e (g i))
    (hl : ∀ i, marks (g i) ∈ pool p (slack k p) (marks f))
    (hfull : ∀ A ∈ pool p (slack k p) (marks f), HasMode p e A → ∃ i, marks (g i) = A)
    (hp : ∀ i, mix g a (z i) = f (z i))
    (hz : ∀ i, z i ∈ marks (g i) ∧
      z i ∉ shadow ((pool p (slack k p) (marks f)).erase (marks (g i)))) :
    f = mix g a := by
  funext x j
  let d := fun y => f y j - mix g a y j
  have hd : Eigen p e d := by
    simpa only [one_mul] using (Law.diff (hf j) (mix_lives hg a j) 1)
  have hm : marks d ⊆ marks f ∪ shadow (pool p (slack k p) (marks f)) := by
    intro y hy
    by_cases h₀ : y ∈ marks f
    · exact mem_union_left _ h₀
    apply mem_union_right
    by_contra h₁
    have hv : mix g a y = 0 := by
      refine sum_eq_zero fun i _ => ?_
      have h : g i y = 0 := by
        by_contra h
        exact h₁ (mem_shadow.mpr ⟨_,hl i,(marked _ _).mpr h⟩)
      rw [h,Int.cast_zero,zero_smul]
    rw [marked,not_not] at h₀
    exact (marked _ _).mp hy (by simp [d,h₀,hv])
  have h₁ : d = 0 := by
    refine uniqueness D H hs hd he hm ?_
    intro A hA hm'
    obtain ⟨i,rfl⟩ := hfull A hA hm'
    exact ⟨z i,(hz i).1,(hz i).2,by simp [d,hp i]⟩
  exact sub_eq_zero.mp (congrFun h₁ x)

theorem lifting (hf : Lives p e f) (he : PM e) (hs : (marks f).card ≤ k*(p+1))
    (hn : Needs p e k f) :
    ∃ (g : Fin k → Option E → ℤ) (a : Fin k → Fin r → ℂ),
      (∀ i, Mode p e (g i)) ∧ Function.Injective (fun i => marks (g i)) ∧
      (∀ i, a i ≠ 0) ∧ f = mix g a := by
  classical
  let U := pool p (slack k p) (marks f)
  let F := U.filter (HasMode p e)
  have hh (i : F) : i.val ∈ U ∧ HasMode p e i.val := mem_filter.mp i.property
  choose h hm hm' using fun i => (hh i).2
  choose z hz ht ho using fun i => private_point D H hs (hh i).1
  let a := fun i => (h i (z i):ℂ) • f (z i)
  have hp (i : F) : mix h a (z i) = f (z i) := by
    have h₀ : h i (z i) ≠ 0 := (marked _ _).mp (by rw [hm']; exact hz i)
    rw [alone h a i]
    · exact scale_pm ((hm i).signed _ h₀) _
    intro j hj
    by_contra hg
    exact ho i (mem_shadow.mpr ⟨j,mem_erase.mpr ⟨fun h' => hj (Subtype.ext h'),(hh j).1⟩,
      by rw [← hm' j]; exact (marked _ _).mpr hg⟩)
  have heq : f = mix h a := by
    refine express D H hf he hs hm (fun i => ?_) ?_ hp ?_
    · rw [hm'];exact (hh i).1
    · exact fun A ha hA => ⟨⟨A,mem_filter.mpr ⟨ha,hA⟩⟩,hm' _⟩
    intro i
    rw [hm']
    exact ⟨hz i,ho i⟩
  have hc : Fintype.card F = k := by
    refine le_antisymm ?_ (enough hm heq hn)
    rw [Fintype.card_coe]
    exact (card_filter_le _ _).trans (pool_small D H hs)
  let φ := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨h ∘ φ,a ∘ φ,fun i => hm _,?_,?_,?_⟩
  · intro i j ht'
    change marks (h (φ i)) = marks (h (φ j)) at ht'
    rw [hm',hm'] at ht'
    exact φ.injective (Subtype.ext ht')
  · intro i
    have hx : h (φ i) (z (φ i)) ≠ 0 := (marked _ _).mp (by rw [hm'];exact hz _)
    exact smul_ne_zero ((hm _).signed _ hx).cast_ne ((marked _ _).mp (ht _))
  rw [heq]
  funext x
  exact (Equiv.sum_comp φ (fun i => (h i x:ℂ) • a i)).symm

end PaleyJoint
end
