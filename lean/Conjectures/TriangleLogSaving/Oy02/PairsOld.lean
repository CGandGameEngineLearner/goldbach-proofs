import Conjectures.TriangleLogSaving.Oy02.Listing
import Conjectures.TriangleLogSaving.Oy02.Defs

/- The inverse and the old-pair classification come from OU01 and OV02.
The determinant test below adapts the private lemmas in OU02.Rank. -/
namespace OYPair
open Finset PairErasure OV2
open OU02 (coef value z_ne_zero)
open scoped Classical

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem pairing {C : Finset ℕ} (hs : C ⊆ D) (i : ℕ) :
    (value C i : ℝ) =
      ∑ x ∈ D, if x ∈ C then -Rank.coeff x i else Rank.coeff x i := by
  have e (x : ℕ) : (coef x i : ℝ) = Rank.coeff x i := by
    simp [coef, Rank.coeff]
  have ep (x : ℕ) : (if x ∈ C then -Rank.coeff x i else Rank.coeff x i) =
      Rank.coeff x i - 2 * (if x ∈ C then Rank.coeff x i else 0) := by
    split <;> ring
  have hd : D.filter (fun x => x ∈ C) = C := by
    ext x
    rw [mem_filter, and_iff_right_of_imp (fun h => hs h)]
  unfold value
  push_cast
  simp only [ep, sum_sub_distrib, ← mul_sum, ← sum_filter, hd, e]
  rfl

/- After erasing two rows, the old relation and the new measurement give
    two equations in the two omitted readings. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem equations {C : Finset ℕ} (hs : C ⊆ D)
    {i j : ℕ} (hi : i ∈ fam) (hj : j ∈ fam) (hne : i ≠ j)
    {d : ℕ → ℝ} (hd : ∀ U ∈ M \ {row i,row j}, obs U d = 0) :
    (z 171 i : ℝ) * PairErasure.lin d i + (z 171 j : ℝ) * PairErasure.lin d j = 0 ∧
    (value C i : ℝ) * PairErasure.lin d i + (value C j : ℝ) * PairErasure.lin d j =
      330254320 * obs C d := by
  have pair (f : ℕ → ℝ) :
      ∑ q ∈ PairErasure.I, f q * PairErasure.lin d q =
        f i * PairErasure.lin d i + f j * PairErasure.lin d j := by
    have sub : ({i,j} : Finset ℕ) ⊆ PairErasure.I := by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact fam_sub hi
      · exact fam_sub hj
    rw [← sum_subset sub (by
      intro q hq hnq
      simp only [mem_insert,mem_singleton,not_or] at hnq
      have hq' : PairErasure.lin d q = 0 := by
        apply hd (row q)
        exact mem_sdiff.mpr ⟨mem_image_of_mem _ hq, by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun e => hnq.1 (inj hq (fam_sub hi) e),
            fun e => hnq.2 (inj hq (fam_sub hj) e)⟩⟩
      rw [hq',mul_zero]),sum_pair hne]
  constructor
  · rw [← pair (fun q => (z 171 q : ℝ))]
    exact relation d (show 171 ∈ checks by decide)
  rw [pairing hs, pairing hs, sum_mul, sum_mul, ← sum_add_distrib]
  change _ = 330254320 * ∑ x ∈ D, if x ∈ C then -d x else d x
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  have hx' : x ∈ PairErasure.I :=
    mem_range.mpr (Nat.lt_trans (mem_range.mp hx) (by decide : 171 < 181))
  have hr := Rank.recover d hx'
  rw [pair (Rank.coeff x), ite_eq_left (show x ∈ PairErasure.D from hx)] at hr
  by_cases h : x ∈ C
  · simp only [ite_eq_left h, neg_mul, mul_neg, ← neg_add, hr]
  · simp only [ite_eq_right h, hr]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem determinant {a b c d x y w : ℝ} (hb : b ≠ 0) (hx : x ≠ 0)
    (h : a*x+b*y=0) (h' : c*x+d*y=330254320*w) :
    w = 0 ↔ c*b=d*a := by
  have h'' : (c*b-d*a)*x = (330254320*b)*w := by
    linear_combination b*h' - d*h
  rw [← sub_eq_zero (a := c*b) (b := d*a)]
  constructor
  · intro hw
    exact (mul_eq_zero.mp (h''.trans (by rw [hw, mul_zero]))).resolve_right hx
  · intro he
    exact (mul_eq_zero.mp (h''.symm.trans (by rw [he, zero_mul]))).resolve_left
      (mul_ne_zero (by norm_num) hb)

/- On any nonzero vector surviving the old pair, a new cut vanishes
    precisely when the corresponding two ratios coincide. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem obs_iff {C : Finset ℕ} (hs : C ⊆ D)
    {i j : ℕ} (hi : i ∈ fam) (hj : j ∈ fam) (hne : i ≠ j)
    {d : ℕ → ℝ} (hd : ∀ U ∈ M \ {row i,row j}, obs U d = 0)
    (hn : ¬ ∀ x ∈ D, d x = 0) :
    obs C d = 0 ↔ value C i * z 171 j = value C j * z 171 i := by
  have hxi : PairErasure.lin d i ≠ 0 := by
    intro h
    apply hn
    apply single (row j) (mem_image_of_mem _ (fam_sub hj)) d
    intro U hU
    obtain ⟨hne',hm⟩ := mem_erase.mp hU
    by_cases e : U = row i
    · subst U
      exact h
    exact hd U (mem_sdiff.mpr ⟨hm,by simp [e,hne']⟩)
  obtain ⟨h,h'⟩ := equations hs hi hj hne hd
  rw [determinant (by exact_mod_cast z_ne_zero hj) hxi h h']
  norm_cast

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem coreRows : F.B = core.image row := by
  change old.image F.r = _
  rw [← relabel.1, image_image]
  have he : ∀ i ∈ core, F.code (label i) = code i := by decide +kernel
  apply image_congr
  intro i hi
  change F.r (label i) = row i
  unfold F.r row
  rw [he i hi]
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem original : F.OX.M₀ = M := by
  unfold F.OX.M₀
  rw [coreRows]
  change core.image row ∪ H = M
  rw [← extra_rows, ← image_union, cover]
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem pair28 : ({F.r 28, F.r 29} : Finset (Finset ℕ)) = pack (28,29) := by
  have h : F.code 28 = code 28 ∧ F.code 29 = code 29 := by decide +kernel
  unfold F.r
  rw [h.1,h.2]
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def modes := edges.filter fun p => p.2 < 169

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem modes_old {p : ℕ × ℕ} (hp : p ∈ edges) :
    p ∈ modes ↔ pack p ⊆ F.B := by
  obtain ⟨hi,hj,hij,_⟩ := (edge_iff (i:=p.1) (j:=p.2)).mp hp
  rw [modes,mem_filter,and_iff_right hp,coreRows]
  constructor
  · intro h
    exact insert_subset_iff.mpr ⟨mem_image_of_mem _ (mem_range.mpr (lt_trans hij h)),
      singleton_subset_iff.mpr (mem_image_of_mem _ (mem_range.mpr h))⟩
  · intro h
    obtain ⟨q,hq,eq⟩ := mem_image.mp (h (mem_insert_of_mem (mem_singleton_self _)))
    have hq' : q ∈ I := mem_range.mpr (lt_trans (mem_range.mp hq) (by decide : 169 < 181))
    exact (inj hq' (fam_sub hj) eq) ▸ (mem_range.mp hq : q < 169)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def quiet (p : ℕ × ℕ) (C : Finset ℕ) : Prop :=
  (∑ x ∈ C, coef x p.1) * z 171 p.2 = (∑ x ∈ C, coef x p.2) * z 171 p.1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
instance (p : ℕ × ℕ) (C : Finset ℕ) : Decidable (quiet p C) := by
  unfold quiet
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem quiet_iff {p : ℕ × ℕ} (hp : p ∈ edges) {C : Finset ℕ} (hs : C ⊆ D)
    {w v : ℕ → ℝ} (hne : ¬ F.OX.eqD w v) (hf : F.OX.diff M w v = pack p) :
    quiet p C ↔ obs C w = obs C v := by
  obtain ⟨hi,hj,hij,_⟩ := (edge_iff (i:=p.1) (j:=p.2)).mp hp
  let d := fun x => w x - v x
  have hn : ¬ ∀ x ∈ D, d x = 0 := fun h => hne fun x hx => sub_eq_zero.mp (h x hx)
  have hd : ∀ U ∈ M \ {row p.1,row p.2}, obs U d = 0 := by
    intro U hu
    obtain ⟨hm,no⟩ := mem_sdiff.mp hu
    change obs U (fun x => w x - v x) = 0
    rw [obs_minus,sub_eq_zero]
    by_contra hh
    apply no
    change U ∈ pack p
    rw [← hf]
    exact mem_filter.mpr ⟨hm,hh⟩
  rw [← sub_eq_zero, ← obs_minus, obs_iff hs hi hj hij.ne hd hn]
  unfold quiet value
  rw [OU02.total_zero hi,OU02.total_zero hj,zero_sub,zero_sub,neg_mul,neg_mul,neg_inj,
    mul_assoc,mul_assoc]
  constructor <;> intro h <;> linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem restrict_diff {T S : Finset (Finset ℕ)} {w v : ℕ → ℝ}
    (hf : F.OX.diff (M ∪ T) w v = S) (hs : S ⊆ M) : F.OX.diff M w v = S := by
  ext C
  constructor
  · intro h
    obtain ⟨hc,ne⟩ := mem_filter.mp h
    rw [← hf]
    exact mem_filter.mpr ⟨mem_union_left _ hc,ne⟩
  · intro h
    have hc := hs h
    rw [← hf] at h
    exact mem_filter.mpr ⟨hc,(mem_filter.mp h).2⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem extend {T : Finset (Finset ℕ)} (ht : ∀ C ∈ T, F.small C) :
    F.OX.together T = (modes.filter fun p => ∀ C ∈ T, quiet p C).image pack := by
  unfold F.OX.together
  rw [original]
  ext S
  constructor
  · intro h
    obtain ⟨hs,w,v,hw,hv,hn,he,hf⟩ := mem_filter.mp h
    have sub := (mem_powersetCard.mp hs).1
    have sub' : S ⊆ M := by
      rw [← original]
      exact sub.trans (subset_union_left)
    have hr := restrict_diff hf sub'
    have ho : S ∈ oldflip := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨sub',(mem_powersetCard.mp hs).2⟩,
        w,v,hw,hv,hn,(fun C hc => he C (mem_union_left _ hc)),hr⟩
    rw [listing] at ho
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ho
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨(modes_old hp).mpr sub,?_⟩,rfl⟩
    intro C hc
    apply (quiet_iff hp (ht C hc).1 hn hr).mpr
    by_contra hne
    apply (ht C hc).2.1
    apply sub
    rw [← hf]
    exact mem_filter.mpr ⟨mem_union_right _ hc,hne⟩
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hq⟩ := mem_filter.mp hp
    have pe : p ∈ edges := (mem_filter.mp hm).1
    have ho : pack p ∈ oldflip := listing.symm ▸ mem_image_of_mem pack pe
    obtain ⟨hc,w,v,hw,hv,hn,he,hf⟩ := mem_filter.mp ho
    have eq (C : Finset ℕ) (hC : C ∈ T) : F.lin C w = F.lin C v :=
      (quiet_iff pe (ht C hC).1 hn hf).mp (hq C hC)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(modes_old pe).mp hm,
      (mem_powersetCard.mp hc).2⟩,w,v,hw,hv,hn,?_,?_⟩
    · intro C hC
      rcases mem_union.mp hC with h | h
      · exact he C h
      · rw [eq C h]
    · change F.OX.diff M w v = pack p at hf
      rw [← hf]
      ext C
      simp only [F.OX.diff,mem_filter,mem_union]
      exact ⟨fun h => ⟨h.1.resolve_right (fun hc => h.2 (eq C hc)), h.2⟩,
        fun h => ⟨Or.inl h.1,h.2⟩⟩

end OYPair
