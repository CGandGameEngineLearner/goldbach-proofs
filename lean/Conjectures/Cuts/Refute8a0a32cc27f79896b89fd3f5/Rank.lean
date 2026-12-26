import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Row
import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Vectors

namespace OT03
open Finset

/- Four independent directions on the 171 points. With the two
   measurements at rows 131, 133 erased, all original readings vanish
   on every linear combination of these directions. -/
noncomputable def loc (u : Fin 4 → ℝ) (x : ℕ) : ℝ :=
  ∑ i : Fin 4, (vec i.val x : ℝ) * u i

private def component (C : Finset ℕ) (i : ℕ) : ℤ := ∑ x ∈ C, vec i x
private def pack (f : ℕ → ℤ) : ℤ :=
  f 0 + 65536 * f 1 + 65536^2 * f 2 + 65536^3 * f 3

private theorem pack_eq (C : Finset ℕ) : pack (component C) = total C := by
  simp only [pack, component, total, coeff, sum_add_distrib, ← mul_sum]

private theorem bounded {C : Finset ℕ} (hc : C ⊆ D) (i : ℕ) :
    |component C i| ≤ 21888 := by
  have hb (x : ℕ) : |vec i x| ≤ 128 := by
    unfold vec
    apply abs_le.mpr
    omega
  have hcard : C.card ≤ 171 := (card_le_card hc).trans_eq (card_range 171)
  calc
    _ ≤ ∑ x ∈ C, |vec i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ C, (128 : ℤ) := sum_le_sum fun x _ => hb x
    _ ≤ 21888 := by rw [sum_const,nsmul_eq_mul]; omega

private theorem unpack {f g : ℕ → ℤ}
    (hf : ∀ i, |f i| ≤ 21888) (hg : ∀ i < 4, |g i| ≤ 128)
    (e : pack f = pack g) (i : Fin 4) : f i.val = g i.val := by
  have bound (j : ℕ) (hj : j < 4) : |f j - g j| < 65536 := by
    have a := abs_le.mp (hf j)
    have b := abs_le.mp (hg j hj)
    rw [abs_lt]
    omega
  have isolate {x y : ℤ} (hx : |x| < 65536) (he : x + 65536*y = 0) :
      x = 0 ∧ y = 0 := by
    rw [abs_lt] at hx
    omega
  have he : f 0 - g 0 + 65536 * (f 1 - g 1 + 65536 *
      (f 2 - g 2 + 65536 * (f 3 - g 3))) = 0 := by
    unfold pack at e
    linear_combination e
  obtain ⟨h0,h⟩ := isolate (bound 0 (by decide)) he
  obtain ⟨h1,h⟩ := isolate (bound 1 (by decide)) h
  obtain ⟨h2,h3⟩ := isolate (bound 2 (by decide)) h
  fin_cases i <;> exact sub_eq_zero.mp (by assumption)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem balanced : ∀ i ∈ range 4, component D i = 0 := by decide +kernel

private noncomputable def reading (f : ℕ → ℤ) (u : Fin 4 → ℝ) : ℝ :=
  -2 * ∑ i : Fin 4, (f i.val : ℝ) * u i

private theorem reading_eq {C : Finset ℕ} (hc : C ⊆ D) (u : Fin 4 → ℝ) :
    lin C (loc u) = reading (component C) u := by
  have h (s : Finset ℕ) :
      ∑ x ∈ s, loc u x = ∑ i : Fin 4, (component s i.val : ℝ) * u i := by
    unfold loc component
    rw [sum_comm]
    simp only [Int.cast_sum,sum_mul]
  have hD : ∑ x ∈ D, loc u x = 0 := by
    rw [h]
    exact sum_eq_zero fun i _ => by rw [balanced i.val (mem_range.mpr i.isLt), Int.cast_zero,zero_mul]
  have e (x : ℕ) : (if x ∈ C then -loc u x else loc u x) =
      loc u x - 2 * (if x ∈ C then loc u x else 0) := by
    split <;> ring
  have hs : D.filter (fun x => x ∈ C) = C := by
    ext x
    rw [mem_filter,and_iff_right_of_imp (fun h => hc h)]
  change (∑ x ∈ D, if x ∈ C then -loc u x else loc u x) = _
  simp only [e, sum_sub_distrib, ← mul_sum, ← sum_filter, hs, hD, h C, reading,
    zero_sub, neg_mul]

private theorem read_pack {C : Finset ℕ} (hc : C ⊆ D)
    {f : ℕ → ℤ} (hf : ∀ i < 4, |f i| ≤ 128)
    (e : total C = pack f) (u : Fin 4 → ℝ) :
    lin C (loc u) = reading f u := by
  rw [reading_eq hc]
  unfold reading
  congr 1
  exact sum_congr rfl fun i _ => by rw [unpack (bounded hc) hf ((pack_eq C).trans e) i]

theorem blank {C : Finset ℕ} (hs : C ⊆ D) (h : total C = 0) (u : Fin 4 → ℝ) :
    lin C (loc u) = 0 := by
  rw [read_pack hs (f := fun _ => 0) (by intros; norm_num) (by simp [pack,h])]
  simp [reading]

private theorem targets_lt : ∀ k ∈ range 32, ∀ i ∈ range 4, |target k i| ≤ 128 := by
  decide +kernel

private theorem color_iff {C : Finset ℕ} (hc : C ⊆ D) {k : ℕ} (hk : k < 32)
    (a : color C k) (u : Fin 4 → ℝ) :
    lin C (loc u) = 0 ↔ reading (target k) u = 0 := by
  have b (i : ℕ) (hi : i < 4) :=
    targets_lt k (mem_range.mpr hk) i (mem_range.mpr hi)
  rcases a with h|h
  · rw [read_pack hc b h]
  · have e : total C = pack (fun i => -target k i) := by
      rw [h]
      unfold stripe pack
      ring
    rw [read_pack hc (fun i hi => by simpa only [abs_neg] using b i hi) e]
    simp only [reading, Int.cast_neg, neg_mul, sum_neg_distrib, mul_neg, neg_eq_zero]

theorem same {C F : Finset ℕ} {k : ℕ} (hc : C ⊆ D) (hf : F ⊆ D) (hk : k < 32)
    (a : color C k) (b : color F k) (u : Fin 4 → ℝ) (hz : lin F (loc u) = 0) :
    lin C (loc u) = 0 :=
  (color_iff hc hk a u).mpr ((color_iff hf hk b u).mp hz)

set_option maxRecDepth 4096 in
theorem plane {C F G : Finset ℕ} (hc : C ⊆ D) (hf : F ⊆ D) (hg : G ⊆ D)
    (a : color C 3) (b : color F 4) (c : color G 5) (u : Fin 4 → ℝ)
    (hz : lin F (loc u) = 0) (hw : lin G (loc u) = 0) :
    lin C (loc u) = 0 := by
  have eq : ∀ i ∈ range 4, target 3 i = target 4 i + target 5 i := by decide +kernel
  have h : reading (target 3) u = reading (target 4) u + reading (target 5) u := by
    unfold reading
    rw [← mul_add,← sum_add_distrib]
    apply congrArg (fun v : ℝ => -2 * v)
    apply sum_congr rfl
    intro i _
    rw [eq i.val (mem_range.mpr i.isLt),Int.cast_add,add_mul]
  apply (color_iff hc (by decide) a u).mpr
  rw [h,(color_iff hf (by decide) b u).mp hz,(color_iff hg (by decide) c u).mp hw,zero_add]

/- A nonsingular minor in the first four points forces all coefficients
   to vanish. The determinant of this minor is -254540. -/
private theorem independent (u : Fin 4 → ℝ) (h : ∀ x ∈ D, loc u x = 0) : u = 0 := by
  have h0 := h 0 (by decide)
  simp only [loc, Fin.sum_univ_four] at h0
  norm_num [show vec 0 0 = 4 by decide +kernel,
    show vec 1 0 = 33 by decide +kernel,
    show vec 2 0 = 59 by decide +kernel,
    show vec 3 0 = -18 by decide +kernel] at h0
  have h1 := h 1 (by decide)
  simp only [loc, Fin.sum_univ_four] at h1
  norm_num [show vec 0 1 = -37 by decide +kernel,
    show vec 1 1 = -41 by decide +kernel,
    show vec 2 1 = -58 by decide +kernel,
    show vec 3 1 = -2 by decide +kernel] at h1
  have h2 := h 2 (by decide)
  simp only [loc, Fin.sum_univ_four] at h2
  norm_num [show vec 0 2 = -2 by decide +kernel,
    show vec 1 2 = 3 by decide +kernel,
    show vec 2 2 = 23 by decide +kernel,
    show vec 3 2 = -8 by decide +kernel] at h2
  have h3 := h 3 (by decide)
  simp only [loc, Fin.sum_univ_four] at h3
  norm_num [show vec 0 3 = -3 by decide +kernel,
    show vec 1 3 = 11 by decide +kernel,
    show vec 2 3 = -14 by decide +kernel,
    show vec 3 3 = -14 by decide +kernel] at h3
  funext i
  fin_cases i
  · change u 0 = 0
    linarith only [h0,h1,h2,h3]
  · change u 1 = 0
    linarith only [h0,h1,h2,h3]
  · change u 2 = 0
    linarith only [h0,h1,h2,h3]
  · change u 3 = 0
    linarith only [h0,h1,h2,h3]

private def oldValue (i : ℕ) : ℤ :=
  ((List.range 171).map (fun x => if (K.code false i).testBit x then coeff x else 0)).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
private theorem oldCheck : ∀ i ∈ I \ L, i ≠ 131 → i ≠ 133 → oldValue i = 0 := by
  decide +kernel

private theorem oldZero {i : ℕ} (hi : i ∈ I \ L) (ha : i ≠ 131) (hb : i ≠ 133) :
    total (r i) = 0 := by
  have h := oldCheck i hi ha hb
  unfold oldValue at h
  rw [← List.sum_toFinset (fun x => if (K.code false i).testBit x then coeff x else 0)
    List.nodup_range, List.toFinset_range, ← sum_filter] at h
  rw [total, row_eq hi]
  exact h

private theorem missing : ({r 131,r 133} : Finset (Finset ℕ)) ∈ B.powersetCard 2 := by
  have a : 131 ∈ I \ L := by decide +kernel
  have b : 133 ∈ I \ L := by decide +kernel
  refine mem_powersetCard.mpr ⟨?_,card_pair (fun h => (by decide : 131 ≠ 133) (row_inj a b h))⟩
  intro C hc
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl|rfl
  · exact mem_image_of_mem _ a
  · exact mem_image_of_mem _ b

/- The dimension argument follows the linear map construction in
   PairErasure.deficient (OU01). Here its domain is the four-dimensional
   span above and its codomain consists only of the controlling readings. -/
private noncomputable def control (J : Finset (Finset ℕ)) :
    (Fin 4 → ℝ) →ₗ[ℝ] (↥J → ℝ) where
  toFun u C := lin C.val (loc u)
  map_add' := by
    intro u v
    ext C
    have e (x : ℕ) : loc (u+v) x = loc u x + loc v x := by
      simp only [loc, Pi.add_apply, mul_add, sum_add_distrib]
    simp only [lin, K.lin, Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [e]
    split <;> ring
  map_smul' := by
    intro t u
    ext C
    have e (x : ℕ) : loc (t • u) x = t * loc u x := by
      simp only [loc, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    simp only [lin, K.lin, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    rw [e]
    split <;> ring

theorem low_rank {H J : Finset (Finset ℕ)} (n : J.card ≤ 3)
    (ded : ∀ u, (∀ C ∈ J, lin C (loc u) = 0) → ∀ C ∈ H, lin C (loc u) = 0) :
    ¬ double (B ∪ H) := by
  have h : ¬ Function.Injective (control J) := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at le
    omega
  rw [← LinearMap.ker_eq_bot] at h
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hz : ∀ C ∈ J, lin C (loc u) = 0 :=
    fun C hc => congrFun (LinearMap.mem_ker.mp hu) ⟨C,hc⟩
  intro hd
  apply hne
  apply independent
  obtain ⟨sub,cn⟩ := mem_powersetCard.mp missing
  have hm : {r 131,r 133} ∈ (B ∪ H).powersetCard 2 :=
    mem_powersetCard.mpr ⟨sub.trans subset_union_left,cn⟩
  apply hd _ hm (loc u)
  intro C hc
  obtain ⟨hc',nc⟩ := mem_sdiff.mp hc
  rcases mem_union.mp hc' with hb|ha
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have x : i ≠ 131 := fun e => nc (by simp [e])
    have y : i ≠ 133 := fun e => nc (by simp [e])
    exact blank (show r i ⊆ D from filter_subset _ _) (oldZero hi x y) u
  · exact ded u hz C ha

end OT03
