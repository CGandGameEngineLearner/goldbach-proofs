import Conjectures.TriangleLogSaving.Ot01.Row
import Conjectures.TriangleLogSaving.Ot01.Vectors

namespace OT01
open Finset

/- Two independent directions perpendicular to the original 169 rows.
   The packing argument adapts the calculation in our OT02 proof. -/
noncomputable def loc (u : Fin 2 → ℝ) (x : ℕ) : ℝ :=
  ∑ i : Fin 2, (vec i.val x : ℝ) * u i

private def pack (f : ℕ → ℤ) : ℤ :=
  f 0 + 1048576 * f 1

private theorem pack_eq (C : Finset ℕ) : pack (component C) = total C := by
  simp only [pack, component, total, coeff, sum_add_distrib, ← mul_sum]

set_option maxRecDepth 4096 in
private theorem entries : ∀ i ∈ range 2, ∀ x ∈ D, |vec i x| ≤ 4096 := by
  decide +kernel

private theorem bounded {C : Finset ℕ} (hc : C ⊆ D) (i : ℕ) (hi : i < 2) :
    |component C i| ≤ 700416 := by
  have hcard : C.card ≤ 171 := (card_le_card hc).trans_eq (card_range 171)
  calc
    _ ≤ ∑ x ∈ C, |vec i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ C, (4096 : ℤ) := sum_le_sum fun x hx =>
      entries i (mem_range.mpr hi) x (hc hx)
    _ ≤ 700416 := by rw [sum_const,nsmul_eq_mul]; omega

private theorem unpack {f g : ℕ → ℤ}
    (hf : ∀ i < 2, |f i| ≤ 700416) (hg : ∀ i < 2, |g i| ≤ 4096)
    (e : pack f = pack g) (i : Fin 2) : f i.val = g i.val := by
  have bound (j : ℕ) (hj : j < 2) : |f j - g j| < 1048576 := by
    have a := abs_le.mp (hf j hj)
    have b := abs_le.mp (hg j hj)
    rw [abs_lt]
    omega
  have isolate {x y : ℤ} (hx : |x| < 1048576) (he : x + 1048576*y = 0) :
      x = 0 ∧ y = 0 := by
    rw [abs_lt] at hx
    omega
  have he : f 0 - g 0 + 1048576 * (f 1 - g 1) = 0 := by
    unfold pack at e
    linear_combination e
  obtain ⟨h0,h1⟩ := isolate (bound 0 (by decide)) he
  fin_cases i <;> exact sub_eq_zero.mp (by assumption)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem balanced : ∀ i ∈ range 2, component D i = 0 := by decide +kernel

private noncomputable def reading (f : ℕ → ℤ) (u : Fin 2 → ℝ) : ℝ :=
  -2 * ∑ i : Fin 2, (f i.val : ℝ) * u i

private theorem reading_eq {C : Finset ℕ} (hc : C ⊆ D) (u : Fin 2 → ℝ) :
    lin C (loc u) = reading (component C) u := by
  have h (s : Finset ℕ) :
      ∑ x ∈ s, loc u x = ∑ i : Fin 2, (component s i.val : ℝ) * u i := by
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
    {f : ℕ → ℤ} (hf : ∀ i < 2, |f i| ≤ 4096)
    (e : total C = pack f) (u : Fin 2 → ℝ) :
    lin C (loc u) = reading f u := by
  rw [reading_eq hc]
  unfold reading
  congr 1
  exact sum_congr rfl fun i _ => by rw [unpack (bounded hc) hf ((pack_eq C).trans e) i]

theorem blank {C : Finset ℕ} (hs : C ⊆ D) (h : total C = 0) (u : Fin 2 → ℝ) :
    lin C (loc u) = 0 := by
  rw [read_pack hs (f := fun _ => 0) (by intros; norm_num) (by simp [pack,h])]
  simp [reading]

private theorem targets_lt : ∀ k ∈ range 32, ∀ i ∈ range 2, |target k i| ≤ 4096 := by
  decide +kernel

private theorem color_iff {C : Finset ℕ} (hc : C ⊆ D) {k : ℕ} (hk : k < 32)
    (a : color C k) (u : Fin 2 → ℝ) :
    lin C (loc u) = 0 ↔ reading (target k) u = 0 := by
  have b (i : ℕ) (hi : i < 2) :=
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
    (a : color C k) (b : color F k) (u : Fin 2 → ℝ) (hz : lin F (loc u) = 0) :
    lin C (loc u) = 0 :=
  (color_iff hc hk a u).mpr ((color_iff hf hk b u).mp hz)

set_option maxRecDepth 4096 in
theorem plane {C F G : Finset ℕ} (hc : C ⊆ D) (hf : F ⊆ D) (hg : G ⊆ D)
    (a : color C 3) (b : color F 4) (c : color G 5) (u : Fin 2 → ℝ)
    (hz : lin F (loc u) = 0) (hw : lin G (loc u) = 0) :
    lin C (loc u) = 0 := by
  have eq : ∀ i ∈ range 2, target 3 i = target 4 i + target 5 i := by decide +kernel
  have h : reading (target 3) u = reading (target 4) u + reading (target 5) u := by
    unfold reading
    rw [← mul_add,← sum_add_distrib]
    apply congrArg (fun v : ℝ => -2 * v)
    apply sum_congr rfl
    intro i _
    rw [eq i.val (mem_range.mpr i.isLt),Int.cast_add,add_mul]
  apply (color_iff hc (by decide) a u).mpr
  rw [h,(color_iff hf (by decide) b u).mp hz,(color_iff hg (by decide) c u).mp hw,zero_add]

/- A nonsingular minor in the first two points forces all coefficients
   to vanish. The determinant of this minor is 144500. -/
theorem independent (u : Fin 2 → ℝ) (h : ∀ x ∈ D, loc u x = 0) : u = 0 := by
  have h0 := h 0 (by decide)
  simp only [loc, Fin.sum_univ_two] at h0
  norm_num [show vec 0 0 = -500 by decide +kernel,
    show vec 1 0 = -500 by decide +kernel] at h0
  have h1 := h 1 (by decide)
  simp only [loc, Fin.sum_univ_two] at h1
  norm_num [show vec 0 1 = 1062 by decide +kernel,
    show vec 1 1 = 773 by decide +kernel] at h1
  funext i
  fin_cases i
  · change u 0 = 0
    linarith only [h0,h1]
  · change u 1 = 0
    linarith only [h0,h1]

private def oldValue (i : ℕ) : ℤ :=
  ((List.range 171).map (fun x => if (K.code false i).testBit x then coeff x else 0)).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
private theorem oldCheck : ∀ i ∈ I \ L, oldValue i = 0 := by
  decide +kernel

private theorem oldZero {i : ℕ} (hi : i ∈ I \ L) :
    total (r i) = 0 := by
  have h := oldCheck i hi
  unfold oldValue at h
  rw [← List.sum_toFinset (fun x => if (K.code false i).testBit x then coeff x else 0)
    List.nodup_range, List.toFinset_range, ← sum_filter] at h
  rw [total, row_eq hi]
  exact h

theorem original_zero (u : Fin 2 → ℝ) (C : Finset ℕ) (hc : C ∈ B) :
    lin C (loc u) = 0 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  exact blank (show r i ⊆ D from filter_subset _ _) (oldZero hi) u

theorem measured {C : Finset ℕ} (hc : C ⊆ D) (u : Fin 2 → ℝ) :
    lin C (loc u) =
      -2 * ((component C 0 : ℝ) * u 0 + (component C 1 : ℝ) * u 1) := by
  rw [reading_eq hc, reading, Fin.sum_univ_two]
  rfl

theorem total_component (C : Finset ℕ) :
    total C = component C 0 + 1048576 * component C 1 := (pack_eq C).symm

/- The dimension argument follows the linear map construction in
   PairErasure.deficient (OU01). Here its domain is the two-dimensional
   span above and its codomain consists only of the controlling readings. -/
private noncomputable def control (J : Finset (Finset ℕ)) :
    (Fin 2 → ℝ) →ₗ[ℝ] (↥J → ℝ) where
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

theorem low_rank {H J : Finset (Finset ℕ)} (n : J.card ≤ 1)
    (ded : ∀ u, (∀ C ∈ J, lin C (loc u) = 0) → ∀ C ∈ H, lin C (loc u) = 0) :
    ¬ full (B ∪ H) := by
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
  apply hd (loc u)
  intro C hc
  rcases mem_union.mp hc with hb|ha
  · exact original_zero u C hb
  · exact ded u hz C ha

end OT01
