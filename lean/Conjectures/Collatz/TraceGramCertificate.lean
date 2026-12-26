import Mathlib

open Finset

namespace TraceMoments

/-- Distinct nodes with nonzero weights give the exact rank, even for complex weights. -/
theorem moment_rank {m N : ℕ} (hm : m ≤ N) (v a : Fin m → ℂ)
    (hv : Function.Injective v) (ha : ∀ i, a i ≠ 0) (M : Matrix (Fin N) (Fin N) ℂ)
    (H : ∀ i j, M i j = ∑ k, a k * v k ^ (i.val + j.val)) :
    M.rank = m := by
  let P : Matrix (Fin m) (Fin N) ℂ := fun i j => v i ^ j.val
  let W := Matrix.diagonal a
  have h : M = P.transpose * W * P := by
    ext i j
    rw [H, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [show W = Matrix.diagonal a from rfl, Matrix.mul_diagonal, Matrix.transpose_apply, pow_add]
    dsimp [P]
    ring
  apply le_antisymm
  · rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (P.transpose * W))
  let e := Fin.castLE hm
  have eq : M.submatrix e e =
      (Matrix.vandermonde v).transpose * W * Matrix.vandermonde v := by
    ext i j
    rw [Matrix.submatrix_apply, H, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [show W = Matrix.diagonal a from rfl, Matrix.mul_diagonal, Matrix.transpose_apply,
      Matrix.vandermonde_apply, Matrix.vandermonde_apply, pow_add]
    change a k * (v k ^ i.val * v k ^ j.val) = _
    ring
  have hu : IsUnit (M.submatrix e e) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, eq, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, show W = Matrix.diagonal a from rfl, Matrix.det_diagonal]
    have hd := Matrix.det_vandermonde_ne_zero_iff.mpr hv
    exact mul_ne_zero (mul_ne_zero hd (prod_ne_zero_iff.mpr fun i _ => ha i)) hd
  have hh := Matrix.rank_submatrix_le M e e
  rwa [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at hh

theorem rank_set (U : Finset ℂ) {N : ℕ} (hn : U.card ≤ N)
    (a : ℂ → ℂ) (ha : ∀ z ∈ U, a z ≠ 0) (M : Matrix (Fin N) (Fin N) ℂ)
    (H : ∀ i j, M i j = ∑ z ∈ U, a z * z ^ (i.val + j.val)) :
    M.rank = U.card := by
  let e := U.equivFin.symm
  apply moment_rank hn (fun i => (e i).val) (fun i => a (e i))
    (fun _ _ h => e.injective (Subtype.ext h)) (fun i => ha _ (e i).property)
  intro i j
  rw [H, sum_subtype U (fun z => Iff.rfl : ∀ z, z ∈ U ↔ z ∈ U)]
  exact (Equiv.sum_comp e (fun z => a z.val * z.val ^ (i.val+j.val))).symm

open Polynomial

noncomputable def roots (d : ℕ) := nthRootsFinset d (1 : ℂ)

theorem cr {d : ℕ} (hd : 0 < d) : (roots d).card = d :=
  (Complex.isPrimitiveRoot_exp d hd.ne').card_nthRootsFinset

theorem roots_sum {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (∑ z ∈ roots d, z ^ k) = if d ∣ k then (d : ℂ) else 0 := by
  classical
  split
  · rename_i h
    obtain ⟨m,rfl⟩ := h
    calc
      _ = ∑ _z ∈ roots d, (1 : ℂ) := by
        refine sum_congr rfl fun z hz => ?_
        rw [pow_mul, (mem_nthRootsFinset hd _).mp hz, one_pow]
      _ = _ := by simp [cr hd]
  · rename_i hk
    let ζ := Complex.exp (2 * Real.pi * Complex.I / d)
    have hm : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
    have hne : ζ ^ k ≠ 1 := mt (hm.pow_eq_one_iff_dvd k).mp hk
    have hi : Function.Injective (ζ * ·) := mul_right_injective₀ (hm.ne_zero hd.ne')
    have hu : (roots d).image (ζ * ·) = roots d := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        apply (mem_nthRootsFinset hd _).mpr
        rw [mul_pow, hm.pow_eq_one, (mem_nthRootsFinset hd _).mp hz, one_mul]
      rw [card_image_of_injective _ hi]
    have h : (ζ ^ k - 1) * ∑ z ∈ roots d, z ^ k = 0 := by
      rw [sub_mul, one_mul, mul_sum]
      simp_rw [← mul_pow]
      exact sub_eq_zero.mpr ((sum_image (s := roots d) (f := fun z => z ^ k)
        hi.injOn).symm.trans (by rw [hu]))
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

noncomputable def support (C : Finset (Finset ℕ)) := C.biUnion fun S => roots S.card

noncomputable def mult (C : Finset (Finset ℕ)) (z : ℂ) : ℕ :=
  (C.filter fun S => z ∈ roots S.card).card

theorem collect_roots (C : Finset (Finset ℕ)) (f : ℂ → ℂ) :
    (∑ S ∈ C, ∑ z ∈ roots S.card, f z) =
      ∑ z ∈ support C, (mult C z : ℂ) * f z := by
  have h (S : Finset ℕ) (hS : S ∈ C) :
      (∑ z ∈ roots S.card, f z) = ∑ z ∈ support C, if z ∈ roots S.card then f z else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr]
    exact fun _ hz => mem_biUnion.mpr ⟨S,hS,hz⟩
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem node_rank {N : ℕ} (C : Finset (Finset ℕ))
    (hp : ∀ S ∈ C, 0 < S.card) (hn : ∑ S ∈ C, S.card ≤ N)
    (M : Matrix (Fin N) (Fin N) ℂ)
    (h : ∀ i j, M i j =
      ∑ S ∈ C, if S.card ∣ i.val+j.val+1 then (S.card : ℂ) else 0) :
    M.rank = Set.ncard {z : ℂ | ∃ S ∈ C, z ^ S.card = 1} ∧
      ∀ S ∈ C, S.card ≤ M.rank := by
  have hU : ↑(support C) = {z : ℂ | ∃ S ∈ C, z ^ S.card = 1} := by
    ext z
    simp only [support, mem_coe, mem_biUnion, Set.mem_ofPred_eq]
    exact exists_congr fun S => and_congr_right fun hS => mem_nthRootsFinset (hp S hS) _
  have hsize : (support C).card ≤ N := by
    refine card_biUnion_le.trans (le_trans (le_of_eq ?_) hn)
    exact sum_congr rfl fun S hS => cr (hp S hS)
  have hr : M.rank = (support C).card := by
    apply rank_set _ hsize (fun z => (mult C z : ℂ) * z)
    · intro z hz
      obtain ⟨S,hS,hz⟩ := mem_biUnion.mp hz
      have hm : 0 < mult C z := card_pos.mpr ⟨S, mem_filter.mpr ⟨hS,hz⟩⟩
      exact mul_ne_zero (by exact_mod_cast hm.ne')
        (ne_zero_of_mem_nthRootsFinset one_ne_zero hz)
    intro i j
    have he (S) (hS : S ∈ C) := (roots_sum (hp S hS) (i.val+j.val+1)).symm
    rw [h, sum_congr rfl he, collect_roots]
    refine sum_congr rfl fun z _ => ?_
    rw [pow_succ]
    ring
  rw [← hU, Set.ncard_coe_finset, hr]
  refine ⟨rfl, fun S hS => ?_⟩
  rw [← cr (hp S hS)]
  exact card_le_card fun _ hz => mem_biUnion.mpr ⟨S,hS,hz⟩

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

theorem certificate {N : ℕ} (he : E ⊆ V) (hv : ∀ y ∈ V, F y ∈ V → y ∈ E)
    (hn : E.card = N) :
    let M : Matrix (Fin N) (Fin N) ℂ := fun i j => ((points F V (i.val+j.val+1)).card : ℂ)
    M.rank = Set.ncard {z : ℂ | ∃ S ∈ cycles F E, z ^ S.card = 1} ∧
      ∀ S ∈ cycles F E, S.card ≤ M.rank := by
  intro M
  apply node_rank _ (fun S hS => card_pos.mpr (mem_cyc.mp hS).2.1)
  · have hh : (cycles F E).biUnion id ⊆ E := by
      intro x hx
      obtain ⟨S, hS, hx⟩ := mem_biUnion.mp hx
      exact (mem_inv.mp (mem_cyc.mp hS).1).1 hx
    have hc := card_le_card hh
    rw [card_biUnion (separate F E), hn] at hc
    exact hc
  intro i j
  dsimp only [M]
  rw [trace he hv (by omega), Nat.cast_sum]
  exact sum_congr rfl fun _ _ => by split <;> simp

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

end TraceMoments

theorem Conjectures.Collatz.TraceGramCertificate : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); let C : ℕ → Finset (Finset ℕ) := fun n => (I n).filter (fun s => s.Nonempty ∧ ∀ t ∈ I n, t.Nonempty → t ⊆ s → t = s); let q : ℕ → ℕ → ℕ := fun n d => ((V n).filter (fun x => T^[d] x = x ∧ ∀ i : ℕ, i < d → T^[i] x ∈ V n)).card; ∀ n : ℕ,
    let M : Matrix (Fin (5*n)) (Fin (5*n)) ℂ := fun i j => (q n (i.val+j.val+1) : ℂ)
    let U : Set ℂ := {z | ∃ S ∈ C n, z^S.card = 1}
    Matrix.rank M = U.ncard ∧ (∀ S ∈ C n, S.card ≤ Matrix.rank M))) := by
  intro T V E I C q n
  have he : E n ⊆ V n := Finset.filter_subset _ _
  have hv : ∀ y ∈ V n, T y ∈ V n → y ∈ E n :=
    fun y hy h => Finset.mem_filter.mpr ⟨hy, (Finset.mem_Icc.mp h).2⟩
  have hc : (E n).card = 5*n := TraceMoments.card_edges n
  exact TraceMoments.certificate he hv hc
