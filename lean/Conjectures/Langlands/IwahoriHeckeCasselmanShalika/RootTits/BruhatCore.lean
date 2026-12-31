
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.TitsBN


/-!
# Bruhat cells

The step rule extends to entire double cosets by absorption of the outer copies of B.
For disjointness we cancel the first simple letter using the inclusion, inducting on
an arbitrary word. No reduced word or exchange condition is needed for this argument.
-/

namespace LFInfra.RootTits.TitsBNPair

open DoubleCoset
open scoped Pointwise

variable {G W : Type*} [Group G] [Group W] (T : TitsBNPair G W)

theorem ker_eq : T.π.ker = T.B.subgroupOf T.N := by
  ext n
  exact T.ker n

theorem normal : (T.B.subgroupOf T.N).Normal := by
  rw [← T.ker_eq]
  infer_instance

/-- The abstract quotient model agrees with the intrinsic Weyl group. -/
noncomputable def weylEquiv : letI := T.normal; T.N ⧸ T.B.subgroupOf T.N ≃* W := by
  letI := T.normal
  exact (QuotientGroup.quotientMulEquivOfEq T.ker_eq.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective T.π T.surj)

/-- Bruhat cell of a Weyl group element. -/
noncomputable def cell (w : W) : Set G :=
  doubleCoset ((T.surj w).choose : G) T.B T.B

/-- Independence of the lift to N. -/
theorem cell_pi (n : T.N) : T.cell (T.π n) = doubleCoset (n : G) T.B T.B := by
  let m := (T.surj (T.π n)).choose
  have he : T.π m = T.π n := (T.surj _).choose_spec
  have hb : (↑(m * n⁻¹) : G) ∈ T.B := (T.ker _).mp (by rw [map_mul, he, map_inv, mul_inv_cancel])
  apply doubleCoset_eq_of_mem
  exact mem_doubleCoset.mpr ⟨_, hb, 1, T.B.one_mem, by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right, mul_one]⟩

theorem mem_cell_pi (n : T.N) : (n : G) ∈ T.cell (T.π n) := by
  rw [T.cell_pi]
  exact mem_doubleCoset_self _ _ _

theorem cell_nonempty (w : W) : (T.cell w).Nonempty := by
  obtain ⟨n, rfl⟩ := T.surj w
  exact ⟨_, T.mem_cell_pi n⟩

theorem cell_one : T.cell 1 = T.B := by
  rw [← map_one T.π, T.cell_pi, Subgroup.coe_one, doubleCoset, Set.singleton_one,
    mul_one, coe_mul_coe]

theorem cell_inv (w : W) : T.cell w⁻¹ = (T.cell w)⁻¹ := by
  obtain ⟨n, rfl⟩ := T.surj w
  rw [← map_inv, T.cell_pi, T.cell_pi, Subgroup.coe_inv, doubleCoset, doubleCoset,
    mul_inv_rev, mul_inv_rev, inv_coe_set, Set.inv_singleton, mul_assoc]

theorem B_mul_cell (w : W) : (T.B : Set G) * T.cell w = T.cell w := by
  unfold cell doubleCoset
  rw [← mul_assoc, ← mul_assoc, coe_mul_coe]

theorem cell_mul_B (w : W) : T.cell w * (T.B : Set G) = T.cell w := by
  unfold cell doubleCoset
  rw [mul_assoc, coe_mul_coe]

theorem absorb {x : G} {w : W} (hx : x ∈ T.cell w) {a b : G}
    (ha : a ∈ T.B) (hb : b ∈ T.B) : a * x * b ∈ T.cell w := by
  rw [← T.cell_mul_B, ← T.B_mul_cell]
  exact Set.mul_mem_mul (Set.mul_mem_mul ha hx) hb

theorem cell_eq_of_mem {x : G} {w : W} (hx : x ∈ T.cell w) :
    T.cell w = doubleCoset x T.B T.B :=
  (doubleCoset_eq_of_mem hx).symm

theorem cell_mul_subset (v w : W) : T.cell (v * w) ⊆ T.cell v * T.cell w := by
  obtain ⟨m, rfl⟩ := T.surj v
  obtain ⟨n, rfl⟩ := T.surj w
  rw [← map_mul, T.cell_pi, Subgroup.coe_mul]
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hx
  rw [← mul_assoc, mul_assoc]
  exact Set.mul_mem_mul
    (by rw [← T.B_mul_cell]; exact Set.mul_mem_mul ha (T.mem_cell_pi m))
    (by rw [← T.cell_mul_B]; exact Set.mul_mem_mul (T.mem_cell_pi n) hb)

/-- The Bruhat multiplication rule for a simple reflection on the left. -/
theorem mul_cell_of_simple {s : W} (hs : s ∈ T.S) (w : W) :
    T.cell s * T.cell w ⊆ T.cell (s * w) ∪ T.cell w := by
  obtain ⟨m, rfl⟩ := T.surj s
  obtain ⟨n, rfl⟩ := T.surj w
  refine Set.mul_subset_iff.mpr ?_
  intro x hx y hy
  rw [T.cell_pi] at hx hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hx
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_doubleCoset.mp hy
  have h := T.step m hs n (b * c) (T.B.mul_mem hb hc)
  rw [← Subgroup.coe_mul, ← T.cell_pi, ← T.cell_pi, map_mul] at h
  have hxy : a * (m : G) * b * (c * (n : G) * d) = a * ((m : G) * (b * c) * (n : G)) * d := by
    simp only [mul_assoc]
  rw [hxy]
  exact h.imp (fun h₁ => T.absorb h₁ ha hd) (fun h₂ => T.absorb h₂ ha hd)

theorem inv_simple {s : W} (hs : s ∈ T.S) : s⁻¹ = s :=
  inv_eq_of_mul_eq_one_right (T.invol s hs)

/-- The right-hand version follows by inversion. -/
theorem cell_mul_of_simple (w : W) {s : W} (hs : s ∈ T.S) :
    T.cell w * T.cell s ⊆ T.cell (w * s) ∪ T.cell w := by
  intro x hx
  have h : x⁻¹ ∈ T.cell s * T.cell w⁻¹ := by
    have hinv := Set.inv_mem_inv.mpr hx
    rw [mul_inv_rev, ← T.cell_inv, ← T.cell_inv, T.inv_simple hs] at hinv
    exact hinv
  have hu := T.mul_cell_of_simple hs _ h
  have he : s * w⁻¹ = (w * s)⁻¹ := by rw [mul_inv_rev, T.inv_simple hs]
  rw [he, T.cell_inv, T.cell_inv] at hu
  exact hu.imp Set.inv_mem_inv.mp Set.inv_mem_inv.mp

/-- Induction on words in a subset of the involutions. -/
theorem word_induction {I : Set W} (hI : I ⊆ T.S) {p : W → Prop} (base : p 1)
    (cons : ∀ s ∈ I, ∀ w, p w → p (s * w)) {w : W} (hw : w ∈ Subgroup.closure I) : p w := by
  induction hw using Subgroup.closure_induction_left with
  | one => exact base
  | mul_left s hs w _ ih => exact cons s hs w ih
  | inv_mul_cancel s hs w _ ih =>
    rw [T.inv_simple (hI hs)]
    exact cons s hs w ih

theorem eq_of_cell_eq (v w : W) (h : T.cell v = T.cell w) : v = w := by
  have hv : v ∈ Subgroup.closure T.S := by rw [T.simple_gen]; exact Subgroup.mem_top _
  revert w
  refine T.word_induction (p := fun u => ∀ w, T.cell u = T.cell w → u = w)
    (Set.Subset.refl T.S) ?_ ?_ hv
  · intro w hw
    obtain ⟨n, rfl⟩ := T.surj w
    have hn := T.mem_cell_pi n
    rw [← hw, T.cell_one] at hn
    exact ((T.ker n).mpr hn).symm
  · intro s hs u ih w hw
    have hi : T.cell u ⊆ T.cell s * T.cell w := by
      rw [← hw]
      simpa only [← mul_assoc, T.invol s hs, one_mul] using T.cell_mul_subset s (s * u)
    obtain ⟨x, hx⟩ := T.cell_nonempty u
    have hux (z : W) (hz : x ∈ T.cell z) : u = z :=
      ih z ((T.cell_eq_of_mem hx).trans (T.cell_eq_of_mem hz).symm)
    rcases T.mul_cell_of_simple hs w (hi hx) with hz | hz
    · rw [hux _ hz, ← mul_assoc, T.invol s hs, one_mul]
    · exact (hux _ (hw.symm ▸ hz)).symm.trans (hux _ hz)

theorem disjoint_cell : Pairwise (fun v w : W => Disjoint (T.cell v) (T.cell w)) := by
  intro v w hne
  refine Set.disjoint_left.mpr fun _ hv hw => hne ?_
  exact T.eq_of_cell_eq v w ((T.cell_eq_of_mem hv).trans (T.cell_eq_of_mem hw).symm)

end LFInfra.RootTits.TitsBNPair
