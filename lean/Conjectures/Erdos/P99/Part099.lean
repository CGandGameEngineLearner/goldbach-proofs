import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part012
import Conjectures.Erdos.P99.Part021
import Conjectures.Erdos.P99.Part033
import Conjectures.Erdos.P99.Part081
import Conjectures.Erdos.P99.Part082
import Conjectures.Erdos.P99.Part083
import Conjectures.Erdos.P99.Part084
import Conjectures.Erdos.P99.Part086
import Conjectures.Erdos.P99.Part088
import Conjectures.Erdos.P99.Part090
import Conjectures.Erdos.P99.Part091
import Conjectures.Erdos.P99.Part096
import Conjectures.Erdos.P99.Part097
import Conjectures.Erdos.P99.Part098

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Exchange.Sum
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop.Exchange
noncomputable section
theorem fr_mem {θ : ℝ} {o x : R2d} (c : R2d) (δ : ℝ) (hx : x ∈ unitLattice θ o) : fr c δ x ∈ unitLattice (θ - δ) (fr c δ o) := by
  have h1 : x - c ∈ unitLattice θ (o - c) := by
    obtain ⟨a, b, rfl⟩ := hx
    exact ⟨a, b, by abel⟩
  have h2 := rot_mem_unitLattice (-δ) h1
  rwa [← sub_eq_add_neg] at h2
theorem vol_fr_preimage (c : R2d) (δ : ℝ) (S : Set R2d) : volume (fr c δ ⁻¹' S) = volume S := by
  have h1 : fr c δ ⁻¹' S = (fun z => z - c) ⁻¹' (rot (-δ) ⁻¹' S) := rfl
  have h2 : ∀ U : Set R2d, volume ((fun z => z - c) ⁻¹' U) = volume U := fun U =>
    MeasurePreserving.measure_preimage_equiv (f := (IsometryEquiv.subRight c).toHomeomorph.toMeasurableEquiv) (measurePreserving_sub_right volume c) U
  rw [h1, h2, Blk.vol_rot_preimage]
theorem vol_bf_preimage {k : ℕ} (v : ZMod k → R2d) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (S : Set R2d) : volume (bf v α N η j ⁻¹' S) = volume S :=
  vol_fr_preimage _ _ _
theorem fr_sub (c : R2d) (δ : ℝ) (z x : R2d) : fr c δ z - fr c δ x = rot (-δ) (z - x) := by
  rw [fr, fr, ← rot_sub, sub_sub_sub_cancel_right]
theorem dist_bf {k : ℕ} (v : ZMod k → R2d) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (p q : R2d) : dist (bf v α N η j p) (bf v α N η j q) = dist p q := dist_fr _ _ _ _
def bfInv {k : ℕ} (v : ZMod k → R2d) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (z : R2d) : R2d :=
  frInv (bv v N j + (N : ℝ) • e (bd α N j) + η • e (bd α N j + π / 2)) (bd α N j + π) z
theorem bf_bfInv {k : ℕ} (v : ZMod k → R2d) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (z : R2d) : bf v α N η j (bfInv v α N η j z) = z := fr_frInv _ _ _
theorem dist_bfInv {k : ℕ} (v : ZMod k → R2d) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (p q : R2d) : dist (bfInv v α N η j p) (bfInv v α N η j q) = dist p q :=
  dist_frInv _ _ _ _
def bx (a b c d : ℝ) : Set R2d := {z | (a ≤ z 0 ∧ z 0 ≤ b) ∧ c ≤ z 1 ∧ z 1 ≤ d}
theorem vol_bx (a b c d : ℝ) : volume (bx a b c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := volume_rect a b c d
theorem vol_bx_ne_top (a b c d : ℝ) : volume (bx a b c d) ≠ ⊤ := by
  rw [vol_bx]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
theorem volr_bx {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) : volume.real (bx a b c d) = (b - a) * (d - c) := by
  rw [measureReal_def, vol_bx, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α : ℤ → ℝ}
def jBad (v : ZMod k → R2d) (α : ℤ → ℝ) (N : ℕ) (B η θ : ℝ) (o : R2d) (P : Set R2d) (V : Finset R2d) (j : ℕ) : Set R2d :=
  blockBad (θ - (bd α N j + π)) (bf v α N η j o) (rot (-(bd α N j + π)) '' P) N B η V
structure Blocks (A : Finset R2d) (v : ZMod k → R2d) (α : ℤ → ℝ) (N : ℕ) (B η β : ℝ) : Prop where
  below : ∀ j, ∀ z ∈ convexHull ℝ (A : Set R2d), bf v α N η j z 1 ≤ η
  inside : ∀ j, Flat α N β j → ∀ z, 1 / 2 ≤ bf v α N η j z 0 → bf v α N η j z 0 ≤ N - 1 / 2 → -(B + 10) ≤ bf v α N η j z 1 → bf v α N η j z 1 ≤ 0 →
    z ∈ interior (convexHull ℝ (A : Set R2d))
  apart : ∀ i j, i < k / N → j < k / N → i ≠ j → Flat α N β i → Flat α N β j → ∀ p q, 1 ≤ bf v α N η i p 0 → bf v α N η i p 0 ≤ N - 1 →
    -B ≤ bf v α N η i p 1 → bf v α N η i p 1 ≤ 0 → 1 ≤ bf v α N η j q 0 → bf v α N η j q 0 ≤ N - 1 →
    -B ≤ bf v α N η j q 1 → bf v α N η j q 1 ≤ 0 → 1 ≤ dist p q
  cover : ∀ z ∈ convexHull ℝ (A : Set R2d), ∀ x ∉ interior (convexHull ℝ (A : Set R2d)), dist z x ≤ 1 →
    ∃ j ≤ k / N, (j < k / N ∧ Flat α N β j ∧ -3 ≤ bf v α N η j z 0 ∧ bf v α N η j z 0 ≤ N + 3 ∧ -3 ≤ bf v α N η j z 1) ∨
      ((j = k / N ∨ ¬ Flat α N β j) ∧ dist z (bv v N j) ≤ N + 2)
def walls (v : ZMod k → R2d) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (G : Finset ℕ) (V : ℕ → Finset R2d) : Finset R2d := by
  classical exact G.biUnion fun j => (V j).image (bfInv v α N η j)
theorem mem_walls {N : ℕ} {η : ℝ} {G : Finset ℕ} {V : ℕ → Finset R2d} {p : R2d} : p ∈ walls v α N η G V ↔ ∃ j ∈ G, ∃ q ∈ V j, bfInv v α N η j q = p := by
  simp [walls]
def InBox (N : ℕ) (B : ℝ) (V : Finset R2d) : Prop := Sep (V : Set R2d) ∧ ∀ p ∈ V, (1 ≤ p 0 ∧ p 0 ≤ N - 1) ∧ -B ≤ p 1 ∧ p 1 ≤ 0
section
variable {N : ℕ} {B η β : ℝ} {G : Finset ℕ} {V : ℕ → Finset R2d}
theorem Blocks.far (hB : Blocks A v α N B η β) (hG : ∀ j ∈ G, j < k / N ∧ Flat α N β j) (hV : ∀ j ∈ G, InBox N B (V j)) {i j : ℕ} (hi : i ∈ G) (hj : j ∈ G)
    (hij : i ≠ j) {p q : R2d} (hp : p ∈ V i) (hq : q ∈ V j) : 1 ≤ dist (bfInv v α N η i p) (bfInv v α N η j q) := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (hV i hi).2 p hp
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := (hV j hj).2 q hq
  exact hB.apart i j (hG i hi).1 (hG j hj).1 hij (hG i hi).2 (hG j hj).2 _ _ (by rwa [bf_bfInv]) (by rwa [bf_bfInv]) (by rwa [bf_bfInv]) (by rwa [bf_bfInv])
    (by rwa [bf_bfInv]) (by rwa [bf_bfInv]) (by rwa [bf_bfInv]) (by rwa [bf_bfInv])
theorem Blocks.sep_walls (hB : Blocks A v α N B η β) (hG : ∀ j ∈ G, j < k / N ∧ Flat α N β j) (hV : ∀ j ∈ G, InBox N B (V j)) :
    Sep (walls v α N η G V : Set R2d) := by
  intro p hp q hq hne
  obtain ⟨i, hi, p, hp', rfl⟩ := mem_walls.1 hp
  obtain ⟨j, hj, q, hq', rfl⟩ := mem_walls.1 hq
  rcases eq_or_ne i j with rfl | hij
  · rw [dist_bfInv]
    exact (hV i hi).1 p hp' q hq' fun h => hne (by rw [h])
  · exact hB.far hG hV hi hj hij hp' hq'
theorem Blocks.walls_inside (hB : Blocks A v α N B η β) (hG : ∀ j ∈ G, j < k / N ∧ Flat α N β j) (hV : ∀ j ∈ G, InBox N B (V j)) :
    ∀ p ∈ walls v α N η G V, p ∈ interior (convexHull ℝ (A : Set R2d)) := by
  intro p hp
  obtain ⟨i, hi, p, hp', rfl⟩ := mem_walls.1 hp
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (hV i hi).2 p hp'
  exact hB.inside i (hG i hi).2 _ (by rw [bf_bfInv]; linarith) (by rw [bf_bfInv]; linarith) (by rw [bf_bfInv]; linarith) (by rwa [bf_bfInv])
theorem Blocks.card_walls (hB : Blocks A v α N B η β) (hG : ∀ j ∈ G, j < k / N ∧ Flat α N β j) (hV : ∀ j ∈ G, InBox N B (V j)) :
    (walls v α N η G V).card = ∑ j ∈ G, (V j).card := by
  classical
  rw [walls, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective _ fun p q h => ?_
    have := congrArg (bf v α N η j) h
    simpa only [bf_bfInv] using this
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    rintro x hx hx'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, h⟩ := Finset.mem_image.1 hx'
    have := hB.far hG hV hi hj hij hp hq
    rw [h, dist_self] at this
    linarith
theorem rim_sum {n : ℕ} (h : Hoop A k v) (hA : Erdos99Lean.IsOptimal n A) {𝒯 : Finset (Finset R2d)} (h𝒯 : IsDelaunay A 𝒯) {θ : ℝ} {P : Set R2d} (hP : Tile θ P)
    (o : R2d) (hN : 4 ≤ N) (hB0 : 0 ≤ B) (hη0 : 0 < η) (hη : η ≤ 1 / 8) (hB : Blocks A v α N B η β) (hG : ∀ j ∈ G, j < k / N ∧ Flat α N β j) (hV : ∀ j ∈ G, InBox N B (V j))
    {r : ℕ → ℝ} (hr : ∀ j ∈ G, volume.real (jBad v α N B η θ o P (V j) j) ≤ √3 / 2 * ((V j).card : ℝ) + N * (r j - √3 / 4))
    {Ba St In : Finset ℕ} (hcov : ∀ j < k / N, j ∈ G ∨ j ∈ Ba ∨ j ∈ St ∨ j ∈ In) (hSt : ∀ j < k / N, ¬ Flat α N β j → j ∈ St ∨ j ∈ In)
    {K : Finset R2d} (hKs : Sep (K : Set R2d)) (hKi : ∀ p ∈ K, p ∈ interior (convexHull ℝ (A : Set R2d)))
    (hKw : ∀ p ∈ K, ∀ q ∈ walls v α N η G V, 1 ≤ dist p q) {Kb : Set R2d} (hKb : volume Kb ≠ ⊤)
    (hK1 : ∀ z ∈ convexHull ℝ (A : Set R2d), ∀ x ∈ unitLattice θ o, z - x ∈ P → (∃ p ∈ K, dist x p < 1) → z ∈ Kb)
    (hK2 : ∀ z ∈ convexHull ℝ (A : Set R2d), ∀ x ∈ unitLattice θ o, z - x ∈ P → x ∉ interior (convexHull ℝ (A : Set R2d)) → ∀ j ∈ In, j ∉ G → j < k / N →
      dist z (bv v N j) ≤ N + 8 → z ∈ Kb) :
    Ex 𝒯 ≤ ∑ j ∈ G, N * r j + 9 * N * Ba.card + 5 * (N + 8) ^ 2 * (St.card + 1) +
      (volume.real Kb - √3 / 2 * K.card + √3 / 4 * (N * In.card)) + 1 := by
  classical
  set F := convexHull ℝ (A : Set R2d) with hF
  set W := walls v α N η G V with hW
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hWK : Disjoint W K := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have := hKw x h2 x h1
    rw [dist_self] at this
    linarith
  have hsep : Sep ((W ∪ K : Finset R2d) : Set R2d) := by
    intro p hp q hq hne
    rw [Finset.mem_coe, Finset.mem_union] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact hB.sep_walls hG hV p hp q hq hne
    · rw [dist_comm]
      exact hKw q hq p hp
    · exact hKw p hp q hq
    · exact hKs p hp q hq hne
  have h1 := assembly h hA h𝒯 hP o hsep fun p hp => by
    rcases Finset.mem_union.1 hp with hp | hp
    · exact hB.walls_inside hG hV p hp
    · exact hKi p hp
  rw [Finset.card_union_of_disjoint hWK, hW, hB.card_walls hG hV, ← hW] at h1
  set S1 : ℕ → Set R2d := fun j => bf v α N η j ⁻¹' jBad v α N B η θ o P (V j) j with hS1
  set S2 : ℕ → Set R2d := fun j => bf v α N η j ⁻¹' bx (-3) (N + 3) (-3) η with hS2
  set S3 : ℕ → Set R2d := fun j => Metric.closedBall (bv v N j) (N + 8) with hS3
  have hsub : badArea A θ o P (W ∪ K) ⊆ ((⋃ j ∈ G, S1 j) ∪ (⋃ j ∈ Ba, S2 j)) ∪ ((⋃ j ∈ insert (k / N) St, S3 j) ∪ Kb) := by
    rintro z ⟨hz, x, hx, hzx, hbad⟩
    have hd : dist z x ≤ 1 := by
      rw [dist_eq_norm]
      exact hP.small _ hzx
    have hsite : ∀ j, bf v α N η j x ∈ unitLattice (θ - (bd α N j + π)) (bf v α N η j o) := fun j => fr_mem _ _ hx
    have htile : ∀ j, bf v α N η j z - bf v α N η j x ∈ rot (-(bd α N j + π)) '' P := fun j => by
      rw [bf, bf, fr_sub]
      exact Set.mem_image_of_mem _ hzx
    have hdj : ∀ j, |bf v α N η j z 0 - bf v α N η j x 0| ≤ 1 ∧ |bf v α N η j z 1 - bf v α N η j x 1| ≤ 1 := fun j => by
      have h2 := dist_bf v α N η j z x
      constructor
      · exact (WallPack.abs_coord0_le _ _).trans (by rw [h2]; exact hd)
      · exact (WallPack.abs_coord1_le _ _).trans (by rw [h2]; exact hd)
    rcases hbad with hbad | ⟨p, hp, hxp⟩
    ·
      obtain ⟨j, hj, hj'⟩ := hB.cover z hz x hbad hd
      rcases hj' with ⟨hj1, hfl, g1, g2, g3⟩ | ⟨hj1, g1⟩
      · have near : dist z (bv v N j) ≤ N + 8 := by
          have e1 : bf v α N η j (bv v N j) = !₂[(N : ℝ), η] := by
            apply ext2
            · rw [RimBlock.bf_zero]; simp
            · rw [RimBlock.bf_one]; simp
          rw [← dist_bf v α N η j, e1]
          have g4 := hB.below j z hz
          refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
          rw [dist_sq_eq]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          nlinarith
        by_cases hjG : j ∈ G
        · refine Or.inl (Or.inl (Set.mem_biUnion hjG ⟨⟨g1, g2⟩, ⟨by linarith, hB.below j z hz⟩, _, hsite j, htile j, Or.inr ?_⟩))
          by_contra hc
          push Not at hc
          obtain ⟨c1, c2, c3⟩ := hc
          have := abs_le.1 (hdj j).2
          exact hbad (hB.inside j hfl x (by linarith) (by linarith) (by linarith [this.2]) c1.le)
        rcases hcov j hj1 with h2 | h2 | h2 | h2
        · exact absurd h2 hjG
        · exact Or.inl (Or.inr (Set.mem_biUnion h2 ⟨⟨g1, g2⟩, g3, hB.below j z hz⟩))
        · refine Or.inr (Or.inl (Set.mem_biUnion (Finset.mem_insert_of_mem h2) near))
        · exact Or.inr (Or.inr (hK2 z hz x hx hzx hbad j h2 hjG hj1 near))
      · by_cases hjk : j = k / N
        · exact Or.inr (Or.inl (Set.mem_biUnion (Finset.mem_insert.2 (Or.inl hjk)) (g1.trans (by linarith))))
        have hjlt : j < k / N := lt_of_le_of_ne hj hjk
        have hfl : ¬ Flat α N β j := hj1.resolve_left hjk
        rcases hSt j hjlt hfl with h2 | h2
        · exact Or.inr (Or.inl (Set.mem_biUnion (Finset.mem_insert_of_mem h2) (g1.trans (by linarith))))
        · exact Or.inr (Or.inr (hK2 z hz x hx hzx hbad j h2 (fun hjG => hfl (hG j hjG).2) hjlt (by linarith)))
    · rcases Finset.mem_union.1 hp with hp | hp
      · obtain ⟨j, hj, q, hq, rfl⟩ := mem_walls.1 hp
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (hV j hj).2 q hq
        have h2 : dist (bf v α N η j x) q < 1 := by
          rw [← bf_bfInv v α N η j q, dist_bf]
          exact hxp
        have h3 := abs_le.1 ((WallPack.abs_coord0_le (bf v α N η j x) q).trans h2.le)
        have h4 := abs_le.1 ((WallPack.abs_coord1_le (bf v α N η j x) q).trans h2.le)
        have h5 := abs_le.1 (hdj j).1
        have h6 := abs_le.1 (hdj j).2
        refine Or.inl (Or.inl (Set.mem_biUnion hj ⟨⟨by linarith [h3.1, h5.1], by linarith [h3.2, h5.2]⟩,
          ⟨by linarith [h4.1, h6.1], hB.below j z hz⟩, _, hsite j, htile j, Or.inl ⟨q, hq, h2⟩⟩))
      · exact Or.inr (Or.inr (hK1 z hz x hx hzx ⟨p, hp, hxp⟩))
  have hj1 : ∀ j ∈ G, volume (S1 j) ≠ ⊤ := fun j _ => by
    rw [hS1]
    simp only
    rw [vol_bf_preimage]
    refine ne_top_of_le_ne_top (vol_bx_ne_top (-3) (N + 3) (-(B + 3)) η) (measure_mono fun z hz => ⟨hz.1, hz.2.1⟩)
  have hv1 : ∀ j, volume.real (S1 j) = volume.real (jBad v α N B η θ o P (V j) j) := fun j => by
    rw [hS1, measureReal_def, measureReal_def]
    simp only
    rw [vol_bf_preimage]
  have hv2 : ∀ j, volume (S2 j) = volume (bx (-3) (N + 3) (-3) η) := fun j => by
    rw [hS2]
    simp only
    rw [vol_bf_preimage]
  have hj2 : ∀ j ∈ Ba, volume (S2 j) ≠ ⊤ := fun j _ => by
    rw [hv2]
    exact vol_bx_ne_top _ _ _ _
  have hv2' : ∀ j ∈ Ba, volume.real (S2 j) ≤ 8 * N := fun j _ => by
    rw [measureReal_def, hv2, ← measureReal_def, volr_bx (by linarith) (by linarith)]
    nlinarith
  have hj3 : ∀ j ∈ insert (k / N) St, volume (S3 j) ≠ ⊤ := fun j _ => measure_closedBall_lt_top.ne
  have hv3 : ∀ j ∈ insert (k / N) St, volume.real (S3 j) ≤ 4 * (N + 8) ^ 2 := fun j _ => by
    rw [hS3, measureReal_def]
    simp only
    rw [EuclideanSpace.volume_closedBall_fin_two]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ N + 8 by linarith)]
    rw [ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right Real.pi_le_four (sq_nonneg _)
  have fin : ∀ (S : Finset ℕ) (T : ℕ → Set R2d), (∀ j ∈ S, volume (T j) ≠ ⊤) → volume (⋃ j ∈ S, T j) ≠ ⊤ := fun S T hT =>
    ((measure_biUnion_finset_le S T).trans_lt (ENNReal.sum_lt_top.2 fun j hj => (hT j hj).lt_top)).ne
  have f1 := fin _ _ hj1
  have f2 := fin _ _ hj2
  have f3 := fin _ _ hj3
  have a0 : volume.real (badArea A θ o P (W ∪ K)) ≤ ∑ j ∈ G, volume.real (S1 j) + ∑ j ∈ Ba, volume.real (S2 j) +
      (∑ j ∈ insert (k / N) St, volume.real (S3 j) + volume.real Kb) := by
    refine (measureReal_mono hsub (measure_union_ne_top (measure_union_ne_top f1 f2) (measure_union_ne_top f3 hKb))).trans ?_
    refine (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
      ((measureReal_union_le _ _).trans (add_le_add_left ?_ _)))
    · exact measureReal_biUnion_finset_le _ _
    · exact measureReal_biUnion_finset_le _ _
    · exact measureReal_biUnion_finset_le _ _
  have a1 : ∑ j ∈ G, volume.real (S1 j) ≤ √3 / 2 * ∑ j ∈ G, ((V j).card : ℝ) + ∑ j ∈ G, N * r j - √3 / 4 * (N * G.card) := by
    refine (Finset.sum_le_sum fun j hj => (hv1 j).le.trans (hr j hj)).trans (le_of_eq ?_)
    simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    ring
  have a2 : ∑ j ∈ Ba, volume.real (S2 j) ≤ Ba.card * (8 * N) := by
    refine (Finset.sum_le_sum hv2').trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have a3 : ∑ j ∈ insert (k / N) St, volume.real (S3 j) ≤ (St.card + 1) * (4 * (N + 8) ^ 2) := by
    refine (Finset.sum_le_sum hv3).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((insert (k / N) St).card : ℝ) ≤ St.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hk : (k : ℝ) ≤ N * (G.card + Ba.card + St.card + In.card + 1) := by
    have h2 : k / N ≤ G.card + Ba.card + St.card + In.card := by
      have h3 : Finset.range (k / N) ⊆ ((G ∪ Ba) ∪ St) ∪ In := fun j hj => by
        have := hcov j (Finset.mem_range.1 hj)
        simp only [Finset.mem_union]
        tauto
      have h4 := Finset.card_le_card h3
      rw [Finset.card_range] at h4
      have h5 := Finset.card_union_le ((G ∪ Ba) ∪ St) In
      have h6 := Finset.card_union_le (G ∪ Ba) St
      have h7 := Finset.card_union_le G Ba
      omega
    have h3 : k < N * (k / N + 1) := Nat.lt_mul_div_succ k (by omega)
    have h4 : N * (k / N + 1) ≤ N * (G.card + Ba.card + St.card + In.card + 1) := Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast h3.le.trans h4
  have h3a : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  push_cast at h1
  have hk2 := mul_le_mul_of_nonneg_left hk (show 0 ≤ √3 / 4 by linarith)
  clear hsub hS1 hS2 hS3 hv1 hv2 hj1 hj2 hj3 hv2' hv3 f1 f2 f3 fin hK1 hK2 hr hcov hSt hsep hWK hKw hKs hKi
  generalize volume.real (badArea A θ o P (W ∪ K)) = b at *
  generalize ∑ j ∈ G, volume.real (S1 j) = s1 at *
  generalize ∑ j ∈ Ba, volume.real (S2 j) = s2 at *
  generalize ∑ j ∈ insert (k / N) St, volume.real (S3 j) = s3 at *
  generalize ∑ j ∈ G, ((V j).card : ℝ) = vs at *
  generalize ∑ j ∈ G, (N : ℝ) * r j = rs at *
  generalize volume.real Kb = kb at *
  have p1 : (0 : ℝ) ≤ Ba.card := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ St.card := Nat.cast_nonneg _
  generalize (G.card : ℝ) = g at *
  generalize (Ba.card : ℝ) = ba at *
  generalize (St.card : ℝ) = st at *
  generalize (In.card : ℝ) = i at *
  generalize (K.card : ℝ) = kc at *
  have q1 : √3 / 4 * (N * ba) ≤ N * ba := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ N by linarith) p1]
  have q2 : √3 / 4 * (N * (st + 1)) ≤ (st + 1) * (N + 8) ^ 2 := by
    have : √3 / 4 * (N * (st + 1)) ≤ N * (st + 1) := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ N by linarith) (show 0 ≤ st + 1 by linarith)]
    nlinarith
  have q3 : √3 / 4 * (N * (g + ba + st + i + 1)) = √3 / 4 * (N * g) + √3 / 4 * (N * ba) + √3 / 4 * (N * (st + 1)) + √3 / 4 * (N * i) := by ring
  rw [q3] at hk2
  have q4 : √3 / 4 * ((k : ℝ) + 2) = √3 / 4 * k + √3 / 2 := by ring
  have q5 : √3 / 2 * (vs + kc) = √3 / 2 * vs + √3 / 2 * kc := by ring
  rw [q4, q5] at h1
  linarith
end
end
end E99Hoop.Exchange
end

section -- E99Hoop.Wall.FloorRow
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop.Floor
noncomputable section
theorem ramp_strip_le {X X' : Set R2d} {s N s' N' D T K x : ℝ} (hX : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (hX' : Sep X') (hy' : ∀ p ∈ X', p 1 ≤ 0)
    (hD : 0 ≤ D) (hsub : ∀ p ∈ strip X s N D, p ∈ strip X' s' N' D ∨ (x ≤ p 0 ∧ p 0 ≤ x + 1)) :
    ∑ᶠ p ∈ strip X s N D, ramp T K (-p 1) ≤ ∑ᶠ p ∈ strip X' s' N' D, ramp T K (-p 1) + 3 * (2 * D + 1) := by
  classical
  have hf := strip_finite hX hy s N D
  have hf' := strip_finite hX' hy' s' N' D
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf']
  set S := hf.toFinset with hS
  set S' := hf'.toFinset with hS'
  set F := S.filter fun p => x ≤ p 0 ∧ p 0 ≤ x + 1 with hF
  have hmem : ∀ p ∈ S, p ∈ strip X s N D := fun p hp => (Set.Finite.mem_toFinset hf).1 hp
  have h1 : S ⊆ S' ∪ F := by
    intro p hp
    rcases hsub p (hmem p hp) with h | h
    · exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset hf').2 h)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, h⟩)
  have h2 : ∑ p ∈ S, ramp T K (-p 1) ≤ ∑ p ∈ S' ∪ F, ramp T K (-p 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg h1 fun p _ _ => ramp_nonneg _ _ _
  have h3 : ∑ p ∈ S' ∪ F, ramp T K (-p 1) + ∑ p ∈ S' ∩ F, ramp T K (-p 1) = ∑ p ∈ S', ramp T K (-p 1) + ∑ p ∈ F, ramp T K (-p 1) :=
    Finset.sum_union_inter
  have h4 : 0 ≤ ∑ p ∈ S' ∩ F, ramp T K (-p 1) := Finset.sum_nonneg fun p _ => ramp_nonneg _ _ _
  have h5 : ∑ p ∈ F, ramp T K (-p 1) ≤ F.card := by
    have := Finset.sum_le_card_nsmul F (fun p => ramp T K (-p 1)) 1 fun p _ => ramp_le_one _ _ _
    rwa [nsmul_eq_mul, mul_one] at this
  have h6 : (F.card : ℝ) ≤ (2 * 1 + 1) * (2 * D + 1) := by
    refine card_rect_le (x := x) (y := -D) (hX.mono fun p hp => (hmem p (Finset.mem_filter.1 hp).1).1) zero_le_one hD fun p hp => ?_
    obtain ⟨p1, p2, p3⟩ := Finset.mem_filter.1 hp
    obtain ⟨p4, -, -, p5⟩ := hmem p p1
    exact ⟨p2, p3, p5, by linarith [hy p p4]⟩
  linarith
end
end E99Hoop.Floor
noncomputable section
open E99Hoop.Floor
theorem E99Hoop.RowBound.le_eRim {τ c : ℝ} (h : RowBound τ c) : c ≤ eRim τ := by
  refine le_csInf (rimCosts_nonempty _) ?_
  rintro c' ⟨o, X, hr, hX⟩
  by_contra hlt
  rw [not_le] at hlt
  have h30 := s3_pos
  have hhi := s3_hi
  set δ := (c - c') / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨K₀, C, hKC⟩ := h δ hδ0
  obtain ⟨T, K, s, N, hT, hK, hN, hMK, hMN, hw, hcost⟩ := hX δ hδ0 (max (max K₀ 2) ((|C| + |c - δ| + 6) / δ))
  have hP : 0 < T + K + 1 := by linarith
  have hMK1 : K₀ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hMK
  have hN2 : 2 * (T + K + 1) ≤ N := (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hP.le).trans hMN
  have hN1 : 1 < N := by linarith
  set j := ⌈s⌉ with hj
  have j1 := Int.le_ceil s
  have j2 := Int.ceil_lt_add_one s
  rw [← hj] at j1 j2
  set N' := s + N - j with hN'
  have c0 : ∀ p : R2d, (p + (j : ℝ) • e 0) 0 = p 0 + j := fun p => by simp
  have c1 : ∀ p : R2d, (p + (j : ℝ) • e 0) 1 = p 1 := fun p => by simp
  have h1 := hKC N' K T (o - (j : ℝ) • e 0) {p | p + (j : ℝ) • e 0 ∈ X} (by linarith) hK hMK1 hT
    (fun p hp q hq hne => by
      have := hw.1 _ hp _ hq fun h => hne (add_right_cancel h)
      rwa [dist_add_right] at this)
    (fun p hp => by rw [← c1]; exact hw.2.1 _ hp)
    (fun m _ _ => by
      have : (!₂[(m : ℝ), 0] : R2d) + (j : ℝ) • e 0 = !₂[((m + j : ℤ) : ℝ), 0] := by
        apply ext2 <;> simp
      rw [Set.mem_ofPred_eq, this]
      exact hr (m + j))
    (fun p _ _ _ hp => by
      rw [Set.mem_ofPred_eq, hw.2.2 _ (by rw [c1]; exact hp), mem_unitLattice, mem_unitLattice]
      refine exists_congr fun a => exists_congr fun b => ?_
      rw [sub_add_eq_add_sub, eq_sub_iff_add_eq])
  rw [stretchCost_shift] at h1
  have h2 := ramp_strip_le (X := X) (X' := X) (s := s) (N := N) (s' := j) (N' := N') (D := T + K) (T := T) (K := K) (x := s) hw.1 hw.2.1 hw.1 hw.2.1
    (by linarith) (by
      rintro p ⟨p1, p2, p3, p4⟩
      by_cases h : (j : ℝ) ≤ p 0
      · exact Or.inl ⟨p1, h, by linarith, p4⟩
      · exact Or.inr ⟨p2, by linarith⟩)
  have h3 : stretchCost X T K j N' ≤ stretchCost X T K s N + 6 * (T + K + 1) := by
    unfold stretchCost
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ √3 / 2 by positivity)
    have h5 : N' * (√3 / 4 + T + K / 2) ≤ N * (√3 / 4 + T + K / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h6 : √3 / 2 * (3 * (2 * (T + K) + 1)) ≤ 6 * (T + K + 1) := by
      have : √3 / 2 * (3 * (2 * (T + K) + 1)) ≤ 1 * (3 * (2 * (T + K) + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    linarith
  have h7 : (|C| + |c - δ| + 6) * (T + K + 1) ≤ δ * N := by
    have h8 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le).trans hMN) hδ0.le
    rwa [show δ * ((|C| + |c - δ| + 6) / δ * (T + K + 1)) = (|C| + |c - δ| + 6) * (T + K + 1) by field_simp] at h8
  have h8 : C * (T + K + 1) ≤ |C| * (T + K + 1) := mul_le_mul_of_nonneg_right (le_abs_self C) hP.le
  have h9 : (c - δ) * N - |c - δ| * (T + K + 1) ≤ (c - δ) * N' := by
    have k1 : (c - δ) * (N - N') ≤ |c - δ| * 1 :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    have k2 : |c - δ| * 1 ≤ |c - δ| * (T + K + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have h10 : (c - δ) * N ≤ (c' + 2 * δ) * N := by linarith
  have h11 := le_of_mul_le_mul_right h10 hN
  linarith
end
namespace E99Hoop.Floor
noncomputable section
theorem extend {X : Set R2d} {τ : ℝ} {o : R2d} {T K N : ℝ} (hN : 0 < N) (hT : 0 ≤ T) (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0)
    (hr : ∀ m : ℤ, 0 ≤ (m : ℝ) → (m : ℝ) < N → (!₂[(m : ℝ), 0] : R2d) ∈ X)
    (hl : ∀ p : R2d, 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ unitLattice τ o)) :
    ∃ X', IsWallBelow (unitLattice τ o) X' (T + 1) ∧ HasRow X' ∧
      ∀ p ∈ strip X 0 N (T + K), p ∈ strip X' 0 N (T + K) ∨ (N - 1 ≤ p 0 ∧ p 0 ≤ N - 1 + 1) := by
  set n : ℤ := ⌈N⌉ - 1 with hn
  have n1 : (n : ℝ) < N := by
    have := Int.ceil_lt_add_one N
    rw [hn]
    push_cast
    linarith
  have n2 : N - 1 ≤ n := by
    have := Int.le_ceil N
    rw [hn]
    push_cast
    linarith
  have n0 : 0 ≤ n := by
    have : 0 < ⌈N⌉ := Int.ceil_pos.2 hN
    omega
  have n0' : (0 : ℝ) ≤ n := by exact_mod_cast n0
  set X' : Set R2d := {p | (p ∈ X ∧ 0 ≤ p 0 ∧ p 0 ≤ n ∧ -(T + K) ≤ p 1) ∨ (∃ m : ℤ, p = !₂[(m : ℝ), 0]) ∨
    (p ∈ unitLattice τ o ∧ p 1 < -(T + 1) ∧ (p 0 < 0 ∨ n < p 0 ∨ p 1 < -(T + K)))} with hX'
  have rowsep : ∀ m k : ℤ, m ≠ k → 1 ≤ dist (!₂[(m : ℝ), 0] : R2d) !₂[(k : ℝ), 0] := by
    intro m k hmk
    apply one_le_dist
    have h2 : (1 : ℤ) ≤ (m - k) ^ 2 := by
      have h5 : 0 < (m - k) ^ 2 := by
        have := sub_ne_zero.2 hmk
        positivity
      omega
    have h3 : (1 : ℝ) ≤ ((m : ℝ) - k) ^ 2 := by exact_mod_cast h2
    simpa using h3
  have inRow : ∀ p ∈ X, 0 ≤ p 0 → p 0 ≤ n → ∀ m : ℤ, p ≠ !₂[(m : ℝ), 0] → 1 ≤ dist p !₂[(m : ℝ), 0] := by
    intro p hp p0 pn m hne
    have base : ∀ k : ℤ, 0 ≤ k → k ≤ n → p ≠ !₂[(k : ℝ), 0] → 1 ≤ (p 0 - k) ^ 2 + p 1 ^ 2 := by
      intro k k0 kn hpk
      have k0' : (0 : ℝ) ≤ k := by exact_mod_cast k0
      have kn' : (k : ℝ) ≤ n := by exact_mod_cast kn
      have h1 := hs p hp _ (hr k k0' (by linarith)) hpk
      have h2 : (1 : ℝ) ≤ dist p !₂[(k : ℝ), 0] ^ 2 := one_le_pow₀ h1
      rw [dist_sq_eq] at h2
      simpa using h2
    rcases lt_or_ge m 0 with hm | hm
    · by_cases h0 : p = !₂[((0 : ℤ) : ℝ), 0]
      · rw [h0]
        exact rowsep 0 m hm.ne'
      · have h1 := base 0 le_rfl n0 h0
        have hm' : (m : ℝ) < 0 := by exact_mod_cast hm
        apply one_le_dist
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
        push_cast at h1
        nlinarith
    · rcases le_or_gt m n with hmn | hmn
      · apply one_le_dist
        have := base m hm hmn hne
        simpa using this
      · by_cases h0 : p = !₂[(n : ℝ), 0]
        · rw [h0]
          exact rowsep n m hmn.ne
        · have h1 := base n n0 le_rfl h0
          have hm' : (n : ℝ) < m := by exact_mod_cast hmn
          apply one_le_dist
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
          nlinarith
  have far : ∀ p q : R2d, q 1 + 1 ≤ p 1 → 1 ≤ dist p q := by
    intro p q h
    have := (abs_le.1 (abs_sub1_le p q)).2
    linarith
  have inLow : ∀ p ∈ X, 0 ≤ p 0 → p 0 ≤ n → -(T + K) ≤ p 1 → ∀ q ∈ unitLattice τ o, q 1 < -(T + 1) → p ≠ q → 1 ≤ dist p q := by
    intro p hp p0 pn p1 q hq q1 hne
    by_cases h : p 1 < -T
    · exact sep_unitLattice τ o p ((hl p p0 (by linarith) p1 h).1 hp) q hq hne
    · exact far p q (by linarith)
  have rowLow : ∀ (m : ℤ) (q : R2d), q 1 < -(T + 1) → 1 ≤ dist (!₂[(m : ℝ), 0] : R2d) q := by
    intro m q hq
    refine far _ q ?_
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  refine ⟨X', ⟨?_, ?_, ?_⟩, fun m => Or.inr (Or.inl ⟨m, rfl⟩), ?_⟩
  · rintro p (⟨hp, p0, pn, p1⟩ | ⟨m, rfl⟩ | ⟨hp, p1, -⟩) q (⟨hq, q0, qn, q1⟩ | ⟨k, rfl⟩ | ⟨hq, q1, -⟩) hne
    · exact hs p hp q hq hne
    · exact inRow p hp p0 pn k hne
    · exact inLow p hp p0 pn p1 q hq q1 hne
    · rw [dist_comm]
      exact inRow q hq q0 qn m hne.symm
    · exact rowsep m k fun h => hne (by rw [h])
    · exact rowLow m q q1
    · rw [dist_comm]
      exact inLow q hq q0 qn q1 p hp p1 hne.symm
    · rw [dist_comm]
      exact rowLow k p p1
    · exact sep_unitLattice τ o p hp q hq hne
  · rintro p (⟨hp, -⟩ | ⟨m, rfl⟩ | ⟨-, p1, -⟩)
    · exact hy p hp
    · simp
    · linarith
  · intro p p1
    constructor
    · rintro (⟨hp, p0, pn, p2⟩ | ⟨m, rfl⟩ | ⟨hp, -⟩)
      · exact (hl p p0 (by linarith) p2 (by linarith)).1 hp
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at p1
        linarith
      · exact hp
    · intro hp
      by_cases h : 0 ≤ p 0 ∧ p 0 ≤ n ∧ -(T + K) ≤ p 1
      · exact Or.inl ⟨(hl p h.1 (by linarith [h.2.1]) h.2.2 (by linarith)).2 hp, h⟩
      · refine Or.inr (Or.inr ⟨hp, p1, ?_⟩)
        by_contra hcon
        push Not at hcon
        exact h hcon
  · rintro p ⟨p1, p2, p3, p4⟩
    by_cases h : p 0 ≤ n
    · exact Or.inl ⟨Or.inl ⟨p1, p2, h, p4⟩, p2, p3, p4⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
end
end E99Hoop.Floor
noncomputable section
open E99Hoop.Floor
theorem E99Hoop.rowBound_floor {b : ℝ} (h : ExistsWave b) (hb : 0 ≤ b) : RowBound (π / 6) b := by
  obtain ⟨C, hC, hst⟩ := stretch_ge h hb
  intro δ hδ
  refine ⟨max 10 (40 / δ), C + 6, fun N K T o X hN hK hK0 hT hs hy hr hl => ?_⟩
  have h30 := s3_pos
  have hhi := s3_hi
  obtain ⟨X', hw, hr', hsub⟩ := extend hN hT hs hy hr hl
  have h1 := hst X' o T K 0 N hw hr' hT ((le_max_left _ _).trans hK0) hN.le
  have h2 := ramp_strip_le (T := T) (K := K) hs hy hw.1 hw.2.1 (by linarith) hsub
  have h3 : stretchCost X' T K 0 N ≤ stretchCost X T K 0 N + 6 * (T + K + 1) := by
    unfold stretchCost
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ √3 / 2 by positivity)
    have h6 : √3 / 2 * (3 * (2 * (T + K) + 1)) ≤ 1 * (3 * (2 * (T + K) + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h5 : 40 / K ≤ δ := by
    have := (le_max_right _ _).trans hK0
    rw [div_le_iff₀ hδ] at this
    rw [div_le_iff₀ hK]
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hN.le
  linarith
end
namespace E99Hoop.Floor
noncomputable section
end
end E99Hoop.Floor
noncomputable section
open E99Hoop.Floor
theorem E99Hoop.cStar_nonneg : 0 ≤ cStar := cStarFloor existsWave_zero le_rfl
end
namespace E99Hoop.Floor
noncomputable section
end
end E99Hoop.Floor
end

section -- E99Hoop.Corner.Statements
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT supportFn)
namespace E99Hoop.Corner
open E99Hoop.SecOne E99Hoop.Close
def RingBound : Prop :=
  ∃ κ₀ > (0 : ℝ), ∃ K₀ : ℕ, ∃ R₀ : ℝ, ∀ (n : ℕ) (A X : Finset R2d) (o : R2d) (R δ : ℝ), Ring n A X o R δ → R₀ ≤ R → δ ≤ κ₀ * R →
    smallW A X ≤ K₀ ∧ ((edgesT A).card : ℤ) - X.card ≤ K₀
def StripRev : Prop :=
  ∀ K : ℕ, ∃ R₀ : ℝ, ∀ (n : ℕ) (A X : Finset R2d) (o : R2d) (R δ : ℝ), Ring n A X o R δ → R₀ ≤ R → (innerStrips A X).card ≤ K →
    2 * (posStrips A X).card ≤ (innerStrips A X).card
def StripThick : Prop :=
  ∃ R₀ : ℝ, ∀ (n : ℕ) (A X : Finset R2d) (o : R2d) (R δ : ℝ), Ring n A X o R δ → R₀ ≤ R → ∀ (p : R2d × R2d) (φ : ℝ), IsConn A X p →
    p.1 - p.2 = J (e φ) →
      thick A X φ = ∑ q ∈ crossSet A X p, inner ℝ (e φ) (q.2 - q.1) ∧ (∀ q ∈ crossSet A X p, √3 / 2 < inner ℝ (e φ) (q.2 - q.1)) ∧
        (crossSet A X p).card = hopLen (core A) p
def StripBetween : Prop :=
  ∀ K : ℕ, ∃ (C₀ : ℕ) (R₀ η : ℝ), 0 < η ∧ ∀ (n : ℕ) (A X : Finset R2d) (o : R2d) (R δ ε : ℝ) (v : ℕ → R2d) (φ : ℕ → ℝ), Ring n A X o R δ →
    R₀ ≤ R → δ ≤ η * R → ε ≤ η → (innerStrips A X).card ≤ K → Walk X o R ε v φ → ∀ (q : R2d × R2d) (α : ℝ) (i₁ i i₂ : ℕ),
      q.2 - q.1 = e α → i₁ + C₀ ≤ i → i + C₀ ≤ i₂ → |φ i₁ - α| ≤ Real.pi / 6 → |φ i₂ - α| ≤ Real.pi / 6 →
      q ∈ crossSet A X (v (i₁ + 1), v i₁) → q ∈ crossSet A X (v (i₂ + 1), v i₂) → IsConn A X (v (i + 1), v i) →
        q ∈ crossSet A X (v (i + 1), v i)
def InnerCount : Prop :=
  ∀ (n : ℕ) (A X : Finset R2d) (o : R2d) (R δ : ℝ), Ring n A X o R δ →
    ((innerStrips A X).card : ℤ) ≤ 4 * (((edgesT A).card : ℤ) - X.card) + 14
def FewSides : Prop :=
  ∀ (n : ℕ) (A X : Finset R2d) (o : R2d) (R δ : ℝ), Ring n A X o R δ →
    ((((ccwSides X).filter (fun s => ¬ IsConn A X (s.2, s.1))).card : ℕ) : ℤ) ≤ 5 * smallW A X
def OutsideCount : Prop :=
  ∀ K₀ : ℕ, ∃ K₁ : ℕ, ∀ (n : ℕ) (A X : Finset R2d) (o : R2d) (R δ : ℝ), Ring n A X o R δ → smallW A X ≤ K₀ →
    ((edgesT A).card : ℤ) - X.card ≤ K₀ → K₁ ≤ R → K₁ * δ ≤ R →
      (A.filter (fun x => x ∉ convexHull ℝ (X : Set R2d))).card ≤
        ∑ s ∈ (ccwSides X).filter (fun s => IsConn A X (s.2, s.1)), hopLen (core A) (s.2, s.1) + K₁
def WalkExists : Prop :=
  ∀ ε > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ R₀ : ℝ, ∀ (n : ℕ) (A X : Finset R2d) (o : R2d) (R δ : ℝ), Ring n A X o R δ → R₀ ≤ R → δ ≤ κ * R →
    ∃ v φ, Walk X o R ε v φ
def NearStrip : Prop :=
  ∀ (K : ℕ), ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ R₀ : ℝ, ∀ (n : ℕ) (A X : Finset R2d) (o : R2d) (R δ : ℝ) (v : ℕ → R2d) (φ : ℕ → ℝ),
    Ring n A X o R δ → R₀ ≤ R → δ ≤ η * R → Walk X o R η v φ →
    ((Finset.range X.card).filter (fun i => ¬ IsConn A X (v (i + 1), v i))).card ≤ K → (innerStrips A X).card ≤ K →
      ∀ θ, ∃ i, IsConn A X (v (i + 1), v i) ∧ ∃ k : ℤ, |θ + k * (2 * Real.pi) - φ i| ≤ ε ∧ |thick A X θ - thick A X (φ i)| ≤ ε
def PerimeterThick : Prop :=
  ∀ (n : ℕ) (A X : Finset R2d) (o : R2d) (R δ : ℝ), Ring n A X o R δ →
    ((edgesT A).card : ℝ) - X.card ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), thick A X θ
def LayerExists : Prop :=
  ∃ K : ℕ, ∀ ε > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ R₀ : ℝ, ∀ (n : ℕ) (A X : Finset R2d) (o : R2d) (R δ : ℝ), Ring n A X o R δ → R₀ ≤ R → δ ≤ κ * R →
    ∃ (M : ℕ) (m : ℤ) (v : ℕ → R2d) (φ : ℕ → ℝ) (C : ℕ → Finset (Fin M)) (α a b : Fin M → ℝ),
      Member A X o R ε K v φ (fun i => (C i).card) ∧ ArcData (thick A X) φ K M m C α a b ε
def ArcLimit : Prop :=
  ∀ (K : ℕ) (H : ℕ → ℝ → ℝ) (φ : ℕ → ℕ → ℝ) (M : ℕ → ℕ) (m : ℕ → ℤ) (C : ∀ k, ℕ → Finset (Fin (M k))) (α a b : ∀ k, Fin (M k) → ℝ) (ε : ℕ → ℝ),
    (∀ k, ArcData (H k) (φ k) K (M k) (m k) (C k) (α k) (a k) (b k) (ε k)) → Filter.Tendsto ε Filter.atTop (nhds 0) →
    ∃ (N : ℕ) (m' : ℤ) (α' a' b' : Fin N → ℝ) (H' : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N)), LimitData N m' α' a' b' H' Z S ∧
      ∀ η > (0 : ℝ), ∀ k₀ : ℕ, ∃ k ≥ k₀, (∀ θ, |H k θ - H' θ| ≤ η) ∧
        ∀ i, (C k i).Nonempty → (∀ z ∈ Z, η ≤ |φ k i - z|) → (C k i).card = (S (φ k i)).card
def Pattern (B : ℕ) (Y ρ : ℝ) (Q : Finset (ℝ × ℝ)) : Prop :=
  (∀ c ∈ Q, 3 ≤ c.1 ∧ c.1 ≤ B - 3 ∧ √3 / 2 + ρ ≤ c.2 ∧ c.2 ≤ Y ∧ (1 + ρ ≤ c.2 ∨ ∃ k : ℤ, c.1 = k + 1 / 2)) ∧
    ∀ c ∈ Q, ∀ c' ∈ Q, c ≠ c' → 1 ≤ (c.1 - c'.1) ^ 2 + (c.2 - c'.2) ^ 2
def Glue : Prop :=
  ∀ (H f : ℝ → ℝ), Continuous H → Function.Periodic H (2 * Real.pi) → Continuous f → Function.Periodic f (2 * Real.pi) →
    (∀ θ, f (θ + Real.pi) = -f θ) → ∀ ε₀ > (0 : ℝ), (∀ θ, ε₀ ≤ H θ + f θ) → ∀ (B : ℕ) (Y ρ : ℝ), 0 < ρ →
    ∃ η > (0 : ℝ), ∃ R₀ : ℝ, ∀ (A X : Finset R2d) (o : R2d) (R : ℝ) (K : ℕ) (v : ℕ → R2d) (φ : ℕ → ℝ) (r : ℕ → ℕ),
      Member A X o R η K v φ r → R₀ ≤ R → (∀ θ, |thick A X θ - H θ| ≤ η) → ∀ (T : Finset ℕ) (Q : ℕ → Finset (ℝ × ℝ)),
        (∀ t ∈ T, (t + 1) * B ≤ X.card) → (∀ t ∈ T, Pattern B Y ρ (Q t)) →
        (∀ t ∈ T, ∀ c ∈ Q t, c.2 ≤ H (φ (t * B)) + f (φ (t * B)) - ε₀) →
        ∃ A' : Finset R2d, A'.card = (A.filter (fun x => x ∈ convexHull ℝ (X : Set R2d))).card + ∑ t ∈ T, (Q t).card ∧
          Sep (A' : Set R2d) ∧ Metric.diam (A' : Set R2d) < Metric.diam (A : Set R2d)
def Rebuild : Prop :=
  ∀ (N : ℕ) (m : ℤ) (α a b : Fin N → ℝ) (H : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N)), LimitData N m α a b H Z S → ∀ K : ℕ,
    ∃ η > (0 : ℝ), ∃ R₀ : ℝ, ∀ (A X : Finset R2d) (o : R2d) (R : ℝ) (v : ℕ → R2d) (φ : ℕ → ℝ) (r : ℕ → ℕ),
      Member A X o R η K v φ r → R₀ ≤ R → (∀ θ, |thick A X θ - H θ| ≤ η) →
      (∀ i, r i ≠ 0 → (∀ z ∈ Z, η ≤ |φ i - z|) → r i = (S (φ i)).card) →
        ∃ A' : Finset R2d, A.card ≤ A'.card ∧ Sep (A' : Set R2d) ∧ Metric.diam (A' : Set R2d) < Metric.diam (A : Set R2d)
end E99Hoop.Corner
end

section -- E99Hoop.LargeCell.Base
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
variable (S : LexSeq)
namespace LexSeq
theorem test {g : R2d → ℝ} {K : ℝ} (hK : 0 ≤ K) (hg : ∀ x, |g x| ≤ 1) (hL : ∀ x y, |g x - g y| ≤ K * ‖x - y‖) :
    S.Negl (fun k => |∑ p ∈ edgesT (S.A k), g (S.pl k p) - ∑ X ∈ excCells (S.A k), ∑ p ∈ ccwSides X, share X * g (S.pl k p)|) := by
  intro ε hε
  have hK1 : 0 < 4 * (1 + K) := by linarith
  have h0 : 0 < min 1 (ε / (4 * (1 + K))) := lt_min one_pos (by positivity)
  obtain ⟨δ, κ, c, hδ, hδ1, hκ, hc, hc1, hT, hk⟩ := S.sat h0 (min_le_left _ _)
  set ε' := min 1 (ε / (4 * (1 + K))) with hε'
  have hle : 4 * (1 + K) * ε' ≤ ε := by
    have h1 := min_le_right 1 (ε / (4 * (1 + K)))
    rw [le_div_iff₀ hK1] at h1
    linarith
  filter_upwards [hk, S.R_ge (2 * (Real.pi / c) / ε)] with k hk hbig
  obtain ⟨hr, Bad, -, -, h1, h2, -⟩ := hk
  have hR := S.R_pos k
  have hD : 0 < Metric.diam (S.A k : Set R2d) := by
    have : Metric.diam (S.A k : Set R2d) = 2 * S.R k := S.D_eq k
    linarith
  have h3 : |∑ p ∈ edgesT (S.A k), g (S.pl k p) - ∑ X ∈ excCells (S.A k), ∑ p ∈ ccwSides X, share X * g (S.pl k p)| ≤
      ∑ j ∈ Finset.range (rimM δ), |rimF (S.A k) (S.o k) (S.R k) δ j - rimW (S.A k) (S.o k) (S.R k) δ j| +
        innerW (S.A k) (S.o k) (S.R k) δ + 2 * (K * δ) * (edgesT (S.A k)).card + Real.pi / c :=
    sum_test_le (S.lex k) (S.three k) hT hD hδ hκ hc hc1 hr g hg (by positivity)
      (fun j x hx => (hL _ _).trans (mul_le_mul_of_nonneg_left hx.le hK))
  have h4 := S.card_edgesT_le k
  rw [div_le_iff₀ hε] at hbig
  have h5 : 2 * (K * δ) * ((edgesT (S.A k)).card : ℝ) ≤ 2 * (K * (ε' / 1000)) * (7 * S.R k) :=
    mul_le_mul (by nlinarith) h4 (Nat.cast_nonneg _) (by positivity)
  have h6 : 0 ≤ K * ε' * S.R k := by positivity
  have h7 : 0 ≤ ε' * S.R k := by positivity
  have h8 := mul_le_mul_of_nonneg_right hle hR.le
  nlinarith
theorem inner_F {r : ℝ} (hr : r < 1) : S.Negl (fun k => (((edgesT (S.A k)).filter (fun p => ‖S.pl k p‖ ≤ r)).card : ℝ)) := by
  have hδ : 0 < 1 - r := by linarith
  obtain ⟨c₀, hc₀, h⟩ := S.round (κ := (1 - r) / 100) (by positivity)
  have hc : 0 < min c₀ ((1 - r) / 100) := lt_min hc₀ (by positivity)
  refine (negl_const (S := S) (Real.pi / min c₀ ((1 - r) / 100))).mono ?_
  filter_upwards [h] with k hk
  have hR := S.R_pos k
  have hD : 0 < Metric.diam (S.A k : Set R2d) := by
    have : Metric.diam (S.A k : Set R2d) = 2 * S.R k := S.D_eq k
    linarith
  refine le_trans ?_ (card_long_le (S.lex k) (S.three k) hc)
  have hsub : (edgesT (S.A k)).filter (fun p => ‖S.pl k p‖ ≤ r) ⊆
      (edgesT (S.A k)).filter (fun p => min c₀ ((1 - r) / 100) * Metric.diam (S.A k : Set R2d) < dist p.1 p.2) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨h1, ?_⟩
    by_contra hle
    have h3 : 1 - 3 * (1 - r) / 100 ≤ ‖S.pl k p‖ := le_place_sharp hD le_rfl (min_le_right _ _) (hk.mono (min_le_left _ _)) h1 (not_lt.1 hle)
    linarith
  exact_mod_cast Finset.card_le_card hsub
theorem inner_exc {r : ℝ} (hr : r < 1) : S.Negl (fun k => (((S.exS k).filter (fun x => ‖S.pl k x.2‖ ≤ r)).card : ℝ)) := by
  intro ε hε
  have h0 : 0 < min 1 (min (ε / 5) (1 - r)) := lt_min one_pos (lt_min (by positivity) (by linarith))
  obtain ⟨δ, κ, c, hδ, hδ1, hκ, hc, hc1, hT, hk⟩ := S.sat h0 (min_le_left _ _)
  have e1 : min 1 (min (ε / 5) (1 - r)) ≤ ε / 5 := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : min 1 (min (ε / 5) (1 - r)) ≤ 1 - r := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [hk] with k hk
  obtain ⟨-, Bad, -, -, -, h2, -⟩ := hk
  have hR := S.R_pos k
  have h3 := inner_shares_le (S.lex k) hT (S.o k) (S.R k)
  rw [S.card_exS_filter k (fun p => ‖S.pl k p‖ ≤ r)]
  have h4 : ∑ X ∈ excCells (S.A k), (((ccwSides X).filter (fun p => ‖S.pl k p‖ ≤ r)).card : ℝ) ≤
      5 * ∑ X ∈ excCells (S.A k), ∑ _p ∈ (ccwSides X).filter (fun p => ‖place (S.o k) (S.R k) p‖ ≤ 1 - δ), share X := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X hX => ?_
    have h5 := fifth_le_share (S.lex k) hX
    have h6 : (((ccwSides X).filter (fun p => ‖S.pl k p‖ ≤ r)).card : ℝ) ≤
        ((ccwSides X).filter (fun p => ‖place (S.o k) (S.R k) p‖ ≤ 1 - δ)).card := by
      refine Nat.cast_le.2 (Finset.card_le_card (Finset.monotone_filter_right _ fun p _ hp => ?_))
      exact le_trans hp (by linarith)
    rw [Finset.sum_const, nsmul_eq_mul]
    have h7 : (0 : ℝ) ≤ ((ccwSides X).filter (fun p => ‖place (S.o k) (S.R k) p‖ ≤ 1 - δ)).card := Nat.cast_nonneg _
    nlinarith
  have h8 := mul_le_mul_of_nonneg_right e1 hR.le
  linarith
theorem card_start_le (k : ℕ) (P : R2d → Prop) : (((S.st k).filter (fun p => P (S.pl k p))).card : ℝ) ≤
    ((edgesT (S.A k)).filter (fun p => P (S.pl k p))).card + ((S.exS k).filter (fun x => P (S.pl k x.2))).card := by
  have hsub : (S.st k).filter (fun p => P (S.pl k p)) ⊆ (edgesT (S.A k)).filter (fun p => P (S.pl k p)) ∪
      ((S.exS k).filter (fun x => P (S.pl k x.2))).image (fun x => revDart x.2) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    rcases strip_start_cases (S.lex k) (S.three k) (S.mem_st.1 h1) with h3 | ⟨X, hX, h3⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_edgesT.2 h3, h2⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨X, revDart p⟩, Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨hX, mem_ccwSides.2 h3⟩, ?_⟩, rfl⟩)
      show P (place _ _ (revDart p))
      rw [place_revDart]
      exact h2
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  exact_mod_cast h1
theorem card_end_eq_le (k : ℕ) (P : R2d → Prop) : (((S.st k).filter (fun p => P (S.pl k (S.fin k p)))).card : ℝ) ≤
    ((S.st k).filter (fun p => P (S.pl k p))).card := by
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (S.rv k) (fun p hp => ?_) (fun p hp q hq hpq => ?_))
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨S.rv_mem h1, ?_⟩)
    rw [S.pl_rv]
    exact h2
  · have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).1
    rw [← S.rv_rv h1, ← S.rv_rv h2, hpq]
theorem inner_start {r : ℝ} (hr : r < 1) : S.Negl (fun k => (((S.st k).filter (fun p => ‖S.pl k p‖ ≤ r)).card : ℝ)) :=
  ((S.inner_F hr).add (S.inner_exc hr)).mono (Eventually.of_forall fun k => S.card_start_le k (fun y => ‖y‖ ≤ r))
theorem inner_end {r : ℝ} (hr : r < 1) : S.Negl (fun k => (((S.st k).filter (fun p => ‖S.pl k (S.fin k p)‖ ≤ r)).card : ℝ)) :=
  (S.inner_start hr).mono (Eventually.of_forall fun k => S.card_end_eq_le k (fun y => ‖y‖ ≤ r))
theorem ball_F_sharp (y : R2d) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ k in U, (((edgesT (S.A k)).filter (fun p => ‖S.pl k p - y‖ ≤ w)).card : ℝ) ≤ 14 * w * S.R k := by
  filter_upwards [S.R_ge ((Real.pi / w + 1) / w)] with k hk
  have hR := S.R_pos k
  rw [div_le_iff₀ hw] at hk
  have hDR : Metric.diam (S.A k : Set R2d) = 2 * S.R k := S.D_eq k
  have hsub : (edgesT (S.A k)).filter (fun p => ‖S.pl k p - y‖ ≤ w) ⊆
      (edgesT (S.A k)).filter (fun p => w * Metric.diam (S.A k : Set R2d) < dist p.1 p.2) ∪
        (ccwSides (diamPoints (S.A k))).filter (fun p => dist p.1 (S.o k + S.R k • y) ≤ 2 * w * S.R k) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    by_cases h3 : w * Metric.diam (S.A k : Set R2d) < dist p.1 p.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h3⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨by rw [ccwSides_diamPoints]; exact h1, ?_⟩)
      have h4 := dist_fst_midpt p
      have h5 : dist (midpt p) (S.o k + S.R k • y) = S.R k * ‖S.pl k p - y‖ := by
        have e : midpt p - (S.o k + S.R k • y) = S.R k • (S.pl k p - y) := by
          show _ = S.R k • ((S.R k)⁻¹ • (midpt p - S.o k) - y)
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
          abel
        rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hR.le]
      have h6 := dist_triangle p.1 (midpt p) (S.o k + S.R k • y)
      have h7 := mul_le_mul_of_nonneg_left h2 hR.le
      rw [hDR] at h3
      linarith
  have h1 : (((edgesT (S.A k)).filter (fun p => ‖S.pl k p - y‖ ≤ w)).card : ℝ) ≤
      ((edgesT (S.A k)).filter (fun p => w * Metric.diam (S.A k : Set R2d) < dist p.1 p.2)).card +
        ((ccwSides (diamPoints (S.A k))).filter (fun p => dist p.1 (S.o k + S.R k • y) ≤ 2 * w * S.R k)).card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := card_long_le (S.lex k) (S.three k) hw
  have h3 := card_sides_diam_ball_le (S.lex k) (S.o k + S.R k • y) (s := 2 * w * S.R k) (by positivity)
  have h4 := Real.pi_lt_d2
  have h5 : 0 < w * S.R k := by positivity
  nlinarith
theorem ball_F {y : R2d} (_hy : ‖y‖ = 1) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ k in U, (((edgesT (S.A k)).filter (fun p => ‖S.pl k p - y‖ ≤ w)).card : ℝ) ≤ 200 * w * S.R k := by
  filter_upwards [S.ball_F_sharp y hw] with k hk
  have h5 : 0 < w * S.R k := mul_pos hw (S.R_pos k)
  linarith
noncomputable def bmp (y : R2d) (w : ℝ) (x : R2d) : ℝ := max 0 (1 - max 0 (‖x - y‖ / w - 1))
theorem ball_exc_sharp (y : R2d) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ k in U, (((S.exS k).filter (fun x => ‖S.pl k x.2 - y‖ ≤ w)).card : ℝ) ≤ 145 * w * S.R k := by
  have b0 : ∀ x, 0 ≤ bmp y w x := fun x => le_max_left _ _
  have b1 : ∀ x, bmp y w x ≤ 1 := fun x => max_le zero_le_one (by linarith [le_max_left 0 (‖x - y‖ / w - 1)])
  have b2 : ∀ x, ‖x - y‖ ≤ w → bmp y w x = 1 := fun x hx => by
    have h1 : ‖x - y‖ / w - 1 ≤ 0 := by
      have := (div_le_one hw).2 hx
      linarith
    unfold bmp
    rw [max_eq_left h1]
    norm_num
  have b3 : ∀ x, ¬ ‖x - y‖ ≤ 2 * w → bmp y w x = 0 := fun x hx => by
    have h1 : 1 ≤ ‖x - y‖ / w - 1 := by
      have : 2 ≤ ‖x - y‖ / w := (le_div_iff₀ hw).2 (not_le.1 hx).le
      linarith
    unfold bmp
    exact max_eq_left (by linarith [le_max_right 0 (‖x - y‖ / w - 1)])
  have b4 : ∀ x x', |bmp y w x - bmp y w x'| ≤ 1 / w * ‖x - x'‖ := fun x x' => by
    refine (tf_abs_max_sub _ _).trans ?_
    have e1 : 1 - max 0 (‖x - y‖ / w - 1) - (1 - max 0 (‖x' - y‖ / w - 1)) = -(max 0 (‖x - y‖ / w - 1) - max 0 (‖x' - y‖ / w - 1)) := by ring
    rw [e1, abs_neg]
    refine (tf_abs_max_sub _ _).trans ?_
    have e2 : ‖x - y‖ / w - 1 - (‖x' - y‖ / w - 1) = 1 / w * (‖x - y‖ - ‖x' - y‖) := by ring
    rw [e2, abs_mul, abs_of_pos (by positivity : 0 < 1 / w)]
    refine mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)) (by positivity)
    congr 1
    abel
  filter_upwards [S.test (by positivity) (fun x => abs_le.2 ⟨by linarith [b0 x], b1 x⟩) b4 w hw, S.ball_F_sharp y (by positivity : 0 < 2 * w)] with k h1 h2
  have hR := S.R_pos k
  have h3 : ∑ p ∈ edgesT (S.A k), bmp y w (S.pl k p) ≤ ((edgesT (S.A k)).filter (fun p => ‖S.pl k p - y‖ ≤ 2 * w)).card := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with h
    · exact b1 _
    · rw [b3 _ h]
  have h4 : (((S.exS k).filter (fun x => ‖S.pl k x.2 - y‖ ≤ w)).card : ℝ) ≤
      5 * ∑ X ∈ excCells (S.A k), ∑ p ∈ ccwSides X, share X * bmp y w (S.pl k p) := by
    rw [S.card_exS_filter k (fun p => ‖S.pl k p - y‖ ≤ w), Finset.mul_sum]
    refine Finset.sum_le_sum fun X hX => ?_
    rw [Finset.card_filter, Finset.mul_sum]
    push_cast
    refine Finset.sum_le_sum fun p _ => ?_
    have h5 := fifth_le_share (S.lex k) hX
    split_ifs with h
    · rw [b2 _ h]
      linarith
    · have := mul_nonneg (by linarith : 0 ≤ share X) (b0 (S.pl k p))
      linarith
  have h6 := (abs_le.1 h1).1
  linarith
theorem ball_exc {y : R2d} (_hy : ‖y‖ = 1) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ k in U, (((S.exS k).filter (fun x => ‖S.pl k x.2 - y‖ ≤ w)).card : ℝ) ≤ 200 * w * S.R k := by
  filter_upwards [S.ball_exc_sharp y hw] with k hk
  have h5 : 0 < w * S.R k := mul_pos hw (S.R_pos k)
  linarith
theorem ball_start {y : R2d} (_hy : ‖y‖ = 1) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ k in U, (((S.st k).filter (fun p => ‖S.pl k p - y‖ ≤ w)).card : ℝ) ≤ 200 * w * S.R k := by
  filter_upwards [S.ball_exc_sharp y hw, S.ball_F_sharp y hw] with k h1 h2
  have h3 := S.card_start_le k (fun z => ‖z - y‖ ≤ w)
  have h5 : 0 < w * S.R k := mul_pos hw (S.R_pos k)
  linarith
theorem ball_end {y : R2d} (hy : ‖y‖ = 1) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ k in U, (((S.st k).filter (fun p => ‖S.pl k (S.fin k p) - y‖ ≤ w)).card : ℝ) ≤ 200 * w * S.R k := by
  filter_upwards [S.ball_start hy hw] with k h1
  exact (S.card_end_eq_le k (fun z => ‖z - y‖ ≤ w)).trans h1
end LexSeq
end E99Hoop.LargeC
end

section -- E99Hoop.Cut.Entries
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
namespace Cut
variable {Q : Cut} {Y B : Finset R2d} {𝒯 : Finset (Finset R2d)} {d : R2d}
theorem Skew.neg (h : Q.Skew d) : Q.Skew (-d) := by
  refine ⟨by rw [norm_neg]; exact h.1, fun k => ?_⟩
  rw [cross_neg_left, abs_neg]
  exact h.2 k
theorem mid_neg (k : ℕ) : Q.Mid (-d) k ↔ Q.Mid d k := by
  rw [Mid, Mid, cross_neg_left, cross_neg_right, neg_mul_neg]
theorem Skew.pos_of_close (h : Q.Skew d) (hσ : Q.σ ≤ 1 / 100) {k : ℕ} {a p v : R2d} (hv : dist v a ≤ Q.σ) (hp : dist p (nbr Q.θ a k) ≤ Q.σ)
    (h0 : 0 < cross d (p - v)) : 0 < cross d (e (Q.θ + k * (π / 3))) := by
  have e1 : cross d (p - v) = cross d (e (Q.θ + k * (π / 3))) + cross d ((p - nbr Q.θ a k) - (v - a)) := by
    rw [← cross_add_right, nbr]
    congr 1
    abel
  have k1 := abs_cross_le d ((p - nbr Q.θ a k) - (v - a))
  have k2 : ‖(p - nbr Q.θ a k) - (v - a)‖ ≤ dist p (nbr Q.θ a k) + dist v a := by
    rw [dist_eq_norm p, dist_eq_norm v]
    exact norm_sub_le _ _
  rw [h.1, one_mul] at k1
  have k3 := (abs_le.1 k1).2
  rcases le_abs.1 (h.2 k) with k4 | k4 <;> linarith
theorem mid_of_enters (h : Q.Skew d) (hσ : Q.σ ≤ 1 / 100) {T : Finset R2d} {v p q a : R2d} {k : ℕ} (hT : TriOf T v p q) (hv : dist v a ≤ Q.σ)
    (hp : dist p (nbr Q.θ a k) ≤ Q.σ) (hq : dist q (nbr Q.θ a (k + 1)) ≤ Q.σ) (he : Enters T v d) : Q.Mid d k := by
  obtain ⟨p', q', hT', h1, h2⟩ := he
  obtain ⟨rfl, rfl⟩ := hT.unique_first hT'
  have k2 := h.pos_of_close hσ hv hq h2
  have h1' : 0 < cross (-d) (p' - v) := by rwa [cross_neg_left, ← cross_swap]
  have k1 := h.neg.pos_of_close hσ hv hp h1'
  rw [cross_neg_left, ← cross_swap] at k1
  exact mul_pos k1 k2
theorem GoodLevel.entries : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Cut) (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (B : Finset R2d), Q.GoodLevel Y 𝒯 B →
    ∀ d : R2d, Q.Skew d → GenDir Y d → ∀ V₁ V₂ : Finset R2d, (∀ v ∈ V₁, ¬ Q.Above v ∧ ∃ T ∈ Q.up 𝒯, Enters T v d) →
      (∀ v ∈ V₂, ¬ Q.Above v ∧ ∃ T ∈ Q.up 𝒯, Enters T v (-d)) →
      √3 / 4 * (V₁.card + V₂.card : ℝ) ≤ (volume (Q.upSet 𝒯 ∩ Q.lowD d)).toReal + C * (Q.σ * Q.ℓ + B.card + 1) := by
  refine ⟨400000, by norm_num, fun Q Y 𝒯 B h d hs hd V₁ V₂ hV₁ hV₂ => ?_⟩
  classical
  have h0 := h.σ0
  have hl := h.len
  have hs3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  set 𝒮 := (Q.up 𝒯).filter fun T => ∃ v, ¬ Q.Above v ∧ (Enters T v d ∨ Enters T v (-d)) with h𝒮
  have hsub : 𝒮 ⊆ 𝒯 := (Finset.filter_subset _ _).trans up_subset
  have hcard : V₁.card + V₂.card ≤ 𝒮.card := by
    refine h.del.local_le_card hsub hd (fun v hv => ?_) (fun v hv => ?_)
    · obtain ⟨h1, T, hT, hTv⟩ := hV₁ v hv
      exact ⟨T, Finset.mem_filter.2 ⟨hT, v, h1, Or.inl hTv⟩, hTv⟩
    · obtain ⟨h1, T, hT, hTv⟩ := hV₂ v hv
      exact ⟨T, Finset.mem_filter.2 ⟨hT, v, h1, Or.inr hTv⟩, hTv⟩
  set 𝒢 := 𝒮.filter fun T => volume (hull T \ Q.lowD d) ≤ ENNReal.ofReal (288 * Q.σ) with h𝒢
  set ℬ := 𝒮.filter fun T => ¬ volume (hull T \ Q.lowD d) ≤ ENNReal.ofReal (288 * Q.σ) with hℬ
  have hsplit : (𝒢.card : ℝ) + ℬ.card = 𝒮.card := by exact_mod_cast Finset.card_filter_add_card_filter_not (s := 𝒮) _
  have hadm : ∀ T ∈ 𝒮, AdmissibleF T := fun T hT => (mem_up.1 (Finset.mem_filter.1 hT).1).2.1
  have hbad : ∀ T ∈ ℬ, ∃ b ∈ B, ∃ v ∈ T, dist v b ≤ 2 := by
    intro T hT
    obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
    obtain ⟨hTu, v, hnv, hen⟩ := Finset.mem_filter.1 hT1
    have hvT : v ∈ T := hen.elim (fun k => k.mem) fun k => k.mem
    rcases h.corner hTu hvT hnv with ⟨a, ha, -, hda, hla⟩ | ⟨b, hb, hdb⟩
    · refine absurd ?_ hT2
      obtain ⟨-, k, -, p, q, h1, h2, h3⟩ := ha.tri h.del hda (up_subset hTu) hvT
      have hmid : Q.Mid d k := by
        rcases hen with hen | hen
        · exact mid_of_enters hs h.σ1 h1 hda h2 h3 hen
        · exact (mid_neg k).1 (mid_of_enters hs.neg h.σ1 h1 hda h2 h3 hen)
      refine (measure_mono (Set.sdiff_subset_sdiff_right ?_)).trans (perturb_diff_le h.σ1 h1 hda h2 h3)
      intro z hz
      exact Set.mem_iUnion₂.2 ⟨a, ⟨ha.site, hla⟩, k, hmid, hz⟩
    · exact ⟨b, hb, v, hvT, hdb⟩
  have hℬcard : (ℬ.card : ℝ) ≤ 128 * B.card := by
    have h1 : ℬ ⊆ B.biUnion fun b => ℬ.filter fun T => ∃ v ∈ T, dist v b ≤ 2 := by
      intro T hT
      obtain ⟨b, hb, hv⟩ := hbad T hT
      exact Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_filter.2 ⟨hT, hv⟩⟩
    have h2 : (ℬ.card : ℝ) ≤ ∑ b ∈ B, ((ℬ.filter fun T => ∃ v ∈ T, dist v b ≤ 2).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
    refine h2.trans ?_
    rw [mul_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun b _ => ?_
    have h3 := h.del.card_meeting_le (𝒮 := ℬ.filter fun T => ∃ v ∈ T, dist v b ≤ 2)
      (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hsub) (z := b) (r := 2) (by norm_num)
      (fun T hT => hadm T (Finset.mem_filter.1 (Finset.mem_filter.1 hT).1).1) fun T hT => by
        obtain ⟨-, v, hv, hvb⟩ := Finset.mem_filter.1 hT
        exact ⟨v, subset_convexHull ℝ _ (Finset.mem_coe.2 hv), Metric.mem_closedBall.2 hvb⟩
    linarith
  have h𝒢card : (𝒢.card : ℝ) ≤ 1326 * Q.ℓ := by
    refine le_trans ?_ h.card_band
    norm_cast
    refine Finset.card_le_card fun T hT => ?_
    obtain ⟨hTu, v, hnv, hen⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hT).1
    have hvT : v ∈ T := hen.elim (fun k => k.mem) fun k => k.mem
    obtain ⟨hT1, hA, hc, -⟩ := mem_up.1 hTu
    refine mem_band.2 ⟨hT1, fun t ht => ⟨?_, ps_corner hA (h.del.triple T hT1).2.1 hc ht⟩⟩
    have := (h.lv_near hTu hvT hnv (subset_convexHull ℝ _ (Finset.mem_coe.2 ht))).1
    linarith
  have harea : √3 / 4 * (𝒢.card : ℝ) ≤ (volume (Q.upSet 𝒯 ∩ Q.lowD d)).toReal + 𝒢.card * (288 * Q.σ) := by
    have h𝒢sub : 𝒢 ⊆ 𝒯 := (Finset.filter_subset _ _).trans hsub
    set G : Set R2d := ⋃ T ∈ 𝒢, hull T with hG
    have hGfin : volume G ≠ ⊤ := (measure_biUnion_lt_top 𝒢.finite_toSet fun T _ => (volume_hull_ne_top T).lt_top).ne
    have h1 : √3 / 4 * (𝒢.card : ℝ) ≤ (volume G).toReal := by
      rw [hG, ← h.del.sum_triVol_sub h𝒢sub, mul_comm, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun T hT => (hadm T (Finset.mem_filter.1 hT).1).le_triVol
    have h2 : volume (G \ Q.lowD d) ≤ ENNReal.ofReal (𝒢.card * (288 * Q.σ)) := by
      have : G \ Q.lowD d = ⋃ T ∈ 𝒢, hull T \ Q.lowD d := by simp only [hG, Set.iUnion_sdiff]
      rw [this]
      exact volume_biUnion_le _ _ (by positivity) fun T hT => (Finset.mem_filter.1 hT).2
    have h3 : (volume G).toReal = (volume (G ∩ Q.lowD d)).toReal + (volume (G \ Q.lowD d)).toReal := by
      rw [← measure_inter_add_sdiff G (measurableSet_lowD (Q := Q) d),
        ENNReal.toReal_add (ne_top_of_le_ne_top hGfin (measure_mono Set.inter_subset_left))
          (ne_top_of_le_ne_top hGfin (measure_mono Set.sdiff_subset))]
    have h4 : (volume (G ∩ Q.lowD d)).toReal ≤ (volume (Q.upSet 𝒯 ∩ Q.lowD d)).toReal := by
      refine ENNReal.toReal_mono ?_ (measure_mono (Set.inter_subset_inter_left _ ?_))
      · exact ne_top_of_le_ne_top (measure_biUnion_lt_top (Q.up 𝒯).finite_toSet fun T _ => (volume_hull_ne_top T).lt_top).ne
          (measure_mono Set.inter_subset_left)
      · refine Set.iUnion₂_subset fun T hT => ?_
        exact Set.subset_biUnion_of_mem (u := fun T : Finset R2d => hull T) (Finset.mem_filter.1 (Finset.mem_filter.1 hT).1).1
    have h5 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
    linarith
  have hc' : (V₁.card + V₂.card : ℝ) ≤ 𝒮.card := by exact_mod_cast hcard
  have hs0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have k1 : √3 / 4 * (V₁.card + V₂.card : ℝ) ≤ √3 / 4 * (𝒢.card + ℬ.card) := by
    rw [hsplit]
    gcongr
  have k2 : √3 / 4 * (ℬ.card : ℝ) ≤ 1 / 2 * (128 * B.card) := by
    have : (0 : ℝ) ≤ ℬ.card := by positivity
    exact mul_le_mul (by linarith) hℬcard this (by norm_num)
  have k3 : (𝒢.card : ℝ) * (288 * Q.σ) ≤ 1326 * Q.ℓ * (288 * Q.σ) := by gcongr
  have h5 : 0 ≤ Q.σ * Q.ℓ := by positivity
  have h6 : (0 : ℝ) ≤ B.card := by positivity
  nlinarith
end Cut
end
end E99Hoop
end

section -- E99Hoop.ShortRun.LongChain
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace ShortRun
namespace Lg
open Rim Price
noncomputable section
variable {A : Finset R2d}
def WideFit (H : RimData A) (ι σ : ℝ) (a : ℤ) (N : ℕ) (θ : ℝ) (p : R2d) : Prop :=
  Fits (unitLattice θ p) (A : Set R2d) (H.band a N (ι / 32 * N) (4 * ι * N) ∩ H.ends a N) σ (σ * ι ^ 2 / 8 * (N : ℝ) ^ 2)
theorem WideFit.strip {H : RimData A} {ι σ : ℝ} {a : ℤ} {N : ℕ} {θ : ℝ} {p : R2d} (h : WideFit H ι σ a N θ p) (hι : 0 < ι) (hσ : 0 < σ) :
    H.FitsStrip ι σ a N θ p := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h1 : 0 ≤ ι * N := by positivity
  have h2 : 0 ≤ σ * ι ^ 2 * (N : ℝ) ^ 2 := by positivity
  exact Fits.mono h (Set.inter_subset_inter_left _ (band_sub H le_rfl le_rfl (by linarith) (by linarith))) le_rfl (by linarith)
theorem WideFit.strip_half {H : RimData A} {ι σ : ℝ} {a a' : ℤ} {N N' : ℕ} {θ : ℝ} {p : R2d} (h : WideFit H ι σ a N θ p) (hι : 0 < ι) (hσ : 0 < σ)
    (h1 : a ≤ a') (h2 : a' + N' ≤ a + N) (hN : N = 2 * N') (hD : (N : ℝ) ≤ H.D / 100) : H.FitsStrip ι σ a' N' θ p := by
  have hN0 : (0 : ℝ) ≤ N' := Nat.cast_nonneg _
  have e : (N : ℝ) = 2 * N' := by exact_mod_cast hN
  have h3 : 0 ≤ ι * N' := by positivity
  have h4 : 0 ≤ σ * ι ^ 2 * (N' : ℝ) ^ 2 := by positivity
  refine fits_sub H h1 h2 hD ?_ ?_ le_rfl ?_ h
  · rw [e]; linarith
  · rw [e]; linarith
  · rw [e]; nlinarith
theorem node_step (a : ℤ) (n l k : ℕ) : node a n (l + 1) (k / 2) ≤ node a n l k ∧ node a n l k + (2 ^ l * n : ℕ) ≤ node a n (l + 1) (k / 2) + (2 ^ (l + 1) * n : ℕ) := by
  unfold node
  have h1 : k / 2 * (2 ^ (l + 1) * n) = k / 2 * 2 * (2 ^ l * n) := by rw [pow_succ]; ring
  have h2 : 2 ^ (l + 1) * n = 2 * (2 ^ l * n) := by rw [pow_succ]; ring
  have h3 : k / 2 * 2 ≤ k := Nat.div_mul_le_self k 2
  have h4 : k + 1 ≤ k / 2 * 2 + 2 := by omega
  have h5 := Nat.mul_le_mul_right (2 ^ l * n) h3
  have h6 := Nat.mul_le_mul_right (2 ^ l * n) h4
  rw [h1, h2]
  rw [add_mul, add_mul, one_mul] at h6
  have h5' : ((k / 2 * 2 * (2 ^ l * n) : ℕ) : ℤ) ≤ (k * (2 ^ l * n) : ℕ) := Nat.cast_le.2 h5
  have h6' : ((k * (2 ^ l * n) + 2 ^ l * n : ℕ) : ℤ) ≤ (k / 2 * 2 * (2 ^ l * n) + 2 * (2 ^ l * n) : ℕ) := Nat.cast_le.2 h6
  rw [Nat.cast_add, Nat.cast_add] at h6'
  constructor <;> linarith
theorem chain {H : RimData A} {ι σ η N₀ : ℝ} (hι : 0 < ι) (hσ : 0 < σ) (hη : 0 < η) (hU : Unique ι σ η N₀) {a : ℤ} {n q : ℕ} (hn : 1 ≤ n) (hN₀ : N₀ ≤ n)
    (hD : (2 ^ q * n : ℝ) ≤ H.D / 1000) {Λ : ℕ → ℕ → ℝ} {p : ℕ → ℕ → R2d} {j : ℕ}
    (hΛ : ∀ l ≤ q, WideFit H ι σ (node a n l (j / 2 ^ l)) (2 ^ l * n) (Λ l (j / 2 ^ l)) (p l (j / 2 ^ l))) :
    tiltDist (Λ q (j / 2 ^ q)) (Λ 0 (j / 2 ^ 0)) ≤ η / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 := H.D_ge
  have key : ∀ l ≤ q, tiltDist (Λ l (j / 2 ^ l)) (Λ 0 (j / 2 ^ 0)) ≤ η / n * (1 - 1 / 2 ^ l) := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      have h1 := ih (by omega)
      have hdiv : j / 2 ^ (l + 1) = j / 2 ^ l / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
      have h2 := hΛ (l + 1) hl
      rw [hdiv] at h2 ⊢
      set k := j / 2 ^ l with hk
      have h3 := hΛ l (by omega)
      rw [← hk] at h3
      have hpow : ∀ m ≤ q, ((2 ^ m * n : ℕ) : ℝ) ≤ H.D / 1000 := by
        intro m hm
        have : (2 : ℝ) ^ m ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hm
        push_cast
        exact (mul_le_mul_of_nonneg_right this hn0.le).trans hD
      have h2l : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
      have hN₀' : N₀ ≤ ((2 ^ l * n : ℕ) : ℝ) := by
        push_cast
        have := mul_le_mul_of_nonneg_right h2l hn0.le
        linarith
      obtain ⟨g1, g2⟩ := node_step a n l k
      have h4 := hU A H (node a n l k) (2 ^ l * n) hN₀' (hpow l (by omega)) _ _ _ _
        (h2.strip_half hι hσ g1 g2 (by rw [pow_succ]; ring) ((hpow _ hl).trans (by linarith))) (h3.strip hι hσ)
      have h5 := tiltDist_triangle (Λ (l + 1) (k / 2)) (Λ l k) (Λ 0 (j / 2 ^ 0))
      refine h5.trans ((add_le_add h4 h1).trans (le_of_eq ?_))
      push_cast
      rw [pow_succ]
      field_simp
      ring
  refine (key q le_rfl).trans ?_
  have h1 : (0 : ℝ) ≤ 1 / 2 ^ q := by positivity
  have h2 : 0 ≤ η / n := by positivity
  nlinarith
theorem grid_disj (H : RimData A) {a : ℤ} {N u v u' v' : ℕ} (hN : (N : ℝ) ≤ H.D / 100) (h : u + v ≤ u') (h' : u' + v' ≤ N) {lo hi lo' hi' : ℝ} {z : R2d} :
    (z ∈ H.band (a + (u : ℕ)) v lo hi → z ∉ H.band (a + (u' : ℕ)) v' lo' hi') ∧ (z ∈ H.band (a + (u' : ℕ)) v' lo' hi' → z ∉ H.band (a + (u : ℕ)) v lo hi) := by
  have h1 : z ∈ H.band (a + (u : ℕ)) v lo hi → z ∉ H.band (a + (u' : ℕ)) v' lo' hi' := by
    refine fun hz => band_disj H (b := a + N) (by omega) (by omega) ?_ hz
    push_cast
    have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    linarith
  exact ⟨h1, fun hz hz' => h1 hz' hz⟩
theorem cost_split (H : RimData A) {ι X Y : ℝ} {a : ℤ} {N K q n : ℕ} (hι : 0 < ι) (hN : (N : ℝ) ≤ H.D / 100) (hKn : K * 2 ^ q * n ≤ N) (W G : Finset ℕ)
    (hW : ∀ k ∈ W, k < K) (hG : ∀ j ∈ G, j < K * 2 ^ q ∧ j / 2 ^ q ∉ W) (hX1 : 3 * ι * n ≤ X) (hX2 : ι * (2 ^ q * n : ℕ) / 2 ≤ X) (hXY : X < Y) (hX3 : X ≤ 3 * ι * N) :
    ∑ j ∈ G, H.cost ι (node a n 0 j) n + ∑ k ∈ W, exIn H.tri (H.band (node a n q k) (2 ^ q * n) 0 (ι * (2 ^ q * n : ℕ) / 2)) +
      exIn H.tri (H.band a N Y (3 * ι * N)) ≤ H.cost ι a N := by
  classical
  have h0 : ∀ j, node a n 0 j = a + ((j * n : ℕ) : ℤ) := fun j => by rw [node, pow_zero, one_mul]
  have hq : ∀ k, node a n q k = a + ((k * (2 ^ q * n) : ℕ) : ℤ) := fun k => rfl
  have hend0 : ∀ j ∈ G, j * n + n ≤ N := fun j hj => by
    have h1 := Nat.mul_le_mul_right n (hG j hj).1
    rw [Nat.succ_mul] at h1
    omega
  have hendq : ∀ k ∈ W, k * (2 ^ q * n) + 2 ^ q * n ≤ N := fun k hk => by
    have h1 := Nat.mul_le_mul_right (2 ^ q * n) (hW k hk)
    rw [Nat.succ_mul, ← mul_assoc K] at h1
    omega
  have hint : ∀ j ∈ G, ∀ k ∈ W, j * n + n ≤ k * (2 ^ q * n) ∨ k * (2 ^ q * n) + 2 ^ q * n ≤ j * n := by
    intro j hj k hk
    have hne : j / 2 ^ q ≠ k := fun h => (hG j hj).2 (h ▸ hk)
    have hpos : 0 < 2 ^ q := by positivity
    rcases lt_or_gt_of_ne hne with h1 | h1
    · left
      have h2 : j + 1 ≤ k * 2 ^ q := (Nat.div_lt_iff_lt_mul hpos).1 h1
      have h3 := Nat.mul_le_mul_right n h2
      rw [add_mul, one_mul, mul_assoc] at h3
      exact h3
    · right
      have h2 : (k + 1) * 2 ^ q ≤ j := (Nat.le_div_iff_mul_le hpos).1 h1
      have h3 := Nat.mul_le_mul_right n h2
      rw [mul_assoc, add_mul, one_mul] at h3
      exact h3
  have hsum : ∑ j ∈ G, H.cost ι (node a n 0 j) n + ∑ k ∈ W, exIn H.tri (H.band (node a n q k) (2 ^ q * n) 0 (ι * (2 ^ q * n : ℕ) / 2)) ≤ exIn H.tri (H.band a N 0 X) := by
    have h1 := sum_exIn_le H (G.disjSum W)
      (Sum.elim (fun j => H.band (node a n 0 j) n 0 (3 * ι * n)) fun k => H.band (node a n q k) (2 ^ q * n) 0 (ι * (2 ^ q * n : ℕ) / 2)) (H.band a N 0 X) ?_ ?_
    · rw [Finset.sum_disjSum] at h1
      exact h1
    · rintro (j | k) hi
      · have hj := Finset.inl_mem_disjSum.1 hi
        have h2 := hend0 j hj
        exact band_sub H (by rw [h0]; omega) (by rw [h0]; omega) le_rfl hX1
      · have hk := Finset.inr_mem_disjSum.1 hi
        have h2 := hendq k hk
        exact band_sub H (by rw [hq]; omega) (by rw [hq]; omega) le_rfl hX2
    · rintro (j | k) hi (j' | k') hi' hne z hz
      · have hj := Finset.inl_mem_disjSum.1 hi
        have hj' := Finset.inl_mem_disjSum.1 hi'
        simp only [Sum.elim_inl, h0] at hz ⊢
        rcases lt_or_gt_of_ne (show j ≠ j' from fun h => hne (by rw [h])) with h2 | h2
        · have h3 := Nat.mul_le_mul_right n h2
          rw [Nat.succ_mul] at h3
          exact (grid_disj H hN h3 (hend0 j' hj')).1 hz
        · have h3 := Nat.mul_le_mul_right n h2
          rw [Nat.succ_mul] at h3
          exact (grid_disj H hN h3 (hend0 j hj)).2 hz
      · have hj := Finset.inl_mem_disjSum.1 hi
        have hk' := Finset.inr_mem_disjSum.1 hi'
        simp only [Sum.elim_inl, Sum.elim_inr, h0, hq] at hz ⊢
        rcases hint j hj k' hk' with h2 | h2
        · exact (grid_disj H hN h2 (hendq k' hk')).1 hz
        · exact (grid_disj H hN h2 (hend0 j hj)).2 hz
      · have hk := Finset.inr_mem_disjSum.1 hi
        have hj' := Finset.inl_mem_disjSum.1 hi'
        simp only [Sum.elim_inl, Sum.elim_inr, h0, hq] at hz ⊢
        rcases hint j' hj' k hk with h2 | h2
        · exact (grid_disj H hN h2 (hendq k hk)).2 hz
        · exact (grid_disj H hN h2 (hend0 j' hj')).1 hz
      · have hk := Finset.inr_mem_disjSum.1 hi
        have hk' := Finset.inr_mem_disjSum.1 hi'
        simp only [Sum.elim_inr, hq] at hz ⊢
        rcases lt_or_gt_of_ne (show k ≠ k' from fun h => hne (by rw [h])) with h2 | h2
        · have h3 := Nat.mul_le_mul_right (2 ^ q * n) h2
          rw [Nat.succ_mul] at h3
          exact (grid_disj H hN h3 (hendq k' hk')).1 hz
        · have h3 := Nat.mul_le_mul_right (2 ^ q * n) h2
          rw [Nat.succ_mul] at h3
          exact (grid_disj H hN h3 (hendq k hk)).2 hz
  have h2 : exIn H.tri (H.band a N 0 X) + exIn H.tri (H.band a N Y (3 * ι * N)) ≤ H.cost ι a N := by
    have hX0 : 0 ≤ X := le_trans (by positivity) hX1
    refine exIn_add_le H (fun z hz hz' => ?_) (band_sub H le_rfl le_rfl le_rfl hX3) (band_sub H le_rfl le_rfl (hX0.trans hXY.le) le_rfl)
    exact absurd (hz'.2.2.1.trans hz.2.2.2) (not_le.2 hXY)
  linarith
end
end Lg
end ShortRun
end E99Hoop
end

section -- E99Hoop.Block.Calib
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
namespace Ca
def rise (S : Runs) (ι : ℝ) (z : R2d) : ℝ := chi (ι * S.lam) S.lam (pos 0 S.φ z) * deriv (psi (ι * S.lam)) (lvl 0 S.φ z)
def ends (S : Runs) (ι : ℝ) (z : R2d) : ℝ := |deriv (chi (ι * S.lam) S.lam) (pos 0 S.φ z)| * psi (ι * S.lam) (lvl 0 S.φ z)
variable (S : Runs) {ι : ℝ}
theorem G_eq' (ι : ℝ) : S.G ι = rect S.φ 0 S.lam (-(3 * (ι * S.lam))) 0 := by rw [G_eq, mul_assoc]
theorem rise_continuous (ι : ℝ) : Continuous (rise S ι) :=
  ((chi_contDiff _ _).continuous.comp (continuous_pos _)).mul (((psi_contDiff _).continuous_deriv le_rfl).comp (continuous_lvl _))
theorem ends_continuous (ι : ℝ) : Continuous (ends S ι) :=
  (((chi_contDiff _ _).continuous_deriv le_rfl).abs.comp (continuous_pos _)).mul ((psi_contDiff _).continuous.comp (continuous_lvl _))
theorem integrableOn_G {f : R2d → ℝ} (hf : Continuous f) (ι : ℝ) : IntegrableOn f (S.G ι) := by
  obtain ⟨R, hR⟩ := (bounded_G' S ι).subset_closedBall 0
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : R2d) R)).mono_set (Set.inter_subset_right.trans hR)
theorem volume_G_lt_top (ι : ℝ) : volume (S.G ι) < ⊤ := by
  obtain ⟨R, hR⟩ := (bounded_G' S ι).subset_closedBall 0
  exact (measure_mono (Set.inter_subset_right.trans hR)).trans_lt measure_closedBall_lt_top
theorem strip_subset (hι : 0 < ι) : S.strip ι ⊆ S.G ι := by
  have hd : 0 < ι * S.lam := mul_pos hι S.lam_pos
  rintro z ⟨h1, h2, h3, h4⟩
  rw [G_eq']
  exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
theorem measurableSet_strip (ι : ℝ) : MeasurableSet (S.strip ι) := by
  have h : S.strip ι = rect S.φ 0 S.lam (-(2 * ι * S.lam)) (-(ι * S.lam)) := by
    ext z
    simp only [Runs.strip, rect, Set.mem_ofPred_eq, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  rw [h]
  exact (isOpen_rect _ _ _ _ _).measurableSet
theorem rise_nonneg (hι : 0 < ι) {z : R2d} (hz : z ∈ S.G ι) : 0 ≤ rise S ι z := by
  have hd : 0 < ι * S.lam := mul_pos hι S.lam_pos
  rw [G_eq'] at hz
  rw [rise, deriv_psi hz.2.2]
  exact mul_nonneg (chi_nonneg _ _ _) (deriv_up_nonneg (by linarith) _)
theorem ends_nonneg (ι : ℝ) (z : R2d) : 0 ≤ ends S ι z := mul_nonneg (abs_nonneg _) (psi_nonneg _ _)
theorem rise_le (hι : 0 < ι) {C₀ : ℝ} (hup : ∀ a b t : ℝ, a < b → deriv (up a b) t ≤ C₀ / (b - a)) {z : R2d} (hz : z ∈ S.G ι) :
    rise S ι z ≤ (S.strip ι).indicator (fun _ => C₀ / (ι * S.lam)) z := by
  have hd : 0 < ι * S.lam := mul_pos hι S.lam_pos
  rw [G_eq'] at hz
  rw [rise, deriv_psi hz.2.2]
  by_cases h : z ∈ S.strip ι
  · rw [Set.indicator_of_mem h]
    have h1 := hup (-(2 * (ι * S.lam))) (-(ι * S.lam)) (lvl 0 S.φ z) (by linarith)
    rw [show -(ι * S.lam) - -(2 * (ι * S.lam)) = ι * S.lam by ring] at h1
    exact (mul_le_of_le_one_left (deriv_up_nonneg (by linarith) _) (chi_le_one _ _ _)).trans h1
  · rw [Set.indicator_of_notMem h]
    refine le_of_eq ?_
    by_cases h1 : lvl 0 S.φ z ≤ -(2 * (ι * S.lam))
    · rw [deriv_up_left (by linarith) h1, mul_zero]
    by_cases h2 : -(ι * S.lam) ≤ lvl 0 S.φ z
    · rw [deriv_up_right (by linarith) h2, mul_zero]
    push Not at h1 h2
    exact absurd ⟨hz.1.1, hz.1.2, by rw [mul_assoc]; exact h1, h2⟩ h
variable {J : Type} {E : J → Set R2d}
theorem class_main (hι : 0 < ι) (hι1 : ι ≤ 1 / 100) (hE : Dens.IsPartition (S.G ι) E) (p : J) {C₀ η : ℝ} (hC₀ : 0 ≤ C₀)
    (hup : ∀ a b t : ℝ, a < b → deriv (up a b) t ≤ C₀ / (b - a)) (hs : volume.real (S.strip ι \ E p) ≤ η * ι * S.lam ^ 2) :
    S.lam - 2 * (ι * S.lam) - C₀ * η * S.lam ≤ ∫ z in E p, rise S ι z := by
  have hl := S.lam_pos
  have hd : 0 < ι * S.lam := mul_pos hι hl
  have hGm : MeasurableSet (S.G ι) := (isRim S ι).isOpen.measurableSet
  have hr := integrableOn_G S (rise_continuous S ι) ι
  have hU : E p ∪ (S.G ι \ E p) = S.G ι := by
    ext z
    constructor
    · rintro (h | h)
      · exact hE.sub p h
      · exact h.1
    · intro h
      by_cases h' : z ∈ E p
      · exact Or.inl h'
      · exact Or.inr ⟨h, h'⟩
  have h1 : ∫ z in S.G ι, rise S ι z = (∫ z in E p, rise S ι z) + ∫ z in S.G ι \ E p, rise S ι z := by
    conv_lhs => rw [← hU]
    exact setIntegral_union (Set.disjoint_left.2 fun z h h' => h'.2 h) (hGm.diff (hE.meas p)) (hr.mono_set (hE.sub p)) (hr.mono_set fun z h => h.1)
  have h2 : S.lam - 2 * (ι * S.lam) ≤ ∫ z in S.G ι, rise S ι z := by
    rw [G_eq']
    exact integral_main S.φ hd (by nlinarith)
  have hfin : volume (S.G ι \ E p) ≠ ⊤ := ((measure_mono (show S.G ι \ E p ⊆ S.G ι from fun _ h => h.1)).trans_lt (volume_G_lt_top S ι)).ne
  have h3 : ∫ z in S.G ι \ E p, rise S ι z ≤ C₀ * η * S.lam := by
    calc ∫ z in S.G ι \ E p, rise S ι z ≤ ∫ z in S.G ι \ E p, (S.strip ι).indicator (fun _ => C₀ / (ι * S.lam)) z := by
          refine setIntegral_mono_on (hr.mono_set fun z h => h.1) ?_ (hGm.diff (hE.meas p)) fun z hz => rise_le S hι hup hz.1
          exact (integrableOn_const (hs := hfin)).indicator (measurableSet_strip S ι)
      _ = volume.real ((S.G ι \ E p) ∩ S.strip ι) * (C₀ / (ι * S.lam)) := by
          rw [setIntegral_indicator (measurableSet_strip S ι), setIntegral_const, smul_eq_mul]
      _ ≤ (η * ι * S.lam ^ 2) * (C₀ / (ι * S.lam)) := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hs) (by positivity)
          refine measureReal_mono (fun z h => ⟨h.2, h.1.2⟩) ?_
          exact ((measure_mono (fun _ (h : _ ∈ S.strip ι \ E p) => strip_subset S hι h.1)).trans_lt (volume_G_lt_top S ι)).ne
      _ = C₀ * η * S.lam := by
          field_simp
  linarith
theorem sum_inside (hι : 0 < ι) (hE : Dens.IsPartition (S.G ι) E) (p : J) {co : J → ℝ} (hco : ∀ i, 0 ≤ co i ∧ co i ≤ 1) (hcp : co p = 1)
    {v : R2d} (hv : ‖v‖ ≤ 1) {m₀ : ℝ} (hm : 0 ≤ m₀) (hvm : (inner ℝ v S.ν : ℝ) = m₀) (I : Finset J) (hp : p ∈ I) :
    m₀ * (∫ z in E p, rise S ι z) - ∫ z in S.G ι, ends S ι z ≤
      ∑ i ∈ I, ∫ z in E i, Dens.divg (fun z => cut S.φ (ι * S.lam) S.lam z • (co i • v)) z := by
  have hr := integrableOn_G S (rise_continuous S ι) ι
  have he := integrableOn_G S (ends_continuous S ι) ι
  have hf := cut_isTest S hι
  have h1 : ∀ i, co i * m₀ * (∫ z in E i, rise S ι z) - ∫ z in E i, ends S ι z ≤
      ∫ z in E i, Dens.divg (fun z => cut S.φ (ι * S.lam) S.lam z • (co i • v)) z := by
    intro i
    rw [← integral_const_mul, ← integral_sub ((hr.mono_set (hE.sub i)).const_mul _) (he.mono_set (hE.sub i))]
    simp_rw [divg_smul_const hf.diff]
    refine setIntegral_mono_on (((hr.mono_set (hE.sub i)).const_mul _).sub (he.mono_set (hE.sub i))) (hf.integrable_fderiv_apply _).integrableOn
      (hE.meas i) fun z _ => ?_
    have h2 : (inner ℝ v (e (S.φ + π / 2)) : ℝ) = m₀ := hvm
    have h3 : |(inner ℝ v (e S.φ) : ℝ)| ≤ 1 := by
      have := abs_real_inner_le_norm v (e S.φ)
      rw [norm_e, mul_one] at this
      exact this.trans hv
    have h4 : -ends S ι z ≤ co i * inner ℝ v (e S.φ) * (deriv (chi (ι * S.lam) S.lam) (pos 0 S.φ z) * psi (ι * S.lam) (lvl 0 S.φ z)) := by
      have h5 : |co i * inner ℝ v (e S.φ) * (deriv (chi (ι * S.lam) S.lam) (pos 0 S.φ z) * psi (ι * S.lam) (lvl 0 S.φ z))| ≤ ends S ι z := by
        rw [abs_mul, abs_mul (deriv _ _), abs_of_nonneg (psi_nonneg _ _), abs_mul, abs_of_nonneg (hco i).1]
        exact mul_le_of_le_one_left (ends_nonneg S ι z) (mul_le_one₀ (hco i).2 (abs_nonneg _) h3)
      exact (abs_le.1 h5).1
    rw [fderiv_cut, real_inner_smul_left, real_inner_smul_left, h2]
    change co i * m₀ * rise S ι z - ends S ι z ≤ co i * inner ℝ v (e S.φ) * _ + co i * m₀ * rise S ι z
    linarith
  have h2 : ∑ i ∈ I, ∫ z in E i, ends S ι z ≤ ∫ z in S.G ι, ends S ι z := by
    rw [← integral_biUnion_finset I (fun i _ => hE.meas i) (fun i _ j _ hij => hE.disj hij) fun i _ => he.mono_set (hE.sub i)]
    exact setIntegral_mono_set he (ae_of_all _ (ends_nonneg S ι)) (ae_of_all _ (Set.iUnion₂_subset fun i _ => hE.sub i))
  have h3 : m₀ * ∫ z in E p, rise S ι z ≤ ∑ i ∈ I, co i * m₀ * ∫ z in E i, rise S ι z := by
    have h4 := Finset.single_le_sum (f := fun i => co i * m₀ * ∫ z in E i, rise S ι z) (s := I) (fun i _ => mul_nonneg (mul_nonneg (hco i).1 hm)
      (setIntegral_nonneg (hE.meas i) fun z hz => rise_nonneg S hι (hE.sub i hz))) hp
    simp only [hcp, one_mul] at h4
    exact h4
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ I) => h1 i
  rw [Finset.sum_sub_distrib] at h4
  linarith
theorem sum_rim (hι : 0 < ι) {μ : Measure R2d} [IsFiniteMeasure μ] {C₁ : ℝ} {g : J → R2d → R2d}
    (hg : Dens.RimStructure (S.G ι) (S.G' ι) μ (S.σ ι) (fun _ => S.ν) E C₁ g) {co : J → ℝ} (hco : ∀ i, 0 ≤ co i ∧ co i ≤ 1)
    {v : R2d} {m₀ err : ℝ} (hm : 0 ≤ m₀) (hvm : (inner ℝ v S.ν : ℝ) = m₀) (he : 0 ≤ err)
    (hrim : ∀ (x : R2d) (i : J) (D : ℝ), RimPoint S ι μ (E i) x →
      Tendsto (fun r : ℝ => μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 D) → co i * m₀ ≤ D + err) (I : Finset J) :
    ∑ i ∈ I, Dens.rimTerm (S.σ ι) (fun _ => S.ν) g (cut S.φ (ι * S.lam) S.lam) (fun i _ => co i • v) i ≤
      ∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) + err * S.lam := by
  have := sigma_finite S ι
  have hf := cut_isTest S hι
  have hK : ∀ i, MeasurableSet {z | g i z = S.ν} := fun i => hg.meas i (measurableSet_singleton _)
  have hint : ∀ i, Integrable (fun z => cut S.φ (ι * S.lam) S.lam z * inner ℝ (co i • v) S.ν) (S.σ ι) := fun i => (hf.integrable _).mul_const _
  have hν : S.ν ≠ 0 := by
    intro h
    have h1 := norm_e (S.φ + π / 2)
    rw [show e (S.φ + π / 2) = 0 from h, norm_zero] at h1
    exact zero_ne_one h1
  have h1 : ∑ i ∈ I, Dens.rimTerm (S.σ ι) (fun _ => S.ν) g (cut S.φ (ι * S.lam) S.lam) (fun i _ => co i • v) i =
      ∫ z, ∑ i ∈ I, {z | g i z = S.ν}.indicator (fun z => cut S.φ (ι * S.lam) S.lam z * inner ℝ (co i • v) S.ν) z ∂(S.σ ι) := by
    rw [integral_finsetSum I fun i _ => (hint i).indicator (hK i)]
    exact Finset.sum_congr rfl fun i _ => (integral_indicator (hK i)).symm
  have h2 : ∫ x, ((μ.rnDeriv (S.σ ι) x).toReal + err) ∂(S.σ ι) = ∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) + err * S.lam := by
    rw [integral_add (integrable_density S ι μ) (integrable_const _), integral_const, sigma_univ S hι, smul_eq_mul, mul_comm S.lam]
  rw [h1, ← h2]
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => (hint i).indicator (hK i)) ((integrable_density S ι μ).add (integrable_const _)) ?_
  filter_upwards [hg.trace, ae_rim S ι, tendsto_density S ι μ, inner_zero S ι μ] with x h3 h4 h5 h6
  obtain ⟨i, hi⟩ := h3
  have h7 := hrim x i _ ⟨h4.1, h4.2, h6, hi.fills⟩ h5
  have h8 : 0 ≤ (μ.rnDeriv (S.σ ι) x).toReal + err := add_nonneg ENNReal.toReal_nonneg he
  have h0 := cut_nonneg S.φ (ι * S.lam) S.lam x
  have h9 : ∀ l ∈ I, l ≠ i → {z | g l z = S.ν}.indicator (fun z => cut S.φ (ι * S.lam) S.lam z * inner ℝ (co l • v) S.ν) x = 0 := by
    intro l _ hl
    refine Set.indicator_of_notMem (fun h => hν ?_) _
    rw [← show g l x = S.ν from h]
    exact hi.other l hl
  by_cases hiI : i ∈ I
  · rw [Finset.sum_eq_single_of_mem i hiI h9, Set.indicator_of_mem (show x ∈ {z | g i z = S.ν} from hi.dens), real_inner_smul_left, hvm]
    calc cut S.φ (ι * S.lam) S.lam x * (co i * m₀) ≤ 1 * (co i * m₀) :=
          mul_le_mul_of_nonneg_right (cut_le_one _ _ _ _) (mul_nonneg (hco i).1 hm)
      _ ≤ _ := by rw [one_mul]; exact h7
  · rw [Finset.sum_eq_zero fun l hl => h9 l hl fun h => hiI (h ▸ hl)]
    exact h8
end Ca
open Ca in
theorem calibration : Calibration := by
  obtain ⟨C₀, hC₀, hup⟩ := exists_deriv_up_le
  refine ⟨C₀ + 8, by linarith, ?_⟩
  intro S ι η m₀ q err μ _ J _ E p co v hι hι1 hη hm hq he hE hiso hs hco hcp hv hvm hjump hrim
  obtain ⟨C', hC', hiso⟩ := hiso
  have hl := S.lam_pos
  have hd : 0 < ι * S.lam := mul_pos hι hl
  have hR := isRim S ι
  have := sigma_finite S ι
  have hGm : MeasurableSet (S.G ι) := hR.isOpen.measurableSet
  have hiso' : Dens.Iso (S.G ι) μ E C' := by
    intro x r hr hb
    obtain ⟨i, hi⟩ := hiso x r hr hb
    refine ⟨i, ?_⟩
    rwa [measureReal_restrict_apply Metric.isClosed_closedBall.measurableSet, Set.inter_eq_left.2 hb] at hi
  obtain ⟨C₁, -, hC₁⟩ := Dens.rim_structure.{0} C' hC' one_pos
  obtain ⟨g, hg⟩ := hC₁ hR hE hiso'
  have hf := cut_isTest S hι
  have hvc : ∀ i, ‖co i • v‖ ≤ 1 := fun i => by
    rw [norm_smul, Real.norm_of_nonneg (hco i).1]
    exact mul_le_one₀ (hco i).2 (norm_nonneg _) hv
  obtain ⟨T, hT, hTq⟩ := Dens.rim_count hGm hg (V := fun i _ => co i • v) (fun i => contDiff_const) zero_le_one (fun i x _ => hvc i) hf
    (cut_nonneg _ _ _) (q := q) (by linarith) (by
      filter_upwards [hjump, ae_restrict_mem hGm] with x hx hxG i j hij
      have h1 := hx i j (g i x) hxG hij.ne hij.ne_zero hij.flat hij.fills_left hij.fills_right
      rw [← sub_smul, real_inner_smul_left]
      exact h1)
  have h1 : ∫ x in S.G ι, Ca.cut S.φ (ι * S.lam) S.lam x ∂μ ≤ μ.real (S.G ι) := by
    calc ∫ x in S.G ι, Ca.cut S.φ (ι * S.lam) S.lam x ∂μ ≤ ∫ _x in S.G ι, (1 : ℝ) ∂μ :=
          integral_mono (hf.integrable _) (integrable_const _) (cut_le_one _ _ _)
      _ = μ.real (S.G ι) := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have h2 : m₀ * (∫ z in E p, rise S ι z) - (∫ z in S.G ι, ends S ι z) - (∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) + err * S.lam) ≤ T := by
    refine ge_of_tendsto hT ?_
    filter_upwards [eventually_ge_atTop {p}] with I hI
    rw [Finset.sum_sub_distrib]
    exact sub_le_sub (sum_inside S hι hE p hco hcp hv hm hvm I (hI (Finset.mem_singleton_self p))) (sum_rim S hι hg hco hm hvm he hrim I)
  have h3 := class_main S hι hι1 hE p hC₀ hup hs
  have h4 : ∫ z in S.G ι, ends S ι z ≤ 6 * (ι * S.lam) := by
    rw [G_eq']
    exact integral_ends S.φ hd (by nlinarith)
  have h5 := density_mass S ι μ
  have h6 : 0 ≤ ∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) := integral_nonneg fun x => ENNReal.toReal_nonneg
  have hm1 : m₀ ≤ 1 := by
    have h7 := real_inner_le_norm v S.ν
    rw [hvm, show ‖S.ν‖ = 1 from norm_e _, mul_one] at h7
    exact h7.trans hv
  have h8 : m₀ * S.lam - 2 * (ι * S.lam) - C₀ * η * S.lam ≤ m₀ * ∫ z in E p, rise S ι z := by
    have h9 := mul_le_mul_of_nonneg_left h3 hm
    have h10 : 0 ≤ C₀ * η * S.lam := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) hd.le, mul_nonneg (sub_nonneg.2 hm1) h10]
  have h9 : q * ∫ x in S.G ι, Ca.cut S.φ (ι * S.lam) S.lam x ∂μ ≤ q * μ.real (S.G ι) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h10 : q * (∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) + μ.real (S.G ι)) ≤ q * μ.real Set.univ := mul_le_mul_of_nonneg_left h5 (by linarith)
  have h11 : ∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) ≤ q * ∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) := le_mul_of_one_le_left h6 hq
  have h12 : (err + (C₀ + 8) * (ι + η)) * S.lam = err * S.lam + C₀ * η * S.lam + 8 * (ι * S.lam) + (C₀ * (ι * S.lam) + 8 * (η * S.lam)) := by ring
  have h13 : 0 ≤ C₀ * (ι * S.lam) + 8 * (η * S.lam) := by positivity
  rw [h12]
  rw [mul_add] at h10
  linarith
end
end E99Hoop.Block
end

section -- E99Hoop.Block.GeoSide
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
namespace Ge
variable (S : Runs)
def K₁ : ℝ := |S.K| * (S.lam + 1)
theorem K₁_nonneg : 0 ≤ K₁ S := mul_nonneg (abs_nonneg _) (by linarith [S.lam_pos])
theorem turn_in : ∀ᶠ n in atTop, ∀ j l : ℤ, S.a n ≤ j → j < S.a n + S.N n → S.a n ≤ l → l < S.a n + S.N n →
    |(S.H n).α j - (S.H n).α l| ≤ K₁ S / S.R n := by
  filter_upwards [ev_N S one_pos] with n h1 j l j1 j2 l1 l2
  have hR := R_pos S n
  have h2 : (S.N n : ℝ) ≤ (S.lam + 1) * S.R n := by linarith [(abs_le.1 h1).2]
  have hm := (S.H n).α_mono.monotone
  have h3 : |(S.H n).α j - (S.H n).α l| ≤ (S.H n).turn (S.a n) (S.N n) := by
    have m1 := hm j1
    have m2 := hm l1
    have m3 := hm (show j ≤ S.a n + S.N n - 1 by omega)
    have m4 := hm (show l ≤ S.a n + S.N n - 1 by omega)
    rw [Rim.RimData.turn, abs_le]
    constructor <;> linarith
  refine (h3.trans (S.turn n)).trans ?_
  rw [← R_sq S n, div_le_div_iff₀ (by positivity) hR]
  have h4 : S.K * S.N n ≤ |S.K| * ((S.lam + 1) * S.R n) := mul_le_mul (le_abs_self _) h2 (Nat.cast_nonneg _) (abs_nonneg _)
  calc S.K * S.N n * S.R n ≤ |S.K| * ((S.lam + 1) * S.R n) * S.R n := mul_le_mul_of_nonneg_right h4 hR.le
    _ = K₁ S * S.R n ^ 2 := by rw [K₁]; ring
theorem tilt_zero {γ α : ℝ} {m : ℤ} (h : γ - α = m * π) : tiltDist γ α = 0 := by
  rw [tiltDist, h, norm_eq_zero, AddCircle.coe_eq_zero_iff]
  refine ⟨3 * m, ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  ring
theorem tilt_of_e {γ α : ℝ} (h : e γ = e α) : tiltDist γ α = 0 := by
  have h1 : Real.cos (γ - α) = 1 := by rw [← inner_e_e, h, real_inner_self_eq_norm_sq, norm_e, one_pow]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h1
  refine tilt_zero (m := 2 * m) ?_
  push_cast
  linarith
theorem tilt_of_neg_e {γ α : ℝ} (h : e γ = -e α) : tiltDist γ α = 0 := by
  rw [← e_add_pi] at h
  have h1 := tiltDist_triangle γ (α + π) α
  have h2 : tiltDist (α + π) α = 0 := tilt_zero (m := 1) (by push_cast; ring)
  rw [tilt_of_e h, h2] at h1
  linarith [tiltDist_nonneg γ α]
theorem c_period {A : Finset R2d} (H : Rim.RimData A) (j m : ℤ) : H.c (j + H.k * m) = H.c j := by
  unfold Rim.RimData.c
  congr 1
  push_cast
  simp
theorem index {A : Finset R2d} (H : Rim.RimData A) {a b j : ℤ} (h : H.c j ∈ Rim.sector H.o (H.φ a) (H.φ b)) : ∃ m : ℤ, a < j + H.k * m ∧ j + H.k * m ≤ b := by
  obtain ⟨ρ, hρ, ψ, h1, h2, h3⟩ := h
  have h4 : H.c j - H.o = ρ • e ψ := by rw [h3]; abel
  have h5 : ‖H.c j - H.o‖ = ρ := by rw [h4, norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
  have h6 := H.c_polar j
  rw [h5, h4] at h6
  have h7 : e ψ = e (H.φ j) := smul_right_injective _ hρ.ne' h6
  have h8 : Real.cos (ψ - H.φ j) = 1 := by rw [← inner_e_e, h7, real_inner_self_eq_norm_sq, norm_e, one_pow]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h8
  have h9 : H.φ (j + H.k * m) = ψ := by
    rw [shift_int H.polar.period]
    linarith
  exact ⟨m, H.φ_mono.lt_iff_lt.1 (by rw [h9]; exact h1), H.φ_mono.le_iff_le.1 (by rw [h9]; exact h2)⟩
theorem side_of {A : Finset R2d} (H : Rim.RimData A) {q : R2d} {γ : ℝ} (h1 : q ∈ A) (h2 : q + e γ ∈ A) :
    ∃ j : ℤ, (q = H.c j ∧ e γ = e (H.α j)) ∨ (q = H.c (j + 1) ∧ e γ = -e (H.α j)) := by
  have h3 : dist q (q + e γ) = 1 := by rw [dist_self_add_right, norm_e]
  obtain ⟨i, hi⟩ := H.hoop.only q h1 _ h2 h3
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
  have h4 : H.v ((j : ZMod H.k) + 1) = H.c (j + 1) := by
    unfold Rim.RimData.c
    push_cast
    rfl
  rw [h4] at hi
  change (q = H.c j ∧ _) ∨ (_ = H.c j ∧ _) at hi
  refine ⟨j, hi.imp ?_ ?_⟩
  · rintro ⟨u1, u2⟩
    refine ⟨u1, ?_⟩
    rw [← H.c_step, ← u2, ← u1]
    abel
  · rintro ⟨u1, u2⟩
    refine ⟨u2, ?_⟩
    rw [← H.c_step, ← u2, ← u1]
    abel
end Ge
theorem sideDir : SideDir := by
  intro S
  refine ⟨Ge.K₁ S, Ge.K₁_nonneg S, fun M ε hM hε => ?_⟩
  filter_upwards [Ge.in_column S hM hε, Ge.turn_in S] with n h1 h2 q hq γ hγ p1 p2 l1
  have hR := Ge.R_pos S n
  have hq' : q ∈ hull (S.A n) := subset_convexHull ℝ _ (Finset.mem_coe.2 hq)
  obtain ⟨h3, -⟩ := h1 q hq' p1 p2 l1
  have key : ∀ j : ℤ, S.a n ≤ j → j < S.a n + S.N n → tiltDist γ ((S.H n).α j) = 0 → S.R n * tiltDist γ (S.β n) ≤ Ge.K₁ S := by
    intro j j1 j2 hj
    have k1 := tiltDist_triangle γ ((S.H n).α j) (S.β n)
    have k2 := (tiltDist_le_abs ((S.H n).α j) (S.β n)).trans (h2 j (S.i n) j1 j2 (S.lo n) (S.hi n))
    rw [hj, zero_add] at k1
    have k3 := (le_div_iff₀ hR).1 (k1.trans k2)
    linarith
  obtain ⟨j, ⟨u1, u2⟩ | ⟨u1, u2⟩⟩ := Ge.side_of (S.H n) hq hγ
  · rw [u1] at h3
    obtain ⟨m, m1, m2⟩ := Ge.index (S.H n) h3
    have m3 : j + (S.H n).k * m ≠ S.a n + S.N n := by
      intro h0
      have v1 : q = S.o n := by rw [u1, ← Ge.c_period _ j m, h0]; rfl
      rw [v1, pos, sub_self, inner_zero_left] at p1
      have : 0 < ε * S.R n := by positivity
      linarith
    refine key _ m1.le (lt_of_le_of_ne m2 m3) (Ge.tilt_of_e ?_)
    rw [u2, shift_int (S.H n).angles.period, show 2 * π * (m : ℝ) = m * (2 * π) by ring, e_add_int_two_pi]
  · rw [u1] at h3
    obtain ⟨m, m1, m2⟩ := Ge.index (S.H n) h3
    refine key (j + (S.H n).k * m) (by omega) (by omega) (Ge.tilt_of_neg_e ?_)
    rw [u2, shift_int (S.H n).angles.period, show 2 * π * (m : ℝ) = m * (2 * π) by ring, e_add_int_two_pi]
end
end E99Hoop.Block
end

section -- E99Hoop.Lattice.Main
open scoped EuclideanGeometry
namespace E99Hoop
theorem oneLatticeDisk_explicit : Lat.OneLatticeDiskExplicit := Lat.disk_explicit Lat.coreD2
theorem oneLatticeDisk_large : Lat.OneLatticeDiskLarge := Lat.large_of_explicit oneLatticeDisk_explicit
theorem latticeUnique : LatticeUnique := Lat.latticeUnique
theorem oneLatticeChain : OneLatticeChain := Lat.chain_of_disk oneLatticeDisk_large
end E99Hoop
end

section -- E99Hoop.Wall.Main
open scoped EuclideanGeometry
open Real
namespace E99Hoop
theorem listBound_holds : ListBound := by
  refine listBound equidist fun τ => ⟨12, by norm_num, fun T K N hT hK hN => ?_⟩
  obtain ⟨s, -, h⟩ := bare_finite τ hT hK (by linarith : (0 : ℝ) ≤ N)
  exact ⟨s, h⟩
theorem wallBasics_holds : WallBasics :=
  ⟨measurable_w_of_packing wallPacking, fun τ => ⟨w_nonneg τ, w_le_sqrt3_div_four wallPacking τ⟩⟩
theorem wallCert_holds : WallCert := wallCert_of wallPacking listBound_holds (Fam.families_cost listBound_holds)
theorem cStarUpper_holds : CStarUpper := cStarUpper wallPacking
theorem wallFinite_holds : WallFinite := wallFinite_of_packing wallPacking
theorem rowFinite_holds : RowFinite := rowFinite_of wallPacking
theorem cStarFloor_of_wave (h : ExistsWave 0.2044) : CStarFloor 0.2044 := cStarFloor h (by norm_num)
theorem wallNear30_of_wave (h : ExistsWave 0.2044) : WallNear30 := wallNear30_of_floor wallPacking (cStarFloor_of_wave h)
theorem wallNear30Half_of_wave (h : ExistsWave 0.2044) : WallNear30Half := (wallNear30_of_wave h).half
end E99Hoop
end

section -- E99Hoop.Corner.Cells
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT supportFn primeEdges unitEdges)
namespace E99Hoop.Corner
open E99Hoop.SecOne E99Hoop.Close
namespace Cells
noncomputable def smallSides (A X : Finset R2d) : Finset (R2d × R2d) := (smallCells A X).biUnion ccwSides
theorem mem_smallSides {A X : Finset R2d} {p : R2d × R2d} : p ∈ smallSides A X ↔ ∃ Q ∈ smallCells A X, IsSide Q p.1 p.2 := by
  unfold smallSides
  simp only [Finset.mem_biUnion, mem_ccwSides]
theorem revDart_injective : Function.Injective revDart := fun p q hpq => by simpa using congrArg revDart hpq
theorem hopEnd_of_not {Y : Finset R2d} {p : R2d × R2d} (hno : ¬ ∃ q, LeftStep Y p q) : hopEnd Y p = p :=
  iterate_stepL_stuck (k := 0) hno _ (Nat.zero_le _)
theorem initial_of_not {Y : Finset R2d} {p : R2d × R2d} (hno : ¬ ∃ q, LeftStep Y (p.2, p.1) q) : Initial Y p := by
  rintro ⟨q, hq⟩
  exact hno ⟨_, hq.rev⟩
section Ring
variable {n : ℕ} {A X : Finset R2d} {o : R2d} {R δ : ℝ} (h : Ring n A X o R δ)
include h
theorem no_left_of_cell {a b : R2d} (hs : IsSide X a b) : ¬ ∃ q, LeftStep (core A) (a, b) q := by
  rintro ⟨q, hq⟩
  have he := IsCell.eq_of_side h.lex h.cell (isCell_of_mem_rhombi h.lex hq.1) hs (isSide_of_leftStep hq)
  have h0 := ((mem_rhombi_iff h.lex).1 hq.1).2
  rw [← he] at h0
  exact (Finset.mem_filter.1 h.mem_exc).2 h0
theorem no_left_of_edgeT {a b : R2d} (hs : IsEdgeT A a b) : ¬ ∃ q, LeftStep (core A) (b, a) q := by
  rintro ⟨q, hq⟩
  have h1 := IsCell.side_mem h.lex (isCell_of_mem_rhombi h.lex hq.1) (isSide_of_leftStep hq)
  exact (Finset.mem_filter.1 h1).2.2 hs
theorem side_core {a b : R2d} (hs : IsSide X a b) : a ∈ core A ∧ b ∈ core A := ⟨h.cell.1 hs.1, h.cell.1 hs.2.1⟩
theorem edgeT_core {a b : R2d} (hs : IsEdgeT A a b) : a ∈ core A ∧ b ∈ core A :=
  ⟨lex_diam_core h.lex hs.1, lex_diam_core h.lex hs.2.1⟩
theorem end_cases {p : R2d × R2d} (hp : p ∈ core A ×ˢ core A) (hd : dist p.1 p.2 = 1) :
    IsEdgeT A (hopEnd (core A) p).2 (hopEnd (core A) p).1 ∨ IsSide X (hopEnd (core A) p).1 (hopEnd (core A) p).2 ∨
      hopEnd (core A) p ∈ smallSides A X := by
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 (hopEnd_mem hp)
  have hd' : dist (hopEnd (core A) p).1 (hopEnd (core A) p).2 = 1 := by
    rw [dist_comm, dist_eq_norm, hopEnd_sub, ← dist_eq_norm, dist_comm, hd]
  rcases side_exc_of_not_leftStep h.lex h.three_le h1 h2 hd' (hopEnd_terminal hp) with h3 | ⟨Q, hQ, hs⟩
  · exact Or.inl h3
  · right
    by_cases hQX : Q = X
    · exact Or.inl (hQX ▸ hs)
    · exact Or.inr (mem_smallSides.2 ⟨Q, Finset.mem_erase.2 ⟨hQX, hQ⟩, hs⟩)
omit h in
theorem card_smallSides_le_sum : (smallSides A X).card ≤ ∑ Q ∈ smallCells A X, Q.card := by
  refine Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun Q hQ => ?_))
  have hc := isCell_of_small hQ
  exact card_ccwSides hc.2.1 hc.three_le
theorem card_smallSides_le : ((smallSides A X).card : ℤ) ≤ 5 * smallW A X := by
  refine le_trans ?_ h.sum_card_small_le
  exact_mod_cast card_smallSides_le_sum
theorem card_smallSides_le' : ((smallSides A X).card : ℤ) ≤ 5 * smallW A X - 2 * numAdded A := by
  have h1 : ((smallSides A X).card : ℤ) ≤ ∑ Q ∈ smallCells A X, (Q.card : ℤ) := by exact_mod_cast card_smallSides_le_sum
  have hsub : (edgesT A).filter (fun p => dist p.1 p.2 ≠ 1) ⊆ (smallCells A X).biUnion addedSides := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨Q, hQ, hs⟩ := h.exists_small_of_added (mem_edgesT.1 h1) h2
    exact Finset.mem_biUnion.2 ⟨Q, hQ, mem_addedSides.2 ⟨hs, h2⟩⟩
  have h2 : (numAdded A : ℤ) ≤ ∑ Q ∈ smallCells A X, ((addedSides Q).card : ℤ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h3 : ∑ Q ∈ smallCells A X, (Q.card : ℤ) =
      smallW A X + 4 * (smallCells A X).card - 2 * ∑ Q ∈ smallCells A X, ((addedSides Q).card : ℤ) := by
    have e : ∀ Q ∈ smallCells A X, (Q.card : ℤ) = wt Q + 4 - 2 * ((addedSides Q).card : ℤ) := fun Q _ => by
      unfold wt
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    unfold smallW
    ring
  have h4 := h.card_smallCells_le
  linarith
theorem rev_side_mem {s : R2d × R2d} (hs : IsSide X s.1 s.2) : revDart s ∈ core A ×ˢ core A :=
  Finset.mem_product.2 ⟨(side_core h hs).2, (side_core h hs).1⟩
theorem rev_side_initial {s : R2d × R2d} (hs : IsSide X s.1 s.2) : Initial (core A) (revDart s) :=
  initial_of_not (no_left_of_cell h hs)
theorem hopEnd_of_not_conn {s : R2d × R2d} (hs : IsSide X s.1 s.2) (hc : ¬ IsConn A X (s.2, s.1)) :
    hopEnd (core A) (revDart s) ∈ smallSides A X := by
  have hd : dist (revDart s).1 (revDart s).2 = 1 := by
    rw [dist_comm]
    exact h.unit hs
  by_cases hl : ∃ q, LeftStep (core A) (revDart s) q
  · have hp : IsStrip (core A) (revDart s) := ⟨rev_side_initial h hs, hl⟩
    rcases end_cases h (rev_side_mem h hs) hd with h1 | h1 | h1
    · exact absurd ⟨hp, hs, h1⟩ hc
    · exact absurd h1 (h.cell_end hp hs)
    · exact h1
  · have h0 := end_cases h (rev_side_mem h hs) hd
    rw [hopEnd_of_not hl] at h0 ⊢
    rcases h0 with h1 | h1 | h1
    · exact absurd h1.1 (h.disj _ hs.1)
    · exact absurd h1 (Erdos99Lean.not_isSide_both h.cell.2.1 h.cell.three_le hs)
    · exact h1
theorem edge_mem {e : R2d × R2d} (he : IsEdgeT A e.1 e.2) : e ∈ core A ×ˢ core A :=
  Finset.mem_product.2 (edgeT_core h he)
theorem edge_initial {e : R2d × R2d} (he : IsEdgeT A e.1 e.2) : Initial (core A) e := initial_of_not (no_left_of_edgeT h he)
theorem hopEnd_of_edge {e : R2d × R2d} (he : IsEdgeT A e.1 e.2) :
    IsSide X (hopEnd (core A) e).1 (hopEnd (core A) e).2 ∨ hopEnd (core A) e ∈ smallSides A X := by
  by_cases hl : ∃ q, LeftStep (core A) e q
  · obtain ⟨q, hq⟩ := id hl
    rcases end_cases h (edge_mem h he) hq.2.1 with h1 | h1
    · exact absurd h1 (h.rim_end ⟨edge_initial h he, hl⟩ he)
    · exact h1
  · rw [hopEnd_of_not hl]
    by_cases hd : dist e.1 e.2 = 1
    · have h0 := end_cases h (edge_mem h he) hd
      rw [hopEnd_of_not hl] at h0
      exact h0.resolve_left (edgeT_asymm h.lex h.three_le he)
    · obtain ⟨Q, hQ, hs⟩ := h.exists_small_of_added he hd
      exact Or.inr (mem_smallSides.2 ⟨Q, hQ, hs⟩)
end Ring
end Cells
end E99Hoop.Corner
section
open E99Hoop.SecOne E99Hoop.Close
variable {n : ℕ} {A X : Finset R2d} {o : R2d} {R δ : ℝ} (h : Ring n A X o R δ)
noncomputable def E99Hoop.Corner.Cells.offSides (A X : Finset R2d) : Finset (R2d × R2d) :=
  (edgesT A).filter (fun e => ¬ IsSide X (hopEnd (core A) e).1 (hopEnd (core A) e).2)
end
namespace E99Hoop.Corner
open E99Hoop.SecOne E99Hoop.Close
namespace Cells
section Ring
variable {n : ℕ} {A X : Finset R2d} {o : R2d} {R δ : ℝ} (h : Ring n A X o R δ)
include h
theorem hopEnd_edge_injOn : Set.InjOn (hopEnd (core A)) (edgesT A : Set (R2d × R2d)) := by
  intro e he e' he' hh
  have h1 := mem_edgesT.1 (Finset.mem_coe.1 he)
  have h2 := mem_edgesT.1 (Finset.mem_coe.1 he')
  exact hopEnd_injOn (lex_sepCore h.lex) (lex_triCore h.lex) (edge_mem h h1) (edge_mem h h2) (edge_initial h h1) (edge_initial h h2) hh
theorem card_offSides_ge : (edgesT A).card ≤ X.card + (offSides A X).card := by
  have h1 : ((edgesT A).filter (fun e => IsSide X (hopEnd (core A) e).1 (hopEnd (core A) e).2)).card ≤ (ccwSides X).card := by
    refine Finset.card_le_card_of_injOn (hopEnd (core A)) (fun e he => ?_) ((hopEnd_edge_injOn h).mono ?_)
    · exact Finset.mem_coe.2 (mem_ccwSides.2 (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2)
    · exact Finset.coe_subset.2 (Finset.filter_subset _ _)
  rw [card_ccwSides h.cell.2.1 h.cell.three_le] at h1
  have h2 : ((edgesT A).filter (fun e => IsSide X (hopEnd (core A) e).1 (hopEnd (core A) e).2)).card + (offSides A X).card = (edgesT A).card :=
    Finset.card_filter_add_card_filter_not _
  omega
theorem card_inner_add_off_le : (innerStrips A X).card + (offSides A X).card ≤ (smallSides A X).card := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hoff : ∀ e ∈ offSides A X, IsEdgeT A e.1 e.2 := fun e he => mem_edgesT.1 (Finset.mem_filter.1 he).1
  have hsub : (innerStrips A X).image revDart ∪ (offSides A X).image (hopEnd (core A)) ⊆ smallSides A X := by
    refine Finset.union_subset ?_ ?_
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨h1, h2⟩ := mem_innerStrips.1 hq
      rcases strip_start_cases h.lex h.three_le h1 with h3 | ⟨Q, hQ, hs⟩
      · exact absurd (Or.inl (Or.inl h3)) h2
      · refine mem_smallSides.2 ⟨Q, Finset.mem_erase.2 ⟨?_, hQ⟩, hs⟩
        rintro rfl
        exact h2 (Or.inl (Or.inr hs))
    · intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
      exact (hopEnd_of_edge h (hoff e he)).resolve_left (Finset.mem_filter.1 he).2
  have hdisj : Disjoint ((innerStrips A X).image revDart) ((offSides A X).image (hopEnd (core A))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨e, he, hee⟩ := Finset.mem_image.1 hp'
    obtain ⟨h1, h2⟩ := mem_innerStrips.1 hq
    have he' := hoff e he
    have hqe : q = revDart (hopEnd (core A) e) := by rw [hee, revDart_revDart]
    by_cases hl : ∃ q, LeftStep (core A) e q
    · have hs : IsStrip (core A) e := ⟨edge_initial h he', hl⟩
      apply h2
      right
      left
      rw [hqe, hs.hopEnd_rev hS ht]
      exact he'
    · rw [hopEnd_of_not hl] at hqe
      subst hqe
      exact no_left_of_edgeT h he' h1.2
  have h1 := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ revDart_injective,
    Finset.card_image_of_injOn ((hopEnd_edge_injOn h).mono (Finset.coe_subset.2 (show offSides A X ⊆ edgesT A from Finset.filter_subset _ _)))] at h1
end Ring
end Cells
end E99Hoop.Corner
section
open E99Hoop.SecOne E99Hoop.Close
variable {n : ℕ} {A X : Finset R2d} {o : R2d} {R δ : ℝ} (h : Ring n A X o R δ)
noncomputable def E99Hoop.Corner.Cells.looseStrips (A X : Finset R2d) : Finset (R2d × R2d) :=
  (strips A).filter (fun p => revDart p ∈ smallSides A X)
end
namespace E99Hoop.Corner
open E99Hoop.SecOne E99Hoop.Close
namespace Cells
section Ring
variable {n : ℕ} {A X : Finset R2d} {o : R2d} {R δ : ℝ} (h : Ring n A X o R δ)
include h
theorem card_loose_le : ((looseStrips A X).card : ℤ) ≤ 5 * smallW A X := by
  refine le_trans ?_ (card_smallSides_le h)
  have h1 : (looseStrips A X).card ≤ (smallSides A X).card :=
    Finset.card_le_card_of_injOn revDart (fun p hp => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2) revDart_injective.injOn
  exact_mod_cast h1
theorem track_cases {T : Finset (Sym2 R2d)} (hT : T ∈ Erdos99.tracks (core A)) :
    ∃ p, IsStrip (core A) p ∧ stripEdges (core A) p = T ∧ (IsConn A X p ∨ p ∈ looseStrips A X) := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  obtain ⟨p, hp, -, hiff⟩ := exists_strip_of_mem_tracks hS ht hT
  have hpT := ((hiff p).2 (Or.inl rfl)).2
  have hr := hp.rev
  have hrT : stripEdges (core A) (revDart (hopEnd (core A) p)) = T := by rw [hp.stripEdges_rev hS ht, hpT]
  have start : ∀ {q : R2d × R2d}, IsStrip (core A) q → IsEdgeT A q.1 q.2 ∨ IsSide X q.2 q.1 ∨ q ∈ looseStrips A X := by
    intro q hq
    rcases strip_start_cases h.lex h.three_le hq with h1 | ⟨Q, hQ, hs⟩
    · exact Or.inl h1
    · right
      by_cases hQX : Q = X
      · exact Or.inl (hQX ▸ hs)
      · exact Or.inr (Finset.mem_filter.2 ⟨mem_strips.2 hq, mem_smallSides.2 ⟨Q, Finset.mem_erase.2 ⟨hQX, hQ⟩, hs⟩⟩)
  rcases start hp with h1 | h1 | h1
  · rcases start hr with h2 | h2 | h2
    · exact absurd h2 (h.rim_end hp h1)
    · refine ⟨_, hr, hrT, Or.inl ⟨hr, h2, ?_⟩⟩
      rw [hp.hopEnd_rev hS ht]
      exact h1
    · exact ⟨_, hr, hrT, Or.inr h2⟩
  · rcases start hr with h2 | h2 | h2
    · exact ⟨p, hp, hpT, Or.inl ⟨hp, h1, h2⟩⟩
    · exact absurd h2 (h.cell_end hp h1)
    · exact ⟨_, hr, hrT, Or.inr h2⟩
  · exact ⟨p, hp, hpT, Or.inr h1⟩
theorem card_rhombi_le_conn : (Erdos99.rhombi (core A)).card ≤
    ∑ s ∈ (ccwSides X).filter (fun s => IsConn A X (s.2, s.1)), hopLen (core A) (s.2, s.1) + (looseStrips A X).card ^ 2 := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  set 𝓡 := Erdos99.rhombi (core A) with h𝓡
  set C := (ccwSides X).filter (fun s => IsConn A X (s.2, s.1)) with hC
  set L := looseStrips A X with hL
  set S1 := C.biUnion (fun s => 𝓡.filter (Erdos99.Crosses (stripEdges (core A) (s.2, s.1)))) with hS1
  set S2 := ((L ×ˢ L).filter (fun x => stripEdges (core A) x.1 ≠ stripEdges (core A) x.2)).biUnion (fun x =>
    𝓡.filter (fun Q => Erdos99.Crosses (stripEdges (core A) x.1) Q ∧ Erdos99.Crosses (stripEdges (core A) x.2) Q)) with hS2
  have hconn : ∀ {p : R2d × R2d} {Q : Finset R2d}, Q ∈ 𝓡 → IsConn A X p → Erdos99.Crosses (stripEdges (core A) p) Q → Q ∈ S1 := by
    intro p Q hQ hp hc
    exact Finset.mem_biUnion.2 ⟨(p.2, p.1), Finset.mem_filter.2 ⟨mem_ccwSides.2 hp.2.1, hp⟩, Finset.mem_filter.2 ⟨hQ, hc⟩⟩
  have hsub : 𝓡 ⊆ S1 ∪ S2 := by
    intro Q hQ
    obtain ⟨T, hT, T', hT', hne, hiff⟩ := Erdos99.rhombus_two_tracks_of_separated hS ht hQ
    have hc := (hiff T hT).2 (Or.inl rfl)
    have hc' := (hiff T' hT').2 (Or.inr rfl)
    obtain ⟨p, -, rfl, h1⟩ := track_cases h hT
    obtain ⟨p', -, rfl, h2⟩ := track_cases h hT'
    rcases h1 with h1 | h1
    · exact Finset.mem_union_left _ (hconn hQ h1 hc)
    rcases h2 with h2 | h2
    · exact Finset.mem_union_left _ (hconn hQ h2 hc')
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(p, p'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, h2⟩, hne⟩,
        Finset.mem_filter.2 ⟨hQ, hc, hc'⟩⟩)
  have c1 : S1.card ≤ ∑ s ∈ C, hopLen (core A) (s.2, s.1) := by
    refine Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun s hs => ?_))
    have hp := (Finset.mem_filter.1 hs).2.1
    have h1 := hp.trackLength_trackOf hS ht
    rw [← hp.stripEdges_eq hS ht] at h1
    exact h1
  have c2 : S2.card ≤ L.card ^ 2 := by
    refine (Finset.card_biUnion_le_card_mul _ _ 1 fun x hx => ?_).trans ?_
    · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx1
      have h1' := mem_strips.1 (Finset.mem_filter.1 h1).1
      have h2' := mem_strips.1 (Finset.mem_filter.1 h2).1
      exact Erdos99.tracks_cross_at_most_once_of_separated hS ht (h1'.stripEdges_mem hS ht) (h2'.stripEdges_mem hS ht) hx2
    · rw [mul_one, sq, ← Finset.card_product]
      exact Finset.card_le_card (Finset.filter_subset _ _)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add c1 c2))
theorem card_core_eq : 2 * (((core A).card : ℤ) - X.card) = 2 * (Erdos99.rhombi (core A)).card + 2 * (smallCells A X).card +
    ((edgesT A).card - X.card) + smallW A X - 2 * numAdded A := by
  have h1 : ((cells A).card : ℤ) + (core A).card = (primeEdges A).card + 1 := by exact_mod_cast card_cells h.lex
  have h2 : ((primeEdges A).card : ℤ) = (unitEdges A).card + numAdded A := by exact_mod_cast card_primeEdges h.lex h.three_le
  have h3 := sum_wt h.lex h.three_le
  have h4 := h.smallW_add
  rw [sum_wt_exc h.lex] at h4
  have h5 : (cells A).card = (Erdos99.rhombi (core A)).card + (excCells A).card := by
    have := sum_cells_split h.lex (fun _ => 1)
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using this
  have h6 : (smallCells A X).card + 1 = (excCells A).card := Finset.card_erase_add_one h.mem_exc
  have h5' : ((cells A).card : ℤ) = (Erdos99.rhombi (core A)).card + ((smallCells A X).card + 1) := by exact_mod_cast h5.trans (by rw [h6])
  linarith
theorem card_outside_le : (A.filter (fun x => x ∉ convexHull ℝ (X : Set R2d))).card ≤ ((core A).card - X.card) + (freeOut A X).card := by
  have hsub : A.filter (fun x => x ∉ convexHull ℝ (X : Set R2d)) ⊆ (core A \ X) ∪ freeOut A X := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    by_cases hc : x ∈ core A
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hc, fun hxX => h2 (subset_convexHull ℝ _ (Finset.mem_coe.2 hxX))⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, hc, h2⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rwa [Finset.card_sdiff_of_subset h.cell.1] at h1
end Ring
end Cells
open Cells
theorem fewSides : FewSides := by
  intro n A X o R δ h
  refine le_trans ?_ (card_smallSides_le h)
  have h1 : ((ccwSides X).filter (fun s => ¬ IsConn A X (s.2, s.1))).card ≤ (smallSides A X).card := by
    refine Finset.card_le_card_of_injOn (fun s => hopEnd (core A) (revDart s)) (fun s hs => ?_) (fun s hs s' hs' he => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
      exact Finset.mem_coe.2 (hopEnd_of_not_conn h (mem_ccwSides.1 h1) h2)
    · have h1 := mem_ccwSides.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).1
      have h2 := mem_ccwSides.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hs')).1
      exact revDart_injective (hopEnd_injOn (lex_sepCore h.lex) (lex_triCore h.lex) (rev_side_mem h h1) (rev_side_mem h h2)
        (rev_side_initial h h1) (rev_side_initial h h2) he)
  exact_mod_cast h1
theorem innerCount : InnerCount := by
  intro n A X o R δ h
  have h1 : ((innerStrips A X).card : ℤ) + (offSides A X).card ≤ (smallSides A X).card := by exact_mod_cast card_inner_add_off_le h
  have h2 : ((edgesT A).card : ℤ) ≤ X.card + (offSides A X).card := by exact_mod_cast card_offSides_ge h
  have h3 := card_smallSides_le' h
  have h4 := h.smallW_eq
  have hne : (core A \ diamPoints A).Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by have := h.cell.three_le; omega : 0 < X.card)
    exact ⟨x, Finset.mem_sdiff.2 ⟨h.cell.1 hx, h.disj x hx⟩⟩
  have h5 := three_le_added_add_slack h.lex h.three_le hne
  have h6 := slack₁_nonneg h.lex
  have h7 := slack₂_nonneg h.lex
  linarith
theorem outsideCount : OutsideCount := by
  intro K₀
  refine ⟨2 * K₀ + 2050 * K₀ ^ 2, fun n A X o R δ h hw hq _ _ => ?_⟩
  have h1 := card_outside_le h
  have h2 := card_core_eq h
  have h3 := card_rhombi_le_conn h
  have h4 := card_loose_le h
  have h5 := h.card_smallCells_le
  have h6 := h.card_free_le
  have hw0 := h.smallW_nonneg
  have h7 : (looseStrips A X).card ≤ 5 * K₀ := by
    have : ((looseStrips A X).card : ℤ) ≤ 5 * K₀ := by linarith
    exact_mod_cast this
  have h8 : (looseStrips A X).card ^ 2 ≤ 25 * K₀ ^ 2 := by
    have := Nat.pow_le_pow_left h7 2
    linarith [this, mul_pow 5 K₀ 2]
  have h9 : (freeOut A X).card ≤ 2025 * K₀ ^ 2 := by
    have e1 : (0 : ℝ) ≤ smallW A X := by exact_mod_cast hw0
    have e2 : (smallW A X : ℝ) ≤ K₀ := by exact_mod_cast hw
    have e3 := pow_le_pow_left₀ e1 e2 2
    have e4 : ((freeOut A X).card : ℝ) ≤ 2025 * (K₀ : ℝ) ^ 2 := by linarith
    exact_mod_cast e4
  have h10 : (core A).card - X.card ≤ (Erdos99.rhombi (core A)).card + 2 * K₀ := by
    have : ((core A).card : ℤ) - X.card ≤ (Erdos99.rhombi (core A)).card + 2 * K₀ := by
      have := Int.natCast_nonneg (numAdded A)
      linarith
    omega
  linarith
end E99Hoop.Corner
end

section -- E99Hoop.Corner.Final
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition IsLexMinimalOptimum core diamPoints IsEdgeT edgesT)
namespace E99Hoop.Corner
open E99Hoop.SecOne E99Hoop.Close
theorem ring_of_largeCell {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {o : R2d} {P : Finset ℂ} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 10000)
    (hD : 80 ≤ Metric.diam (A : Set R2d)) (hP : LargeCell κ A o P) (hno : ¬ ∃ z ∈ diamPoints A, Erdos99.toC z ∈ P) :
    ∃ X, Ring n A X o (Metric.diam (A : Set R2d) / 2) (κ * (Metric.diam (A : Set R2d) / 2)) := by
  obtain ⟨X, hX, rfl, hr⟩ := exists_cell_of_largeCell h hD (hP.mono hκ)
  obtain ⟨-, -, hin, hout, -⟩ := hP
  refine ⟨X, h, hX, ⟨by positivity, by nlinarith, hr.big, hr.diam, ?_, ?_⟩, ?_⟩
  · intro x hx
    rw [← Erdos99Lean.toC_mem_convexHull_iff]
    apply hin
    rw [Metric.mem_closedBall, LinearIsometryEquiv.dist_map]
    have h1 := Metric.mem_closedBall.1 hx
    linarith
  · intro x hx
    have h1 := Metric.mem_closedBall.1 (hout (Finset.mem_coe.2 hx))
    linarith
  · intro z hz hzF
    apply hno
    refine ⟨z, hzF, ?_⟩
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    exact hz
theorem not_better {n : ℕ} {A A' : Finset R2d} (h : IsLexMinimalOptimum n A) (hc : A.card ≤ A'.card) (hs : Sep (A' : Set R2d))
    (hd : Metric.diam (A' : Set R2d) < Metric.diam (A : Set R2d)) : False := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hc
  have h1 := h.1.1.diam_le_of_separated (hB.trans h.1.1.1) (fun p hp q hq hpq => hs p (hBA hp) q (hBA hq) hpq)
  have h2 : Metric.diam (B : Set R2d) ≤ Metric.diam (A' : Set R2d) :=
    Metric.diam_mono (Finset.coe_subset.2 hBA) A'.finite_toSet.isBounded
  linarith
theorem Walk.mono_error {X : Finset R2d} {o : R2d} {R ε ε' : ℝ} {v : ℕ → R2d} {φ : ℕ → ℝ} (w : Walk X o R ε v φ) (hR : 0 ≤ R) (h : ε ≤ ε') :
    Walk X o R ε' v φ :=
  ⟨w.side, w.dir, w.per_v, w.per_φ, w.surj, w.inj, w.mono, fun i j h1 h2 => (w.lin i j h1 h2).trans h,
    fun i => (w.pos i).trans (mul_le_mul_of_nonneg_right h hR), w.start⟩
theorem Member.mono_error {A X : Finset R2d} {o : R2d} {R ε ε' : ℝ} {K : ℕ} {v : ℕ → R2d} {φ : ℕ → ℝ} {r : ℕ → ℕ} (w : Member A X o R ε K v φ r)
    (h : ε ≤ ε') : Member A X o R ε' K v φ r :=
  ⟨w.walk.mono_error (by have h1 := w.diam; have h2 : 0 ≤ Metric.diam (A : Set R2d) := Metric.diam_nonneg; linarith) h, w.conv, w.sub, w.sep, w.diam,
    w.r_le, w.few, w.count⟩
theorem commonCorner_of (h1 : LayerExists) (h2 : ArcLimit) (h3 : Rebuild) : CommonCorner := by
  by_contra hcon
  obtain ⟨K, h1⟩ := h1
  have key : ∀ k : ℕ, ∃ (n : ℕ) (A X : Finset R2d) (o : R2d) (M : ℕ) (m : ℤ) (v : ℕ → R2d) (φ : ℕ → ℝ) (C : ℕ → Finset (Fin M)) (α a b : Fin M → ℝ),
      IsLexMinimalOptimum n A ∧ (k : ℝ) ≤ Metric.diam (A : Set R2d) / 2 ∧
      Member A X o (Metric.diam (A : Set R2d) / 2) (1 / ((k : ℝ) + 1)) K v φ (fun i => (C i).card) ∧
      ArcData (thick A X) φ K M m C α a b (1 / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨κ, hκ, R₀, hk⟩ := h1 (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨N', hN'⟩ := exists_diam_ge (max 80 (2 * max (k : ℝ) R₀))
    unfold CommonCorner at hcon
    push Not at hcon
    obtain ⟨n, hn, A, hA, o, P, hP, hno⟩ := hcon (min κ (1 / 10000)) (by positivity) N'
    have hD := hN' n hn A hA.1.1
    have hD1 := (le_max_left _ _).trans hD
    have hD2 := (le_max_right _ _).trans hD
    have hD3 := le_max_left (k : ℝ) R₀
    have hD4 := le_max_right (k : ℝ) R₀
    obtain ⟨X, hX⟩ := ring_of_largeCell hA (by positivity) (min_le_right _ _) hD1 hP (by push Not; exact hno)
    obtain ⟨M, m, v, φ, C, α, a, b, h4, h5⟩ := hk n A X o _ _ hX (by linarith) (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
    exact ⟨n, A, X, o, M, m, v, φ, C, α, a, b, hA, by linarith, h4, h5⟩
  choose n A X o M m v φ C α a b hlex hR hmem harc using key
  have hε : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, m', α', a', b', H, Z, S, hL, hnear⟩ := h2 K (fun k => thick (A k) (X k)) φ M m C α a b _ harc hε
  obtain ⟨η, hη, R₀, hreb⟩ := h3 N m' α' a' b' H Z S hL K
  obtain ⟨k₁, hk₁⟩ := ((hε.eventually (gt_mem_nhds hη)).and (Filter.eventually_ge_atTop ⌈R₀⌉₊)).exists_forall_of_atTop
  obtain ⟨k, hk, hk2, hk3⟩ := hnear η hη k₁
  obtain ⟨hk4, hk5⟩ := hk₁ k hk
  have hk6 : R₀ ≤ Metric.diam (A k : Set R2d) / 2 := (Nat.le_ceil R₀).trans ((Nat.cast_le.2 hk5).trans (hR k))
  obtain ⟨A', hc, hs, hd⟩ := hreb (A k) (X k) (o k) _ (v k) (φ k) _ ((hmem k).mono_error hk4.le) hk6 hk2
    (fun i hi => hk3 i (Finset.card_ne_zero.1 hi))
  exact not_better (hlex k) hc hs hd
end E99Hoop.Corner
end
