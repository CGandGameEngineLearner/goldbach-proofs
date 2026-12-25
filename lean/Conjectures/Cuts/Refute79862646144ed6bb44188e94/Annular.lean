import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Frames
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Choose

/-!
# Round frames of arbitrary relative thickness

Cover a circle midway between the prescribed radii by finitely many small
balls. Around each centre ask for four crossings forming a square frame and
one horizontal crossing through its middle. This last crossing meets the
frames of all sufficiently close centres. The union is connected because
the circle is connected. A continuum joining the two sides of the round
annulus reaches the middle circle and hence crosses a local square frame.

This replaces the staircase and winding number argument by a finite cover.
Every crossing required here is in an axis-aligned rectangle strictly
inside the original open annulus.
-/

open Set Metric Relation

namespace Peres

def MiddleBar (p : ℂ) (δ : ℝ) (B : Set ℂ) : Prop :=
  StripCrossing false (p.re - 3 * δ) (p.re + 3 * δ) (p.im - δ / 2) (p.im + δ / 2) B

/-- Five prescribed crossings centred at one point. -/
def LocalCrossings (p : ℂ) (δ : ℝ) (S : Set ℂ) : Prop :=
  SquareSides p δ (2 * δ) S ∧
    HasStrip false (p.re - 3 * δ) (p.re + 3 * δ) (p.im - δ / 2) (p.im + δ / 2) S

variable {p q : ℂ} {δ : ℝ} {B F K S : Set ℂ}

/-- A horizontal bar meets every nearby local frame. -/
theorem MiddleBar.meets_frame (hb : MiddleBar q δ B)
    (hf : IsFrame (squareRadius p) δ (2 * δ) F) (hδ : 0 < δ)
    (hd : dist p q < δ / 2) : (F ∩ B).Nonempty := by
  unfold MiddleBar at hb
  obtain ⟨x, hx, hx'⟩ := hb.start
  obtain ⟨y, hy, hy'⟩ := hb.finish
  change x.re = q.re - 3 * δ at hx'
  change y.re = q.re + 3 * δ at hy'
  have hm : q.re ∈ Icc x.re y.re := ⟨by linarith, by linarith⟩
  obtain ⟨z, hz, hz'⟩ :=
    hb.connected.isPreconnected.intermediate_value hx hy Complex.continuous_re.continuousOn hm
  have hyz : q.im - δ / 2 ≤ z.im ∧ z.im ≤ q.im + δ / 2 := hb.across z hz
  have h := max_lt_iff.mp ((squareRadius_le_dist p q).trans_lt ((dist_comm q p).trans_lt hd))
  have h₁ := abs_lt.mp h.1
  have h₂ := abs_lt.mp h.2
  have hin : squareRadius p z ≤ δ := by
    rw [squareRadius, max_le_iff, abs_le, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hout : 2 * δ ≤ squareRadius p y :=
    le_max_of_le_left (le_abs.mpr (.inl (by linarith)))
  exact hf.2.2.2 B ⟨hb.compact, hb.connected.isPreconnected, ⟨z, hz, hin⟩, y, hy, hout⟩

private def FramePiece (p : ℂ) (δ : ℝ) (K : Set ℂ) : Prop :=
  ∃ F B : Set ℂ, IsFrame (squareRadius p) δ (2 * δ) F ∧ MiddleBar p δ B ∧ K = F ∪ B

private theorem LocalCrossings.exists_piece (h : LocalCrossings p δ S) (hδ : 0 < δ) :
    ∃ K ⊆ S, FramePiece p δ K := by
  obtain ⟨F, hF, hf⟩ := h.1.hasFrame hδ.le (by linarith)
  obtain ⟨B, hB, hb⟩ := h.2
  exact ⟨F ∪ B, union_subset hF hB, F, B, hf, hb, rfl⟩

private theorem FramePiece.compact (h : FramePiece p δ K) : IsCompact K := by
  obtain ⟨F, B, hf, hb, rfl⟩ := h
  unfold MiddleBar at hb
  exact hf.1.union hb.compact

private theorem FramePiece.connected (h : FramePiece p δ K) (hδ : 0 < δ) : IsConnected K := by
  obtain ⟨F, B, hf, hb, rfl⟩ := h
  have hi := hb.meets_frame hf hδ (by rw [dist_self]; exact half_pos hδ)
  unfold MiddleBar at hb
  exact IsConnected.union hi hf.2.1 hb.connected

private theorem FramePiece.meets {L : Set ℂ} (h : FramePiece p δ K) (k : FramePiece q δ L)
    (hδ : 0 < δ) (hd : dist p q < δ / 2) : (K ∩ L).Nonempty := by
  obtain ⟨F, B, hf, _, rfl⟩ := h
  obtain ⟨G, H, _, hh, rfl⟩ := k
  exact (hh.meets_frame hf hδ hd).mono (inter_subset_inter subset_union_left subset_union_right)

private theorem FramePiece.bound (h : FramePiece p δ K) (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ K) : squareRadius p z ≤ 3 * δ := by
  obtain ⟨F, B, hf, hb, rfl⟩ := h
  rcases hz with hz | hz
  · exact (show squareRadius p z ≤ 2 * δ from (hf.2.2.1 hz).2).trans (by linarith)
  · unfold MiddleBar at hb
    have hx : p.re - 3 * δ ≤ z.re ∧ z.re ≤ p.re + 3 * δ := hb.along z hz
    have hy : p.im - δ / 2 ≤ z.im ∧ z.im ≤ p.im + δ / 2 := hb.across z hz
    rw [squareRadius, max_le_iff, abs_le, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem pieces_connected {P : Set ℂ} {A : ℂ → Set ℂ} (hc : IsConnected K)
    (hδ : 0 < δ) (hp : P ⊆ K) (hcover : ∀ z ∈ K, ∃ p ∈ P, dist z p < δ / 8)
    (ha : ∀ p ∈ P, FramePiece p δ (A p)) : IsConnected (⋃ p ∈ P, A p) := by
  obtain ⟨z, hz⟩ := hc.nonempty
  obtain ⟨p, hP, _⟩ := hcover z hz
  refine IsConnected.biUnion_of_reflTransGen ⟨p, hP⟩ (fun q hq => (ha q hq).connected hδ) ?_
  intro x hx y hy
  let edge := fun i j => (A i ∩ A j).Nonempty ∧ i ∈ P
  let Q := fun u => ∀ i ∈ P, dist u i < δ / 8 → ReflTransGen edge x i
  have hstart : Q x := fun i hi hxi =>
    ReflTransGen.single ⟨(ha x hx).meets (ha i hi) hδ (by linarith), hx⟩
  have hstep : ∀ u ∈ K, ∀ v ∈ K, dist u v < δ / 8 → Q u → Q v := by
    intro u hu v _ huv hU j hj hvj
    obtain ⟨i, hi, hui⟩ := hcover u hu
    have hij : dist i j < δ / 2 := by
      have htri := dist_triangle4 i u v j
      rw [dist_comm i u] at htri
      linarith only [htri, hui, huv, hvj, hδ]
    exact (hU i hi hui).tail ⟨(ha i hi).meets (ha j hj) hδ hij, hi⟩
  have hε : 0 < δ / 8 := by linarith
  exact chain_induction hc.isPreconnected hε Q hstep (hp hx) hstart y (hp hy) y hy
    (by rwa [dist_self])

private theorem frame_from_cover {o : ℂ} {r R t : ℝ} {P : Set ℂ}
    (hrt : r ≤ t) (htR : t ≤ R) (ht : 0 ≤ t) (hδ : 0 < δ)
    (hp : P ⊆ sphere o t) (hfin : P.Finite)
    (hcover : ∀ z ∈ sphere o t, ∃ p ∈ P, dist z p < δ / 8)
    (hband : ∀ p ∈ P, ∀ z, squareRadius p z ≤ 3 * δ → r < dist z o ∧ dist z o < R)
    (hS : ∀ p ∈ P, LocalCrossings p δ S) :
    HasFrame (fun z => dist z o) r R S := by
  choose! A hsub ha using fun p hp => (hS p hp).exists_piece hδ
  let F := ⋃ p ∈ P, A p
  have hF : F ⊆ S := by
    intro z hz
    obtain ⟨p, hp, hz⟩ := mem_iUnion₂.mp hz
    exact hsub p hp hz
  have hk : IsCompact F := hfin.isCompact_biUnion fun p h => (ha p h).compact
  have hc : IsConnected F :=
    pieces_connected (isConnected_sphere (by simp) o ht) hδ hp hcover ha
  refine ⟨F, hF, hk, hc, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp, hz⟩ := mem_iUnion₂.mp hz
    have h := hband p hp z ((ha p hp).bound hδ hz)
    exact ⟨h.1.le, h.2.le⟩
  · rintro C ⟨hkC, hcC, ⟨x, hx, hxr⟩, y, hy, hyR⟩
    have hdist : Continuous (fun z : ℂ => dist z o) := continuous_id.dist continuous_const
    obtain ⟨z, hz, hz'⟩ := hcC.intermediate_value hx hy hdist.continuousOn
      (show t ∈ Icc (dist x o) (dist y o) from ⟨hxr.trans hrt, htR.trans hyR⟩)
    obtain ⟨p, hp, hd⟩ := hcover z (mem_sphere.mpr hz')
    obtain ⟨G, B, hg, _, he⟩ := ha p hp
    have hin : squareRadius p z ≤ δ :=
      (squareRadius_le_dist p z).trans (by linarith only [hd, hδ])
    have hout : 2 * δ ≤ squareRadius p x := by
      by_contra h
      have h' := hband p hp x (by linarith)
      exact h'.1.not_ge hxr
    have hGC := hg.2.2.2 C ⟨hkC, hcC, ⟨z, hz, hin⟩, x, hx, hout⟩
    have hgA : G ⊆ A p := he.symm ▸ subset_union_left
    exact hGC.mono (inter_subset_inter_left C (hgA.trans (subset_biUnion_of_mem hp)))

/-- Finitely many prescribed five-strip patterns suffice for a separating
continuum in any round annular band, however thin. Every pattern and its
bounding square lie strictly between the two radii. -/
theorem exists_round_frame_layout (o : ℂ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    ∃ (δ : ℝ) (P : Set ℂ), 0 < δ ∧ P.Finite ∧ P ⊆ sphere o ((r + R) / 2) ∧
      (∀ p ∈ P, ∀ z, squareRadius p z ≤ 3 * δ → r < dist z o ∧ dist z o < R) ∧
      ∀ S : Set ℂ, (∀ p ∈ P, LocalCrossings p δ S) → HasFrame (fun z => dist z o) r R S := by
  let δ := (R - r) / 20
  let t := (r + R) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  have hε : 0 < δ / 8 := by linarith
  have hcov : sphere o t ⊆ ⋃ p ∈ sphere o t, ball p (δ / 8) :=
    fun z hz => mem_iUnion₂.mpr ⟨z, hz, mem_ball_self hε⟩
  obtain ⟨P, hp, hfin, hcover⟩ := (isCompact_sphere o t).elim_finite_subcover_image
    (fun _ _ => isOpen_ball) hcov
  have hband : ∀ p ∈ P, ∀ z, squareRadius p z ≤ 3 * δ → r < dist z o ∧ dist z o < R := by
    intro p hP z hz
    have hsq := pow_le_pow_left₀ (squareRadius_nonneg p z) hz 2
    have hd : dist z p ≤ 6 * δ := by
      apply le_of_sq_le_sq _ (by linarith)
      nlinarith only [dist_sq_le_twice_squareRadius_sq p z, hsq, sq_nonneg δ]
    have he : dist p o = t := mem_sphere.mp (hp hP)
    have h₁ := dist_triangle_left p o z
    have h₂ := dist_triangle z p o
    unfold δ at hd
    unfold t at he
    constructor <;> linarith only [hd, he, h₁, h₂, hrR]
  refine ⟨δ, P, hδ, hfin, hp, hband, fun S => frame_from_cover
    (t := t) (by unfold t; linarith) (by unfold t; linarith) (by unfold t; linarith)
    hδ hp hfin ?_ hband⟩
  intro z hz
  obtain ⟨p, hp, hpz⟩ := mem_iUnion₂.mp (hcover hz)
  exact ⟨p, hp, mem_ball.mp hpz⟩

end Peres
