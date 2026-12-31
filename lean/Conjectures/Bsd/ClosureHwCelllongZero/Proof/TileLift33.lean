import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Stair31
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroTile32
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.S1

noncomputable section
namespace ShortPhase.TileLift
open Conjectures.Bsd.SeedTests.Window FlipHarm.Conductor.ZeroSquare
open DirectBank Cumulative MeasureTheory Finset Filter Topology

variable {ι : Type*} (P : Palette) (a : ι → Style) (M : ℕ)

abbrev Slice (P : Palette) := Fin (P.n+1)
abbrev Vertex (P : Palette) (ι : Type*) := ι × Slice P × ℕ

def radius (p : Vertex P ι) : ℝ := radius33 P (a p.1) p.2.1 M p.2.2

variable (i : ι) (k : Slice P)

def tile (m : ℝ) (hM : 0 < M) : Tile (Vertex P ι) where
  P := P
  B := tileBase P (a i) k
  b := tileHi P (a i) k
  a := start33 P (a i) k M
  M := M
  k := fun j => (i,k,j)
  m := m
  ha := start33_mono P (a i) k M
  hend := start33_last P (a i) k hM
  hb := by rw [start33_zero]; exact le_max_left _ _
  hl := by rw [start33_zero]; exact le_max_right _ _
  hu := min_le_right _ _

lemma tile_mono (m : ℝ) (hM : 0 < M) :
    Monotone (radius P a M ∘ (tile P a M i k m hM).k) :=
  radius33_mono P (a i) k M

lemma tile_zero (m : ℝ) (hM : 0 < M) :
    radius P a M ((tile P a M i k m hM).k 0) = 0 :=
  radius33_zero P (a i) k M

def part (f : Vertex P ι → ℝ) (x : ℝ) :=
  Real.exp (tileBase P (a i) k-x)/P.norm *
    stair M (start33 P (a i) k M) (tileHi P (a i) k) (fun j => f (i,k,j)) x

def profile (f : Vertex P ι → ℝ) (x : ℝ) := ∑ j, part P a M i j f x

lemma part_fourier (m : ℝ) (hM : 0 < M) (f : Vertex P ι → ℝ) (t : ℝ) :
    (tile P a M i k m hM).F f t =
      ∫ x : ℝ, (part P a M i k f x:ℂ) * Complex.exp (t*Complex.I*x) := by
  change ShortPhase.Cumulative.sample M (start33 P (a i) k M) (tileHi P (a i) k)
    (fun j => f (i,k,j)) P (tileBase P (a i) k) t = _
  rw [sample_eq _ _ _ _ _ _ (start33_mono P (a i) k M) (start33_last P (a i) k hM)]
  simp only [part,core,Complex.ofReal_mul]

lemma part_zero {x : ℝ} (hx : x ∉ Set.Ioc (tileLo P (a i) k) (tileHi P (a i) k))
    (f : Vertex P ι → ℝ) : part P a M i k f x = 0 := by
  rw [part,stair_outside _ _ _ _ (start33_mono P (a i) k M)
    (by rwa [start33_zero]),mul_zero]

lemma profile_here {x : ℝ} (hx : x ∈ Set.Ioc (tileLo P (a i) k) (tileHi P (a i) k))
    (f : Vertex P ι → ℝ) : profile P a M i f x = part P a M i k f x := by
  have hb : x ∈ band :=
    ⟨lt_of_le_of_lt (le_max_right _ _) hx.1,hx.2.trans (min_le_right _ _)⟩
  unfold profile
  exact sum_eq_single_of_mem k (mem_univ _) fun j _ h =>
    part_zero P a M i j (fun g => h ((tile33_unique P (a i) hb).unique g hx)) f

lemma profile_out {x : ℝ} (hx : x ∉ band) (f : Vertex P ι → ℝ) :
    profile P a M i f x = 0 := by
  exact sum_eq_zero fun j _ => part_zero P a M i j
    (fun g => hx ⟨lt_of_le_of_lt (le_max_right _ _) g.1,g.2.trans (min_le_right _ _)⟩) f

lemma profile_clip (hM : 0 < M) {x : ℝ} (hx : x ∈ band) (u : ℝ) :
    |profile P a M i (fun p => clip (radius P a M p) u) x -
      P.f (P.wrap (x+(a i).1)) * clip (P.C (P.atStyle x (a i))) u| ≤ 2*err33 P M := by
  obtain ⟨l,hl,_⟩ := tile33_unique P (a i) hx
  have hx' : x ∈ Set.Ioc (start33 P (a i) l M 0) (start33 P (a i) l M M) := by
    rwa [start33_zero,start33_last P (a i) l hM]
  obtain ⟨j,hj,y⟩ := locate M _ (start33_mono P (a i) l M) hx'
  rw [profile_here P a M i l hl,part,stair_inside M (start33 P (a i) l M) (tileHi P (a i) l)
    (fun j => clip (radius P a M (i,l,j)) u)
    (start33_mono P (a i) l M) (start33_last P (a i) l hM)
    (by change clip (radius33 P (a i) l M 0) u = 0; rw [radius33_zero]; simp [clip]) hj y,← tile33_f P (a i) l hl,← mul_sub,abs_mul]
  rw [abs_of_pos (P.f_pos _)]
  refine mul_le_mul (P.f_le _) ?_ (abs_nonneg _) (by norm_num)
  rw [clip_comm _ u,clip_comm _ u]
  exact (clip_sub_le u _ _).trans (radius33_error P (a i) l hj y)

def clipped (u x : ℝ) :=
  band.indicator (fun y => P.f (P.wrap (y+(a i).1)) * clip (P.C (P.atStyle y (a i))) u) x

lemma profile_limit (x u : ℝ) :
    Tendsto (fun N => profile P a N i (fun p => clip (radius P a N p) u) x)
      atTop (𝓝 (clipped P a i u x)) := by
  by_cases h : x ∈ band
  · rw [clipped,Set.indicator_of_mem h]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hz := (err33_tendsto P).const_mul 2
    rw [mul_zero] at hz
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    simpa only [Real.norm_eq_abs] using profile_clip P a N i hN h u
  · have out (N : ℕ) := profile_out P a N i h
    simp only [out,clipped,Set.indicator_of_notMem h]
    exact tendsto_const_nhds

end ShortPhase.TileLift
end
