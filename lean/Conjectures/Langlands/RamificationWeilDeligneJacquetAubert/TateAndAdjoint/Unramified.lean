
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.InducedDual
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.SecondFlags

/-! The diagonal projection of the upper Borel respects the congruence
filtration. The induced pairing therefore works without a unitarity
assumption on the inducing character. -/
noncomputable section
namespace LanglandsAutomorphic.TateAndAdjoint.RankTwo
open Matrix Casselman Jacquet

variable {K R : Type*} [Field K] [CommRing R]

def diagonalOf (b : (plus (K := K)).borel) : T K := b.property.choose_spec.choose

theorem diagonal_entries (b : (plus (K := K)).borel) :
    (diagonalOf b).1.val = b.val.val 0 0 ∧ (diagonalOf b).2.val = b.val.val 1 1 ∧
    b.val.val 1 0 = 0 := by
  have e : b.val = up b.property.choose * torus (diagonalOf b) :=
    b.property.choose_spec.choose_spec
  rw [e]
  simp [up,torus,diag]

def diagonalMap : (plus (K := K)).borel →* T K where
  toFun := diagonalOf
  map_one' := by
    apply Prod.ext <;> apply Units.ext
    · rw [(diagonal_entries _).1]; rfl
    · rw [(diagonal_entries _).2.1]; rfl
  map_mul' b c := by
    apply Prod.ext <;> apply Units.ext
    · rw [(diagonal_entries _).1, Prod.fst_mul, Units.val_mul, (diagonal_entries b).1,
        (diagonal_entries c).1]
      simp [Matrix.mul_apply, Fin.sum_univ_two, (diagonal_entries c).2.2]
    · rw [(diagonal_entries _).2.1, Prod.snd_mul, Units.val_mul, (diagonal_entries b).2.1,
        (diagonal_entries c).2.1]
      simp [Matrix.mul_apply, Fin.sum_univ_two, (diagonal_entries b).2.2]

namespace Chart
variable (C : Chart R K) [IsLocalRing R]

theorem preserves_level {n : ℕ} (hn : 0 < n) (b : (plus (K := K)).borel)
    (h : b.val ∈ C.group n) : torus (diagonalOf b) ∈ C.group n := by
  obtain ⟨g,hg,e⟩ := h
  obtain ⟨h₁,_,_,h₂⟩ := mem_level.mp hg
  let u := (pivot C.nonunit hn h₁).unit
  let v := (pivot C.nonunit hn h₂).unit
  have hu : u.val = g.val 0 0 := rfl
  have hv : v.val = g.val 1 1 := rfl
  refine ⟨diag u v, by simp [mem_level, diag, hu, hv, h₁, h₂], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torus, diag, GeneralLinearGroup.map_apply, hu, hv,
      (diagonal_entries b).1, (diagonal_entries b).2.1, ← e]

variable [TopologicalSpace (GL₂ K)] [TopologicalSpace (T K)]
    (L : Levels (GL₂ K))

def split (hL : ∀ i, (L.K i).toSubgroup = C.group (i+1))
    (hT : diagonalBasis L) (d : T K →* ℂˣ) : LeviSplit (plus.parabolic d) where
  π := diagonalMap
  radical u := by
    obtain ⟨x,hx⟩ := u.property
    change diagonalOf u.val = 1
    apply Prod.ext <;> apply Units.ext
    · exact (diagonal_entries u.val).1.trans (congrArg (fun g : GL₂ K => g.val 0 0) hx)
    · exact (diagonal_entries u.val).2.1.trans (congrArg (fun g : GL₂ K => g.val 1 1) hx)
  section_m m := by
    change diagonalOf ((plus.parabolic d).m m) = m
    apply Prod.ext <;> apply Units.ext
    · exact (diagonal_entries ((plus.parabolic d).m m)).1
    · exact (diagonal_entries ((plus.parabolic d).m m)).2.1
  decompose b :=
    ⟨plus.root d b.property.choose, Subtype.ext b.property.choose_spec.choose_spec⟩
  small H := by
    obtain ⟨i,hi⟩ := hT H
    refine ⟨L.K i, fun b hb => hi (diagonalOf b) ?_⟩
    change b.val ∈ (L.K i).toSubgroup at hb
    change _ ∈ (L.K i).toSubgroup
    rw [hL] at hb ⊢
    exact C.preserves_level (Nat.succ_pos i) b hb

variable [IsTopologicalGroup (GL₂ K)] [IsTopologicalGroup (T K)]

/-- Arbitrary unramified inducing character; the target principal series
is not required to be unramified. -/
def unramified_second (v : C.Comparable) (hc : IsCompact (C.group 0 : Set (GL₂ K)))
    (hL : ∀ i, (L.K i).toSubgroup = C.group (i+1)) (hT : diagonalBasis L)
    (ho : IsOpen (C.integralTorus : Set (T K))) (ht : IsCompact (C.integralTorus : Set (T K)))
    (d : T K →* ℂˣ) (hd : LeviTopology (plus.parabolic d))
    (hd' : LeviTopology (minus.parabolic d⁻¹))
    (χ η : T K →* ℂˣ) (hχ : C.Unramified χ) (μ : (plus.parabolic d).FlagIntegral) :
    ((plus.parabolic d).i (line χ)).IntertwiningMap ((plus.parabolic d).i (line η)) ≃ₗ[ℂ]
    (line χ).IntertwiningMap ((minus.parabolic d⁻¹).r ((plus.parabolic d).i (line η))) :=
  let B := linePair χ (C.unramified_smooth χ hχ ho)
  let hm : Pair.HasCompactOpen (T K) := ⟨⟨_,ho⟩,ht⟩
  let fin := C.finiteFlags v hc d
  (C.opposite L hL d).second hm ((plus.parabolic d).smooth_i (line η))
    ((plus.parabolic d).principal_admissible η fin) hd hd' (C.shrinking L hL hT d hd)
    B ((C.split L hL hT d).inducedPair μ hd hm fin B)

end Chart
end LanglandsAutomorphic.TateAndAdjoint.RankTwo

