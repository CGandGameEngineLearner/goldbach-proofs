import Conjectures.EdgePublic.FerroTrueOrbitDensity.Localize
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PathJoint

noncomputable section
namespace FTOD.Patch
open Axis Pack Finset Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {β ε : ℝ} {r n : ℕ}

theorem implement (hb : 0 < β) (c : Choice r (β/2) ε) (G D : Finset (X (r+n)))
    (p : G → c.m.ι → Plan (r+n))
    (hl : ∀ (x : G) j, Legal (β/2) (slide D x) (p x j))
    (ht : ∀ x j, duration (p x j) = c.T)
    (hp : ∀ (x : G) j, run (ham (β/2) univ) (p x j) * exp ((-c.T) • ham (β/2) univ) =
      1 + project r n x (c.m.u j)) :
    Layout β c n (halo D c.N) G := by
  let _ := c.m.index
  let E := fun x : G => slide (halo D c.N) x
  let κ := c.m.δ*ε
  have hk : 0 ≤ κ := mul_nonneg c.m.pos.le (c.m.pos.le.trans c.m.small)
  have hcut (x : G) (j : c.m.ι) :
      ∃ Y P, CutState (β/2) c.T κ (slide D x) (E x) (drive (p x j)) Y P
        (project r n x (c.m.u j)) :=
    localize drive_legal drive_play c.time.le (c.half.trans (by norm_num))
      c.mild c.tiny (slide_halo _ _ _) hk c.decay (hl x j) (ht x j) (hp x j)
  choose Y P hYP using hcut
  let W := fun (x : G) (j : c.m.ι) => P x j 0 - 1
  let graph := tileGraph (halo D c.N) G
  have hu (I : Finset ↥G) (σ : G → c.m.ι) :
      ∃ U, graph.Independent I →
        Nonempty (Schedule I U (fun i => W i (σ i)) κ) ∧
          Lee.ScaledHeat (U * exp ((1/2:ℝ) • spinH (r+n) β)) := by
    by_cases hd : graph.Independent I
    · obtain ⟨U,hU⟩ := simultaneous (I := I) (p := fun i => p i (σ i))
        (D := fun i => slide D i.val) (E := E)
        (Y := fun i => Y i (σ i)) (P := fun i => P i (σ i))
        (increment := fun i => project r n i.val (c.m.u (σ i)))
        drive_joint hb c.time c.half c.mild c.tiny c.tolerance
        (fun i _ => slide_halo D i _) (tileGraph_independent hd)
        (fun i _ => hl i _) (fun i _ => ht i _) (fun i _ => hYP i _)
      exact ⟨U,fun _ => hU⟩
    · exact ⟨0,fun h => False.elim (hd h)⟩
  choose U hU using hu
  refine ⟨W,U,?_,fun i j => (hYP i j).small,fun i j => (hYP i j).cost,
    fun I hI σ => (hU I σ hI).1,fun I hI σ => (hU I σ hI).2⟩
  intro i j
  exact ((hYP i j).supp 0 (Set.left_mem_Icc.mpr c.time.le)).2.sub (Supported.one _)

theorem install_positive (hb : 0 < β) : Install β := by
  intro r ε c n D G w _ hw
  refine implement hb c G D (fun x j => relocate x (w j))
    (fun x j => relocate_legal (hw j).1 x) ?_ ?_
  · intro x j
    rw [relocate_duration]
    exact (hw j).2.1
  · intro x j
    exact relocate_eq (hw j).2.2 x

theorem realizable_positive (hb : 0 < β) : Realizable β :=
  realize_of_install hb (install_positive hb)

end FTOD.Patch
