import Conjectures.TriangleLogSaving.Mbr10.Motion

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset
open scoped Classical
noncomputable section
namespace MBR

open Clusters

def Spread (K : ℕ) (d B η : ℝ) :=
  ∀ (ι : Type) [DecidableEq ι] (z : ι → ℝ) (U S R : Finset ι) (c : ℝ),
  Sites K d B c z U S R →
    let x := menu (ht K) (d/4) S z
    ∃ p q : Plan ι, Feasible K U z x p ∧ Feasible K U z x q ∧
      η*target K ≤ |value U (Kernel.matrix (ht K) x) p - value U (Kernel.matrix (ht K) x) q|

theorem fractional_spread {d B : ℝ} (hd : 0 < d) (hd' : d ≤ 1/1000) (hb : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ K : ℕ in atTop, Spread K d B η := by
  let a := d/4
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/1000 := by unfold a; linarith
  have hw := Kernel.width_pos ha ha'
  obtain ⟨c,ε,hc,hε,hshield⟩ := Shield.real_shield (Kernel.gain_pos ha ha' hb) (Kernel.op_pos hb)
  have hm := allowance_pos hb
  have hn := num_pos hb
  refine ⟨(allowance B/8/4)^2 * (ε*num B),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,ht_tend.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp ht_tend).eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_log_atTop.comp ht_tend).eventually (eventually_ge_atTop (1/Kernel.width a)),
    Band.good_eventually,few_obs hb hc] with K hK hT hL hl hg hf
  intro ι _ z U S R e h
  let x := menu (ht K) a S z
  have ht' := ht_gt hK
  have hh : 1/log (ht K) ≤ Kernel.width a := by
    rw [div_le_iff₀ (log_pos ht'),mul_comm]
    exact (div_le_iff₀ hw).mp hl
  obtain ⟨p,hp,b,D,hsub,hcnt,hact⟩ := fractional h hd hd' hb hK hL hg
  have hu := hsub.trans h.moving
  have hz (i : ι) (hi : i ∈ D) := Set.Ico_subset_Icc_self (h.domain i (hu hi))
  obtain ⟨n,⟨g⟩⟩ := group_exists ht' hw (Kernel.width_le a) hb hz (h.localCount.mono hu) hcnt
  have hx := Kernel.align_menu h hd hd' hK hL hh hsub
  have hctl := menu_controlled h hd hd' hK hL
  obtain ⟨q,hq,hval⟩ := wide_values ha ha' hb hε hK hT hshield g hu hx hctl (hf n g.count) hp hact
  exact ⟨q,p,hq,hp,hval⟩

end MBR
end
