import Conjectures.EdgePublic.FerroTwoRootClustering.Links
import Conjectures.EdgePublic.FerroTwoRootClustering.WardSame

noncomputable section
namespace FTOD.Two

open Filter Finset Root
open scoped Topology Classical

variable {β m : ℝ}

def connection (β : ℝ) (z : Z) (l : ℕ) :=
  av l β (fun σ => if ∃ j : ℕ, (σ^j) 0 = md l z then 1 else 0)

private lemma md_nz {z : Z} (hz : z ≠ 0) : ∀ᶠ l in atTop, md l z ≠ 0 := by
  have h0 (l : ℕ) : md l 0 = 0 := by funext i; simp [md,FSM.md]
  simpa only [h0] using md_ne_eventually hz

private lemma bond_equiv (hb : 0 < β) {z : Z} (hz : z ≠ 0) :
    ∀ᶠ l in atTop, bond l β 0 (md l z) = 1/2 + (3/2)*connection β z l := by
  filter_upwards [md_nz hz] with l hl
  exact bond_same l hb _ hl

lemma select_number {n : ℕ} (hn : 0 < n) {p : ℕ → Prop}
    (h : ∀ᶠ r in atTop, p r) : ∃ r : ℕ, p r ∧ n ∣ r+3 := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp h
  have hd := Nat.le_mul_of_pos_left (r+3) hn
  refine ⟨n*(r+3)-3, hr _ (by omega),?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact dvd_mul_right _ _

lemma connection_limit (hb : 0 < β) (hL : Links β m) (z : Z) :
    ∃ p, Tendsto (connection β z) atTop (𝓝 p) := by
  by_cases hz : z = 0
  · refine ⟨1, tendsto_const_nhds.congr fun l => ?_⟩
    have hh : md l z = 0 := by subst z; funext i; simp [md,FSM.md]
    have he (σ : Equiv.Perm (X l)) : ∃ j : ℕ, (σ^j) 0 = md l z :=
      ⟨0,by rw [pow_zero,Equiv.Perm.one_apply,hh]⟩
    simp only [connection,he,ite_true,av_one _ hb]
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨t,_,_,h⟩ := hL (ε/2) (half_pos he)
  obtain ⟨n,hn,_,h'⟩ := h z hz
  obtain ⟨r,hr,hd⟩ := select_number hn h'
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hr hd).and (bond_equiv hb hz))
  refine ⟨N, fun a ha b hb' => ?_⟩
  obtain ⟨hu,heu⟩ := hN a ha
  obtain ⟨hv,hev⟩ := hN b hb'
  rw [heu] at hu
  rw [hev] at hv
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
    (abs_le.mp hv).1,(abs_le.mp hv).2,he]

lemma bond_limit (hb : 0 < β) {z : Z} (hz : z ≠ 0)
    {p : ℝ} (hp : Tendsto (connection β z) atTop (𝓝 p)) :
    Tendsto (fun l => bond l β 0 (md l z)) atTop (𝓝 (1/2 + (3/2)*p)) := by
  apply ((hp.const_mul (3/2)).const_add (1/2)).congr'
  filter_upwards [bond_equiv hb hz] with l hl
  exact hl.symm

lemma md_distinct (S : Finset Z) :
    ∀ᶠ r in atTop, Set.InjOn (md r) (S : Set Z) := by
  have hi : ∀ᶠ r in atTop, ∀ z ∈ S, ∀ w ∈ S, md r z = md r w → z = w := by
    refine S.eventually_all.mpr fun z _ => S.eventually_all.mpr fun w _ => ?_
    by_cases h : z = w
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [md_ne_eventually h] with r hr he
    exact (hr he).elim
  exact hi.mono fun _ h _ hz _ hw => h _ hz _ hw

end FTOD.Two
