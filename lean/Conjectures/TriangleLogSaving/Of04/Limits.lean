import Conjectures.TriangleLogSaving.Of04.Masks
import Conjectures.TriangleLogSaving.Of04.Counter
import Conjectures.TriangleLogSaving.Of04.Verify

namespace OF04
open Finset OA07Frame OF02Frame OF05
open scoped Classical
noncomputable section

lemma must_pass {t : Bool} {c d : Edge} (hc : c ∈ candidates t) (hd : d ∈ candidates t)
    (hne : pairSet c ≠ pairSet d) (hw : works t {pairSet c,pairSet d})
    (p : Pattern) (hp : p ∈ patterns) (hr : risk t (apart c d) p c = true)
    (hm : miss t p d = true) : False := by
  obtain ⟨e,he,her⟩ := choose_er hp
  have bad := (works_iff (one hc) (one hd) hne).mp hw e he
  obtain ⟨b,hs,hcov⟩ := getBook t hp
  have soft {u : Edge} (hu : u ∈ candidates t) (m : miss t p u = true)
      (hf : flat p u ≠ true) : u ∈ b.soft := by
    have h := List.all_eq_true.mp hcov u hu
    simpa [m,hf] using h
  obtain ⟨hall,hsoft⟩ := Bool.and_eq_true_iff.mp hs
  have deny (z : ℕ) (hz : z ∈ b.masses)
      (h1 : flat p c = true ∨ fits z c = true) (h2 : flat p d = true ∨ fits z d = true) :
      False := by
    obtain ⟨w,v,hw',hv,hn,hrow,hfit⟩ := from_mass hp (List.all_eq_true.mp hall z hz)
    exact bad w v hw' hv hn (erase_ok he her hrow) (hfit _ (basic hc) h1) (hfit _ (basic hd) h2)
  by_cases h1 : flat p c = true
  · by_cases h2 : flat p d = true
    · obtain ⟨w,v,hw',hv,hn,hrow,hc',hd'⟩ := both_flat t hp (basic hc) (basic hd) h1 h2
      exact bad w v hw' hv hn (erase_ok he her hrow) hc' hd'
    obtain ⟨z,hz,hfit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hsoft d (soft hd hm h2))).1
    exact deny z hz (.inl h1) (.inr hfit)
  unfold risk at hr
  split at hr
  · contradiction
  rename_i hsep
  obtain ⟨hmc,hsp⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨hsolo,hpair⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hsoft c (soft hc hmc h1))
  by_cases h2 : flat p d = true
  · obtain ⟨z,hz,hfit⟩ := List.any_eq_true.mp hsolo
    exact deny z hz (.inr hfit) (.inl h2)
  have hh := List.all_eq_true.mp hpair d (soft hd hm h2)
  rw [Bool.not_eq_true'] at hsp
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hh
  rcases hh with (ha | ⟨ha,_⟩) | ⟨z,hz,hf,hg⟩
  · exact hsep ha
  · simp [ha] at hsp
  · exact deny z hz (.inr hf) (.inr hg)

lemma necessary {t : Bool} {c d : Edge} (hc : c ∈ candidates t) (hd : d ∈ candidates t)
    (hne : pairSet c ≠ pairSet d) (hw : works t {pairSet c,pairSet d}) :
    test t (apart c d) c d = true := by
  refine test_iff.mpr ⟨must_pass hc hd hne hw,?_⟩
  have hab : apart c d = apart d c := Bool.eq_iff_iff.mpr (by rw [sep_iff,sep_iff,disjoint_comm])
  rw [hab]
  exact must_pass hd hc hne.symm (by rwa [pair_comm])

end
end OF04
