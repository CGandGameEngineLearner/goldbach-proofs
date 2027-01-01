import CentralSum135
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {L U : Subgroup (GLPoints m ℂ)} {s : Finset (Weight r)}
  (hs : ∀ x, x ∈ s ↔ Positive D.target U x)
variable {v₀ : Ramanujan.Place F} {C : PinnedAction D} {p : PlaceLift v₀}
    {S : StandardLevi (G.group.localPoints v₀) r} (K : DualLeviAt C p S)

  (hn : NormalIn U (leviGroup K))

include hs hn in
theorem sum_annihilates (x : Weight r) (hx : x ∈ s) :
    rootDot D (∑ a ∈ s, a) x = 0 := by
  obtain ⟨u,hu⟩ := (hs x).mp hx
  have c := (sum_central hs K hn _ (hn.1 (hu.2.2.2.1 1))).eq
  have h := hu.2.2.2.2.2.2 (coEval (dualDot D (∑ z ∈ s, z)) rotation) 1
  unfold sumElement at c
  rw [c,mul_inv_cancel_right,eval_pair,dualDot_pairing,mul_one] at h
  obtain ⟨f,hf⟩ := hu.2.2.2.2.2.1
  apply rotation_injective
  apply Units.ext
  dsimp only
  rw [zpow_zero,Units.val_one,← hf 1,h]
  exact (hf _).symm

include hn in
theorem radical_no_root (hc : ZClosed U) (hu : AllUnipotent U) (x : Weight r) :
    ¬ Positive D.target U x := by
  intro hx
  have le := hn.1.trans (levi_le K)
  have sub : {a | Positive D.target U a} ⊆ rootWeights D := by
    rintro z ⟨u,h⟩
    exact ⟨u,root_enlarge le h⟩
  let s := ((finite_rootWeights D).subset sub).toFinset
  have ht (a) : a ∈ s ↔ Positive D.target U a := Set.Finite.mem_toFinset _
  have he : s.Nonempty := ⟨x,(ht x).mpr hx⟩
  have e : (∑ a ∈ s, a) ≠ 0 := by
    rw [← Finset.sum_toList]
    exact unipotent_list_nonzero hc le hu D.red s.toList
      (by simpa using he.ne_empty) (fun a ha => (ht a).mp (Finset.mem_toList.mp ha))
  have hp := sum_dot_pos s (fun a ha => sub ((ht a).mp ha)) e
  have hz : dotForm D (∑ a ∈ s, a) (∑ a ∈ s, a) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero (sum_annihilates ht K hn)
  exact hp.ne' hz

#print axioms radical_no_root
