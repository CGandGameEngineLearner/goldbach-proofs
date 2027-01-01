import Mathlib

namespace PI8CProofPI8Reduction
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]
abbrev Y (X : Type) := Finset (X × Bool)
abbrev F (X : Type) := X → Bool
abbrev Tab (X : Type) := Y X → F X → ℝ
abbrev fits (s : Y X) (h : F X) := ∀ z ∈ s, h z.1 = z.2
abbrev realS (H : Set (F X)) (s : Y X) := ∃ h ∈ H, fits s h
def W (H : Set (F X)) (k : ℕ) (w : Tab X) : Prop :=
  (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
  ∀ s, realS H s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
    ∑ h, if fits s h then w U h else 0

variable {H : Set (F X)} {k : ℕ}
end
end PI8CProofPI8Reduction
namespace PI8CProofPI8Slack
open PI8CProofPI8Reduction Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {H : Set (F X)} {k : ℕ}

def gain (w : Tab X) (s U : Y X) := ∑ g, if fits s g then w U g else 0
lemma gain_nn {w : Tab X} (hw : ∀ U g, 0 ≤ w U g) (s U : Y X) :
    0 ≤ gain w s U := by
  exact sum_nonneg fun g _ => by split <;> simp [hw]

/-- Replace every predictor that fails its own realizable message by
    a consistent one. Such an entry contributed zero to all supersamples. -/
theorem normalize {w : Tab X} (hw : W H k w) :
    ∃ z, W H k z ∧ ∀ s, realS H s → gain z s s = 1 := by
  have sel (s : Y X) : ∃ h : F X, realS H s → fits s h := by
    by_cases hs : realS H s
    · obtain ⟨h,_,hh⟩ := hs
      exact ⟨h,fun _ => hh⟩
    · exact ⟨fun _ => false, fun h => (hs h).elim⟩
  choose a ha using sel
  let f (U : Y X) (g : F X) := if fits U g then g else a U
  let z : Tab X := fun U h => ∑ g, if h = f U g then w U g else 0
  have eval (U : Y X) (P : F X → Prop) [DecidablePred P] :
      (∑ h, if P h then z U h else 0) = ∑ g, if P (f U g) then w U g else 0 := by
    have aux (h : F X) : (if P h then z U h else 0) = ∑ g, if P h then (if h = f U g then w U g else 0) else 0 := by
      by_cases hh : P h <;> simp [z,hh]
    simp only [aux]
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    rw [sum_eq_single (f U g)]
    · simp
    · intro h _ hn
      simp [hn]
    · simp
  refine ⟨z,⟨?_,?_,?_⟩,?_⟩
  · intro U h
    exact sum_nonneg fun g _ => by split <;> simp [hw.1]
  · intro U
    have hh := eval U (fun _ => True)
    simp only [ite_true] at hh
    exact hh.trans (hw.2.1 U)
  · intro s hs
    apply le_trans (hw.2.2 s hs)
    apply sum_le_sum
    intro U hu
    rw [eval U (fits s)]
    apply sum_le_sum
    intro g _
    by_cases hg : fits s g
    · have hf : fits U g := fun x hx => hg x (mem_powerset.mp (mem_filter.mp hu).1 hx)
      have eq : f U g = g := by unfold f; split; rfl; contradiction
      rw [eq]
    · rw [ite_eq_right hg]
      split <;> simp [hw.1]
  · intro s hs
    unfold gain
    rw [eval s (fits s)]
    have hf (g : F X) : fits s (f s g) := by
      unfold f
      split
      · assumption
      · exact ha s hs
    refine Eq.trans ?_ (hw.2.1 s)
    apply sum_congr rfl
    intro g _
    split
    · rfl
    next ne => exact False.elim (ne (hf g))

/-- One extra point makes the empty-message predictor freely prescribable. -/
theorem freeEmpty (ex : ∃ w, W H k w) (g : F X) :
    ∃ v, W H (k+1) v ∧ v ∅ g = 1 := by
  obtain ⟨w, hw⟩ := ex
  obtain ⟨z,hz,self⟩ := normalize hw
  let v : Tab X := fun U h => if U = ∅ then (if h = g then 1 else 0)
    else if U.card = k+1 then z ∅ h else z U h
  have nn : ∀ U h, 0 ≤ v U h := by
    intro U h
    unfold v
    split_ifs <;> simp [hz.1]
  have mass (U : Y X) : ∑ h, v U h = 1 := by
    by_cases e : U = ∅
    · simp [v,e]
    · by_cases c : U.card = k+1 <;> simp [v,e,c,hz.2.1]
  refine ⟨v,⟨nn,mass,?_⟩,by simp [v]⟩
  intro s hs
  let K (n : ℕ) := s.powerset.filter fun U => U.card ≤ n
  have mem (n : ℕ) (U : Y X) : U ∈ K n ↔ U ⊆ s ∧ U.card ≤ n := by simp [K]
  change 1 ≤ ∑ U ∈ K (k+1), gain v s U
  by_cases small : s.card ≤ k
  · have own : gain v s s = 1 := by
      by_cases es : s = ∅
      · subst s
        have fit0 (h : F X) : fits ∅ h := by simp [fits]
        simpa [gain,fit0] using mass ∅
      · have ne : s.card ≠ k+1 := by omega
        simpa [gain,v,es,ne] using self s hs
    exact le_trans own.ge (single_le_sum (f:=gain v s) (fun U _ => gain_nn nn s U)
      ((mem _ _).mpr ⟨Subset.rfl,by omega⟩))
  obtain ⟨t, ht, ct⟩ := exists_subset_card_eq (show k+1 ≤ s.card by omega)
  have nt : t ≠ ∅ := by intro e; simp [e] at ct
  let a (U : Y X) := if U = ∅ then t else U
  have sub (U : Y X) (hu : U ∈ K k) : a U ∈ K (k+1) := by
    obtain ⟨hu,cu⟩ := (mem _ _).mp hu
    apply (mem _ _).mpr
    unfold a
    split
    · exact ⟨ht,ct.le⟩
    · exact ⟨hu,by omega⟩
  have inj : Set.InjOn a (K k : Set (Y X)) := by
    intro U hu V hv eq
    have u := ((mem _ _).mp hu).2
    have v' := ((mem _ _).mp hv).2
    unfold a at eq
    have tu : t ≠ U := by intro e; rw [← e] at u; omega
    have tv : t ≠ V := by intro e; rw [← e] at v'; omega
    split_ifs at eq <;> grind
  have same (U : Y X) (hu : U ∈ K k) : gain v s (a U) = gain z s U := by
    by_cases e : U = ∅
    · simp [gain,a,v,e,nt,ct]
    · have ne : U.card ≠ k+1 := Nat.ne_of_lt (Nat.lt_succ_of_le ((mem _ _).mp hu).2)
      simp [gain,a,v,e,ne]
  calc
    (1:ℝ) ≤ ∑ U ∈ K k, gain z s U := hz.2.2 s hs
    _ = ∑ V ∈ (K k).image a, gain v s V := by
      rw [sum_image inj]
      exact sum_congr rfl fun U hu => (same U hu).symm
    _ ≤ ∑ V ∈ K (k+1), gain v s V :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr sub) (fun V _ _ => gain_nn nn s V)

end
end PI8CProofPI8Slack

set_option maxHeartbeats 1900000 in
theorem Conjectures.SampleCompression.FreeEmptyMessage : (by
  classical
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (k : ℕ),
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let W := fun (k : ℕ) (w : Y → F → ℝ) =>
      (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
        ∑ h, if fit s h then w U h else 0
    (∃ w, W k w) → ∀ g : F, ∃ v, W (k+1) v ∧ v ∅ g = 1) := by
  classical
  intro X ix H k
  exact PI8CProofPI8Slack.freeEmpty (H:=H) (k:=k)
