import Conjectures.EdgePublic.FerroTrueOrbitDensity.PathAppend

noncomputable section
namespace FTOD.Patch
open Finset NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {g : ℝ} {D : Finset (X l)}

/-- The rightmost exponential acts first. At a switch the new value is
taken immediately, as required by the right derivatives in the evolution. -/
def drive : Plan l → ℝ → M l
  | [] => fun _ => 0
  | a::p => fun t => if t < duration p then drive p t else a.2

theorem duration_cons (a : ℝ × M l) (p : Plan l) :
    duration (a::p) = a.1 + duration p := by simp [duration]

theorem run_cons (H : M l) (a : ℝ × M l) (p : Plan l) :
    run H (a::p) = exp (a.1 • (H+a.2)) * run H p := by simp [run]

theorem Legal.duration_nonneg {p : Plan l} (h : Legal g D p) : 0 ≤ duration p := by
  induction p with
  | nil => simp [duration]
  | cons a p ih =>
    rw [duration_cons]
    exact add_nonneg (h a List.mem_cons_self).1 (ih fun _ h' => h _ (List.mem_cons_of_mem _ h'))

theorem drive_legal : LegalDrive (@drive l) := by
  intro g D p h
  induction p with
  | nil =>
    intro t ht
    rw [show duration ([] : Plan l) = 0 by simp [duration]] at ht
    exact (ht.2.not_ge ht.1).elim
  | cons a p ih =>
    intro t ht
    simp only [drive]
    split
    · rename_i h'
      exact ih (fun _ he => h _ (List.mem_cons_of_mem _ he)) t ⟨ht.1,h'⟩
    · exact (h a List.mem_cons_self).2

theorem drive_play : PlayDrive (@drive l) := by
  intro g D p hp H E hd hH
  induction p with
  | nil =>
    rw [show duration ([] : Plan l) = 0 by simp [duration]]
    refine ⟨fun _ => 1,fun _ => 1,Playback.zero _ _,?_,fun _ _ => ?_⟩
    · simp [run]
    · exact ⟨Supported.one _,Supported.one _⟩
  | cons a p ih =>
    have ha := hp a List.mem_cons_self
    have hh : Legal g D p := fun _ hx => hp _ (List.mem_cons_of_mem _ hx)
    obtain ⟨Q,R,hq,he,hr⟩ := ih hh
    have hs := hh.duration_nonneg
    have ht : duration p ≤ duration (a::p) := by
      rw [duration_cons]
      exact le_add_of_nonneg_left ha.1
    refine ⟨_,_,hq.extend (W := a.2) hs ?_ ?_,?_,
      Playback.extend_support hs hr (hH.add (ha.2.support.mono hd))⟩
    · intro t h
      simp only [drive,ite_eq_left h.2]
    · intro t h
      simp only [drive,ite_eq_right (not_lt.mpr h.1)]
    · rw [Playback.end_f ht,duration_cons,add_sub_cancel_right,he,run_cons]

def switches : Plan l → Finset ℝ
  | [] => ∅
  | _::p => insert (duration p) (switches p)

theorem drive_flat (p : Plan l) (s t : ℝ) (h : s ≤ t)
    (hc : ∀ u ∈ switches p, u ≤ s ∨ t < u) :
    drive p t = drive p s := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ht := hc (duration p) (by simp [switches])
    have hs := ih (fun u hu => hc u (by simp [switches,hu]))
    rcases ht with ht | ht
    · simp only [drive,ite_eq_right (not_lt.mpr ht),ite_eq_right (not_lt.mpr (ht.trans h))]
    · simp only [drive,ite_eq_left ht,ite_eq_left (h.trans_lt ht),hs]

end FTOD.Patch
