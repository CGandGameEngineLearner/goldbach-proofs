import Conjectures.EdgePublic.FerroTrueOrbitDensity.PathAPI

noncomputable section
namespace FTOD.Patch
open Pack Matrix NormedSpace
open scoped Matrix.Norms.L2Operator Classical

variable {l : ℕ} {H : M l} {T : ℝ} {Z Q R : ℝ → M l}

def bg (H : M l) (T t : ℝ) := exp ((t-T) • H)
def back (H : M l) (T t : ℝ) := exp ((T-t) • H)

theorem bg_deriv (H : M l) (T t : ℝ) :
    HasDerivAt (bg H T) (H * bg H T t) t := by
  have ht := (hasDerivAt_id' t).sub_const T
  unfold bg
  simpa only [Function.comp_def,one_smul] using
    (hasDerivAt_exp_smul_const' H (t-T)).scomp t ht

theorem back_deriv (H : M l) (T t : ℝ) :
    HasDerivAt (back H T) (-(back H T t * H)) t := by
  have ht := (hasDerivAt_id' t).const_sub T
  unfold back
  simpa only [Function.comp_def,neg_smul,one_smul] using
    (hasDerivAt_exp_smul_const H (T-t)).scomp t ht

theorem source (H : M l) (T : ℝ) : Evolution T (fun _ => H) (bg H T) (back H T) := by
  refine ⟨fun t _ => (bg_deriv H T t).continuousAt.continuousWithinAt,
    fun t _ => (back_deriv H T t).continuousAt.continuousWithinAt,
    fun t _ => (bg_deriv H T t).hasDerivWithinAt,
    fun t _ => (back_deriv H T t).hasDerivWithinAt,?_⟩
  intro t _
  rw [bg,back,← Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _),
    ← add_smul,show t-T+(T-t)=0 by ring,zero_smul,exp_zero]

theorem offset {A V P : ℝ → M l} (e : Evolution T A V P) {s : ℝ}
    (hs : s ∈ Set.Icc 0 T) :
    Evolution T A (fun u => V u * P s) (fun u => V s * P u) := by
  refine ⟨e.fc.mul continuousOn_const,continuousOn_const.mul e.bc,?_,?_,?_⟩
  · intro u hu
    rw [← mul_assoc]
    exact (e.fd u hu).mul_const _
  · intro u hu
    simpa only [mul_neg,mul_assoc] using (e.bd u hu).const_mul (V s)
  · intro u hu
    rw [← mul_assoc,mul_assoc (V u), e.inv' s hs,mul_one,e.inv u hu]

def headPath (H : M l) (T : ℝ) (Q : ℝ → M l) (u : ℝ) := back H T u * Q u
def tailPath (H : M l) (T : ℝ) (R : ℝ → M l) (u : ℝ) := R u * bg H T u

theorem Playback.gauge (h : Playback H T Z Q R) :
    Evolution T (fun t => swing (T-t) H (Z t)) (headPath H T Q) (tailPath H T R) := by
  have he := h.1.relative (source H T)
  have ho : (fun t => back H T t * (H + Z t - H) * bg H T t) =
      (fun t => swing (T-t) H (Z t)) := by
    funext t
    rw [add_sub_cancel_left,bg,back,swing,smul_neg,← neg_smul,neg_sub]
  rw [ho] at he
  exact he

theorem Playback.centerPath (h : Playback H T Z Q R) (ht : 0 ≤ T) :
    ∃ F B, Evolution T (fun t => swing (T-t) H (Z t)) F B ∧ F 0 = 1 ∧
      F T = Q T * exp ((-T) • H) := by
  have hz : (0:ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr ht
  have hR : R 0 = 1 := by simpa only [h.2,one_mul] using h.1.inv _ hz
  refine ⟨_,_,offset h.gauge hz,h.gauge.inv _ hz,?_⟩
  simp only [headPath,tailPath,back,bg,sub_self,zero_smul,exp_zero,hR,one_mul,zero_sub]

theorem Playback.cut (h : Playback H T Z Q R) (ht : 0 ≤ T)
    {E : Finset (X l)} (hH : Supported E H)
    (hs : ∀ u ∈ Set.Icc 0 T, Supported E (Q u) ∧ Supported E (R u)) :
    ∃ Y P, Evolution T (fun t => swing (T-t) H (Z t)) Y P ∧ P T = 1 ∧
      ∀ t ∈ Set.Icc 0 T, Supported E (Y t) ∧ Supported E (P t) := by
  have ht' := Set.right_mem_Icc.mpr ht
  have hf (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
      Supported E (headPath H T Q u) ∧ Supported E (tailPath H T R u) :=
    ⟨((hH.scale _).exp).mul (hs _ hu).1, (hs _ hu).2.mul (hH.scale _).exp⟩
  refine ⟨_,_,offset h.gauge ht',h.gauge.inv _ ht',fun t hx =>
    ⟨(hf t hx).1.mul (hf T ht').2,(hf T ht').1.mul (hf t hx).2⟩⟩

theorem full_heat {β : ℝ} (hb : 0 < β) (ht : T ≤ 1/2) {U : M l}
    (hu : Lee.Heat U) :
    Lee.ScaledHeat (U * exp ((-T) • ham (β/2) Finset.univ) *
      exp ((1/2:ℝ) • spinH l β)) := by
  have h : spinH l β = ham (β/2) Finset.univ := rfl
  rw [h,mul_assoc,← Matrix.exp_add_of_commute _ _
    (((Commute.refl _).smul_left _).smul_right _),← add_smul]
  exact (hu.mul (ham_step (by linarith : 0 ≤ -T + 1/2) (half_pos hb).le _).heat).scaled

end FTOD.Patch
