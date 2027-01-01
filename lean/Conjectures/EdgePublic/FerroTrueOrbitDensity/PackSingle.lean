import Conjectures.EdgePublic.FerroTrueOrbitDensity.PatchSchedule

noncomputable section
namespace FTOD.Pack.Evolution
open Set
open scoped Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]
  {T K : ℝ} {A L F B V P : ℝ → Mat n}

theorem transition (e : Evolution T A F B)
    (ha : ∀ t ∈ Ico 0 T, ‖A t‖ ≤ K)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖F t * B s‖ ≤ Real.exp (K*(t-s)) ∧ ‖F s * B t‖ ≤ Real.exp (K*(t-s)) := by
  have hsub := Icc_subset_Icc hs ht
  have he : ∀ r ∈ Ico s t, r ∈ Ico (0:ℝ) T := fun _ h => ⟨hs.trans h.1,h.2.trans_le ht⟩
  have h1 : ‖F s * B s‖ ≤ (1:ℝ) := by
    rw [e.inv s ⟨hs,hst.trans ht⟩]
    cases isEmpty_or_nonempty n with
    | inl h => rw [show (1:Mat n) = 0 from Subsingleton.elim _ _,norm_zero]; exact zero_le_one
    | inr h => rw [norm_one]
  constructor
  · have hh := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun r => F r * B s) (ε:=0) (K:=K)
      ((e.fc.mono hsub).mul continuousOn_const) (fun r h => (e.fd r (he r h)).mul_const (B s))
      h1 (fun r h => by
        rw [mul_assoc,add_zero]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (ha _ (he r h)) (norm_nonneg _)))
      t (right_mem_Icc.mpr hst)
    rwa [gronwallBound_ε0,one_mul] at hh
  · have hh := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun r => F s * B r) (ε:=0) (K:=K)
      (continuousOn_const.mul (e.bc.mono hsub)) (fun r h => (e.bd r (he r h)).const_mul (F s))
      h1 (fun r h => by
        rw [mul_neg,norm_neg,← mul_assoc,add_zero]
        exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (ha _ (he r h))
          (norm_nonneg _)).trans_eq (mul_comm _ _)))
      t (right_mem_Icc.mpr hst)
    rwa [gronwallBound_ε0,one_mul] at hh

theorem near_one (e : Evolution T A F B) (ht : 0 ≤ T)
    (ha : ∀ t ∈ Ico 0 T, ‖A t‖ ≤ K) (hk : 0 < K) (hs : K*T ≤ 1/2) :
    ‖F T * B 0 - 1‖ ≤ 1 := by
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun t => F t * B 0 - 1)
    (f' := fun t => A t * F t * B 0) (δ:=0) (ε:=K) (K:=K)
    ((e.fc.mul continuousOn_const).sub continuousOn_const)
    (fun t h => ((e.fd _ h).mul_const _).sub_const (1:Mat n))
    (by rw [e.inv 0 (left_mem_Icc.mpr ht),sub_self,norm_zero])
    (fun t h => by
      have hi : ‖F t * B 0‖ ≤ ‖F t * B 0 - 1‖ + 1 := by
        have hn := norm_add_le (F t * B 0 - 1) 1
        rw [sub_add_cancel] at hn
        cases isEmpty_or_nonempty n with
        | inl _ => simp only [Subsingleton.elim (F t*B 0) (0:Mat n),norm_zero]
                   exact add_nonneg (norm_nonneg _) zero_le_one
        | inr _ => simpa only [norm_one] using hn
      rw [mul_assoc]
      exact (norm_mul_le _ _).trans ((mul_le_mul (ha _ h) hi (norm_nonneg _) hk.le).trans_eq
        (by ring)))
    T (right_mem_Icc.mpr ht)
  simp only [gronwallBound_of_K_ne_0 hk.ne',sub_zero,zero_mul,zero_add,div_self hk.ne',one_mul] at hh
  have he := Real.exp_bound_div_one_sub_of_interval (mul_nonneg hk.le ht) (by linarith)
  have hf : 1/(1-K*T) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith only [hh,he,hf]

theorem terminal (e : Evolution T L V P) (ht : 0 ≤ T)
    (hp : P T = 1) : V T = 1 := by
  simpa only [hp,mul_one] using e.inv T (right_mem_Icc.mpr ht)

theorem single_error (e : Evolution T A F B) (c : Evolution T L V P)
    (ht : 0 ≤ T) (ht' : T ≤ 1) (hf : F 0 = 1) (hp : P T = 1)
    (ha : ∀ t ∈ Ico 0 T, ‖A t‖ ≤ K) (hl : ∀ t ∈ Ico 0 T, ‖L t‖ ≤ K)
    (hk : 0 < K) (hs : K*T ≤ 1/2) {κ : ℝ} (hκ : 0 ≤ κ)
    (herr : ∀ t ∈ Ico 0 T, ‖A t - L t‖ ≤ κ/2) :
    ‖P 0 - 1‖ ≤ 1 ∧ ‖(P 0 - 1) - (F T - 1)‖ ≤ κ := by
  have hv := c.terminal ht hp
  have hb : B 0 = 1 := by simpa only [hf,one_mul] using e.inv 0 (left_mem_Icc.mpr ht)
  refine ⟨by simpa only [hv,one_mul] using c.near_one ht hl hk hs,?_⟩
  have hD (t : ℝ) (h : t ∈ Ico 0 T) :
      ‖P t * (A t - L t) * F t‖ ≤ κ := by
    have hu := (e.transition ha le_rfl h.1 h.2.le).1
    have hw := (c.transition hl h.1 h.2.le le_rfl).1
    rw [hb,mul_one,sub_zero] at hu
    rw [hv,one_mul] at hw
    have hz : Real.exp (K*T) ≤ 2 := by
      refine (Real.exp_bound_div_one_sub_of_interval (mul_nonneg hk.le ht)
        (by linarith only [hs])).trans ?_
      exact (div_le_iff₀ (by linarith only [hs])).mpr (by linarith only [hs])
    calc
      _ ≤ ‖P t‖ * ‖A t - L t‖ * ‖F t‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖P t‖ * ‖F t‖ * ‖A t - L t‖ := mul_right_comm _ _ _
      _ ≤ (Real.exp (K*(T-t))*Real.exp (K*t)) * (κ/2) :=
        mul_le_mul (mul_le_mul hw hu (norm_nonneg _) (Real.exp_pos _).le)
          (herr _ h) (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← Real.exp_add,show K*(T-t)+K*t=K*T by ring]
        linarith only [mul_le_mul_of_nonneg_right hz hκ]
  have hd (t : ℝ) (h : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun s => P s * F s - P 0)
        (P t * (A t - L t) * F t) (Ici t) t := by
    have hh := ((c.bd t h).mul (e.fd t h)).sub_const (P 0)
    rw [mul_sub,sub_mul,← neg_add_eq_sub]
    simpa only [Pi.mul_apply,mul_assoc,neg_mul] using hh
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le
    (f:= fun r => P r * F r - P 0) (δ:=0) (ε:=κ) (K:=0) ((c.bc.mul e.fc).sub continuousOn_const) hd
    (by rw [hf,mul_one,sub_self,norm_zero]) (fun t h => by simpa using hD t h)
    T (right_mem_Icc.mpr ht)
  simp only [gronwallBound_K0,hp,one_mul,sub_zero,zero_add] at hh
  rw [sub_sub_sub_cancel_right,norm_sub_rev]
  exact hh.trans (mul_le_of_le_one_right hκ ht')

end FTOD.Pack.Evolution

noncomputable section
namespace FTOD.Patch
open Pack Finset
open scoped Classical Matrix.Norms.L2Operator

variable {l N : ℕ} {g T κ : ℝ}
  {J : Type} {Z : J → ℝ → M l} {D : Finset (X l)} {E : J → Finset (X l)}
  {F B V P : ℝ → M l}

theorem single_cut (i : J) (ht : 0 ≤ T) (ht' : T ≤ 1) (hs : short g T)
    (hb : 4 * (Real.exp 2 * 4) * T ≤ 1)
    (hz : ∀ t ∈ Set.Ico 0 T, Kick g D (Z i t))
    (he : halo D N ⊆ E i) (hk : 0 ≤ κ) (hc : toll N ≤ κ/2)
    (a : Evolution T (exactGen g T Z i) F B) (b : Evolution T (cutGen g T Z E i) V P)
    (hf : F 0 = 1) (hp : P T = 1) :
    ‖P 0 - 1‖ ≤ 1 ∧ ‖(P 0 - 1) - (F T - 1)‖ ≤ κ := by
  refine a.single_error b ht ht' hf hp (K:=Real.exp 2 * 4)
    (fun t h => (hz t h).bound (hs.tail h) _)
    (fun t h => (hz t h).bound (hs.tail h) _) (by positivity) (by linarith only [hb]) hk ?_
  intro t h
  exact ((hz _ h).cut (att_id l) (hs.tail h) he).trans hc

end FTOD.Patch
