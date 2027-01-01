import Mathlib
import Conjectures.Oeis.KimberlingDigitApproximation.Sampling

/-! A shadow of a finite-dimensional digit system may have unbounded errors.
Work with the exact system modulo an error space, and then lift just one vector
to the better-behaved sequence before taking a scaling limit. -/
namespace DigitRank
noncomputable section
open Filter Topology

variable {k : ℕ} {R a C : ℝ} {u v : Seq} {z : ℂ}

def Shadow (k : ℕ) (R : ℝ) (u : Seq) : Prop :=
  ∃ v, Regular k v ∧ small k R (u - v)

theorem Mode.near_translates (h : Mode k u z a C) (hz : R ≤ ‖z‖)
    {V : Submodule ℂ Seq} [FiniteDimensional ℂ V] (hv : Stable k V)
    (hw : v ∈ V) (he : small k R (v-u)) : Translates h.profile := by
  refine ⟨1,V,one_pos,inferInstance,?_⟩
  intro y hy hy'
  have ht (x : ℝ) : Tendsto (view k z v x) atTop (𝓝 (h.profile x)) := by
    have hf := (h.vanishing hz he x).add (h.tendsto x)
    rw [zero_add] at hf
    refine hf.congr fun j => ?_
    simp [view,sub_div]
  apply V.isClosed_of_finiteDimensional.mem_of_tendsto
    (f := fun j : ℕ => fun n : ℕ => view k z v (n+y) j) (b := atTop)
    (tendsto_pi_nhds.mpr fun n => ht (n+y))
  refine Eventually.of_forall fun j => ?_
  have hk : 0 < k := by have := h.base; omega
  have hc : blockIndex k j y < k^j := by
    unfold blockIndex
    rw [Nat.floor_lt (by positivity)]
    push_cast
    exact mul_lt_of_lt_one_right (by positivity) hy'
  have eq (n : ℕ) : blockIndex k j (n+y) = k^j*n + blockIndex k j y := by
    unfold blockIndex
    rw [mul_add, add_comm, ← Nat.cast_pow, ← Nat.cast_mul, Nat.floor_add_natCast
      (by positivity), add_comm]
  simp only [view, eq, div_eq_inv_mul]
  exact V.smul_mem (z^j)⁻¹ (hv.block hk hw hc)

theorem small.neg (h : small k R u) : small k R (-u) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem Shadow.reflect (hk : 2 ≤ k) (hr : 1 < R)
    (hu : u ∈ admissible k hr) (hp : Shadow k R u) : small k R u := by
  obtain ⟨w,⟨V,hV,hS,hw⟩,he⟩ := hp
  let E := below k hr
  let A := admissible k hr
  let W := V ⊓ (A ⊔ E)
  have hT : ∀ x ∈ W, dilate k x ∈ W := by
    intro x hx
    refine ⟨by simpa [dilate] using hS x hx.1 0 (by omega),?_⟩
    obtain ⟨v,hv,e,hd,rfl⟩ := Submodule.mem_sup.mp hx.2
    rw [map_add]
    exact Submodule.add_mem_sup
      (show dilate k v ∈ A from ⟨hv.1.dilate k,residual_dilate hr hv.1 hv.2⟩)
      (show dilate k e ∈ E from small.shift hd)
  have hw' : w ∈ W := ⟨hw,Submodule.mem_sup.mpr
    ⟨u,hu,-(u-w),he.neg,by abel⟩⟩
  by_contra hn
  have wn : ¬ small k R w := fun H => hn (by simpa using he.add H)
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (show W ≤ V from inf_le_left)
  let T : Module.End ℂ W := (dilate k).restrict (fun {x} h => hT _ h)
  let B := E.comap W.subtype
  have ht : B ≤ B.comap T := fun x hx => small.shift (show small k R (x:Seq) from hx)
  obtain ⟨x,z,hx,hz⟩ := quotient_mode T B ht ⟨⟨w,hw'⟩,wn⟩
  change ¬ small k R (x:Seq) at hx
  change small k R (dilate k x - z • (x:Seq)) at hz
  obtain ⟨v,hv,e,hd,hve⟩ := Submodule.mem_sup.mp x.property.2
  have hd' : small k R ((x:Seq) - v) := by rw [← hve,add_sub_cancel_left]; exact hd
  have hn' : ¬ small k R v := fun H => hx (by simpa using hd'.add H)
  have hm : small k R (dilate k v - z • v) := by
    have H : small k R (dilate k ((x:Seq) - v) - z • ((x:Seq) - v)) := hd'.shift.sub (hd'.smul _)
    rw [map_sub, smul_sub] at H
    convert hz.sub H using 1
    abel
  obtain ⟨b,D,hz',hb,H⟩ := mode_of_step hk hv.1 hn' hm
  have sh : Shape H.profile :=
    ⟨H.continuous_profile hv.1, H.near_translates hz' hS x.property.1 hd',
      H.harmonic hz' hv.2⟩
  obtain ⟨G,hG,hg,h₂,h₃⟩ :=
    sh.select (H.nontrivial hb hn') H.real_base H.large H.scale_profile
  exact hG.impossible hg (continuous_character hG.cont hg h₂ h₃)

end
end DigitRank

/-! The critical exponent in a growth estimate is intrinsic.
Geometric boxes are a convenient way of measuring it in any base. -/
namespace DigitRank
noncomputable section

def Lower (s : ℝ) (u : Seq) : Prop :=
  ∃ t C : ℝ, 0 ≤ t ∧ t < s ∧ 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖u n‖ ≤ C * (n:ℝ)^t

variable {k l : ℕ} {s t C R S : ℝ} {u v : Seq}

theorem small.mono (h : small k R u) (hrs : R ≤ S) : small k S u := by
  obtain ⟨a,D,ha,hb,hd,he⟩ := h
  exact ⟨a,D,ha,hb.trans_le hrs,hd,he⟩

theorem Lower.mono (h : Lower s u) (hst : s ≤ t) : Lower t u := by
  obtain ⟨a,D,ha,hb,hd,he⟩ := h
  exact ⟨a,D,ha,hb.trans_le hst,hd,he⟩

theorem rpow_power (k n : ℕ) (s : ℝ) :
    ((k:ℝ)^s)^n = ((↑(k^n:ℕ):ℝ))^s := by
  rw [Nat.cast_pow,← Real.rpow_natCast ((k:ℝ)^s),← Real.rpow_mul (by positivity),
    mul_comm, Real.rpow_mul (by positivity),Real.rpow_natCast]

theorem Lower.small (hk : 2 ≤ k) (h : Lower s u) : small k ((k:ℝ)^s) u := by
  obtain ⟨t,C,ht,hts,hC,hb⟩ := h
  have hkr : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have ha := Real.one_le_rpow hkr.le ht
  refine ⟨(k:ℝ)^t,C + ‖u 0‖,ha,Real.rpow_lt_rpow_of_exponent_lt hkr hts,by positivity,?_⟩
  intro j n hn
  rcases Nat.eq_zero_or_pos n with rfl|hn'
  · exact (le_add_of_nonneg_left hC).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha))
  rw [rpow_power]
  exact (hb n hn').trans (mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) ht) (by positivity) (by positivity))

theorem small.lower (hk : 2 ≤ k) (h : small k ((k:ℝ)^s) u) : Lower s u := by
  obtain ⟨a,C,ha,hlt,hC,hb⟩ := h
  have hk' : 1 < k := by omega
  have hkr : (1:ℝ) < k := by exact_mod_cast hk'
  have hp := zero_lt_one.trans hkr
  have hpos := zero_lt_one.trans_le ha
  have ht := Real.logb_nonneg hkr ha
  refine ⟨Real.logb k a,C*a,ht,(Real.logb_lt_iff_lt_rpow hkr hpos).mpr hlt,by positivity,?_⟩
  intro n hn
  let j := Nat.log k n
  refine (hb (j+1) n (Nat.lt_pow_succ_log_self hk' n).le).trans ?_
  rw [pow_succ',←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have eq := rpow_power k j (Real.logb k a)
  rw [Real.rpow_logb hp hkr.ne' hpos] at eq
  rw [eq]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_log_le_self k hn.ne') ht

theorem Lower.of_bounded (hs : 0 < s) (h : u ∈ uniform) : Lower s u := by
  obtain ⟨C,h⟩ := h
  exact ⟨0,C,le_rfl,hs,(norm_nonneg _).trans (h 0),fun n _ => by simpa using h n⟩

theorem Lower.add (hu : Lower s u) (hv : Lower s v) : Lower s (u+v) :=
  ((hu.small (le_refl 2)).add (hv.small (le_refl 2))).lower (le_refl 2)

theorem Lower.sub (hu : Lower s u) (hv : Lower s v) : Lower s (u-v) :=
  ((hu.small (le_refl 2)).sub (hv.small (le_refl 2))).lower (le_refl 2)

theorem Lower.smul (hu : Lower s u) (z : ℂ) : Lower s (z • u) :=
  ((hu.small (le_refl 2)).smul z).lower (le_refl 2)

theorem Lower.cancel {z : ℂ} (hu : Lower s (z • u)) (hz : z ≠ 0) : Lower s u :=
  ((hu.small (le_refl 2)).cancel hz).lower (le_refl 2)

end
end DigitRank

/-! Approximation below a prescribed real power. The approximant need
not have bounded variation, a finite alphabet, or real values. -/
namespace DigitRank
noncomputable section

def Fit (k : ℕ) (s : ℝ) (u : Seq) : Prop := ∃ v, Regular k v ∧ Lower s (u - v)

variable {k : ℕ} {s t : ℝ} {u v : Seq}

theorem Fit.tolerate (h : Fit k s v) (he : Lower s (u - v)) : Fit k s u := by
  obtain ⟨w,hw,hv⟩ := h
  exact ⟨w,hw,by simpa only [sub_add_sub_cancel] using he.add hv⟩

theorem Fit.smul (h : Fit k s u) (z : ℂ) : Fit k s (z • u) := by
  obtain ⟨w,hw,hu⟩ := h
  exact ⟨z • w,hw.smul z,by rw [← smul_sub]; exact hu.smul z⟩

theorem Fit.add (h : Fit k s u) (g : Fit k s v) : Fit k s (u + v) := by
  obtain ⟨w,hw,hu⟩ := h
  obtain ⟨z,hz,hv⟩ := g
  exact ⟨w+z,hw.add hz,by simpa only [sub_add_sub_comm] using hu.add hv⟩

theorem Fit.mono (h : Fit k s u) (hst : s ≤ t) : Fit k t u := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw,he.mono hst⟩

theorem Regular.fit (h : Regular k u) (hs : 0 < s) : Fit k s u :=
  ⟨u,h,Lower.of_bounded hs (by simp)⟩

theorem Lower.fit (h : Lower s u) (k : ℕ) : Fit k s u :=
  ⟨0,by simpa using! Regular.affine k 0 0,by simpa using h⟩

theorem Fit.cancel {z : ℂ} (hu : Fit k s (z • u)) (hz : z ≠ 0) : Fit k s u := by
  simpa only [inv_smul_smul₀ hz] using hu.smul z⁻¹

theorem Fit.reflect (h : Fit k s u) (hk : 2 ≤ k) (hs : 0 < s)
    (hl : localBound u) (hr : Lower s (residual u)) : Lower s u := by
  have hkr : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  obtain ⟨w,hw,he⟩ := h
  exact small.lower hk (Shadow.reflect hk (Real.one_lt_rpow hkr hs) ⟨hl,hr.small hk⟩
    ⟨w,hw,he.small hk⟩)

theorem Lower.sample (h : Lower s v) {L : ℕ} {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ n : ℕ, 0 < n → ∃ i : ℕ, i ≤ L*n ∧ ‖u n‖ ≤ ‖v i‖ + D) : Lower s u := by
  obtain ⟨a,C,ha,ha',hc,g⟩ := h.small (le_refl 2)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt L (show (1:ℕ) < 2 by decide)
  have hp := zero_le_one.trans ha
  apply small.lower (le_refl 2)
  refine ⟨a,C*a^j+D+‖u 0‖,ha,ha',by positivity,fun m n hn => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hpos
  · exact (le_add_of_nonneg_left (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha))
  obtain ⟨i,hi,hv⟩ := hb n hpos
  have hl : i ≤ 2^(j+m) := hi.trans (by rw [pow_add]; gcongr)
  have hh := g _ i hl
  rw [pow_add,← mul_assoc] at hh
  rw [add_mul,add_mul]
  exact hv.trans (le_add_of_le_of_nonneg
    (add_le_add hh (le_mul_of_one_le_right hd (one_le_pow₀ ha))) (by positivity))

end
end DigitRank

/-! Power losses can be improved down to the error of the approximant.
The resulting transition lies strictly between zero and one. -/
namespace DigitRank
noncomputable section
open Filter Topology

variable {u g : IntSeq} {x : ℕ → ℕ} {D M k : ℕ} {p s t : ℝ}

theorem Tracks.contract (h : Tracks u g x M) (hg : Control g D)
    (hp : AdmissiblePower p) (ht : Lower t (embed u)) :
    Lower (t*p) (residual (embed u)) := by
  obtain ⟨a,C,ha,hlt,hC,hbox⟩ := ht.small (le_refl 2)
  apply small.lower (le_refl 2)
  refine ⟨a^p,_,Real.one_le_rpow ha hp.1.le,?_,?_,h.improve hg hp ha hC hbox⟩
  · rw [Real.rpow_mul (by positivity)]
    exact Real.rpow_lt_rpow (by linarith) hlt hp.1
  · positivity

theorem Tracks.close (h : Tracks u g x M) (hg : Control g D)
    (hk : 2 ≤ k) (hs : 0 < s) (hf : Fit k s (embed u)) : Lower s (embed u) := by
  obtain ⟨p,hp⟩ := exists_power
  have hx (i : ℕ) : Lower (max s (2*p^i)) (embed u) := by
    induction i with
    | zero =>
      rw [pow_zero,mul_one]
      exact ((h.steps.initial hk).lower hk).mono (le_max_right _ _)
    | succ i ih =>
      apply (hf.mono (le_max_left _ _)).reflect hk (hs.trans_le (le_max_left _ _))
        h.steps.localBound
      apply (h.contract hg hp ih).mono
      rw [max_mul_of_nonneg _ _ hp.1.le]
      exact max_le
        ((mul_le_of_le_one_right hs.le hp.2.1.le).trans (le_max_left _ _))
        (by rw [pow_succ,mul_assoc]; exact le_max_right _ _)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.1.le hp.2.1).const_mul 2
  rw [mul_zero] at ht
  obtain ⟨i,hi⟩ := (ht.eventually (gt_mem_nhds hs)).exists
  simpa only [max_eq_left hi.le] using hx i

theorem Tracks.cover_lower (h : Tracks u g x M) (hu : Lower s (embed u)) :
    Lower s (embed g) := by
  refine hu.sample (L:=3) (Nat.cast_nonneg M) fun n _ => ?_
  obtain ⟨i,hi,hv⟩ := h.cover n
  refine ⟨i,hi,?_⟩
  rw [norm_embed,norm_embed]
  exact_mod_cast hv

theorem Control.power (hg : Control g D) (hp : AdmissiblePower p) (ht : p < t) :
    Lower t (embed g) := by
  refine ⟨p,5*D+|(g 0:ℝ)|,hp.1.le,ht,by positivity,?_⟩
  intro n hn
  have h := hg.modulus hp n hn n 0 (by omega) (by omega)
  have he := le_mul_of_one_le_right (abs_nonneg (g 0:ℝ))
    (Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) hp.1.le)
  rw [norm_embed,add_mul]
  linarith [abs_sub_abs_le_abs_sub (g n:ℝ) (g 0:ℝ),Nat.cast_nonneg (α:=ℝ) D]

theorem Control.critical (hg : Control g D) (he : Excursions g) (hd : 0 < D) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ s, Lower s (embed g) ↔ σ < s := by
  have hh : Tracks g g id D := by
    refine ⟨hd,hg.1,by simp,?_,?_⟩
    · intro n d _
      simp only [id_eq,sub_self,abs_zero]
      positivity
    · exact fun i => ⟨i,by omega,by omega⟩
  obtain ⟨e,he',hlo⟩ := hh.visible he (le_refl 2)
  obtain ⟨p,hp⟩ := exists_power
  obtain ⟨v,hv,hv'⟩ := exists_between hp.2.1
  let A : Set ℝ := {s | Lower s (embed g)}
  have mem : v ∈ A := hg.power hp hv
  have ha : A.Nonempty := ⟨v,mem⟩
  have hl : e ∈ lowerBounds A := by
    intro x hx
    exact le_of_not_gt fun h => hlo ((Lower.mono hx h.le).small (le_refl 2))
  have hb : BddBelow A := ⟨e,hl⟩
  refine ⟨sInf A,he'.trans_le (le_csInf ha hl),(csInf_le hb mem).trans_lt hv',fun s => ?_⟩
  constructor
  · rintro ⟨a,C,ha',has,hC,H⟩
    obtain ⟨b,hb',hbs⟩ := exists_between has
    exact lt_of_le_of_lt (csInf_le hb (show b ∈ A from ⟨a,C,ha',hb',hC,H⟩)) hbs
  · intro hx
    obtain ⟨b,hm,hb'⟩ := exists_lt_of_csInf_lt ha hx
    exact Lower.mono hm hb'.le

end
end DigitRank
