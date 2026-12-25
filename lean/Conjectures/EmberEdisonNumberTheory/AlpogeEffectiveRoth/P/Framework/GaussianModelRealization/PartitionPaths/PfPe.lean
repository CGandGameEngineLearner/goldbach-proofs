module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework.RenamingLeBotIffTheory

structure AntiAntitoneIocPfData (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

def sSupInProof_3 (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

theorem sSupEqA {e : ℝ → ℝ} {h a : ℝ} (ha : ∀ t, h ≤ e t ↔ t ≤ a) : sSupInProof_3 e h = a := by
  rw [sSupInProof_3, show {t | h ≤ e t} = Iic a from Set.ext ha, csSup_Iic]

namespace AntiAntitoneIocPfData
variable {E F G : ℝ} {e e' f f' g g' : ℝ → ℝ}

theorem le (p : AntiAntitoneIocPfData E e) (t : ℝ) : e t ≤ E :=
  let ⟨a, ha⟩ := p.low
  (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem valueNonneg_3 (p : AntiAntitoneIocPfData E e) (t : ℝ) : 0 ≤ e t :=
  let ⟨b, hb⟩ := p.high
  (hb _ (le_max_right t b)).ge.trans (p.anti (le_max_left t b))

theorem eNonneg_2 (p : AntiAntitoneIocPfData E e) : 0 ≤ E := (p.valueNonneg_3 0).trans (p.le 0)

theorem sSupIff (p : AntiAntitoneIocPfData E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ sSupInProof_3 e h ↔ h ≤ e t := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  have bdd : BddAbove {t | h ≤ e t} := ⟨b, fun s hs => le_of_not_gt fun hbs =>
    hh.1.not_ge (le_of_le_of_eq hs (hb s hbs.le))⟩
  have ne : {t | h ≤ e t}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  refine ⟨fun ht => ?_, fun ht => le_csSup bdd ht⟩
  obtain ⟨ε, hε, isOpenMemTarget⟩ := p.left (sSupInProof_3 e h)
  obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSupInProof_3 e h) hε)
  exact (le_of_le_of_eq hs (isOpenMemTarget s ⟨lt, le_csSup bdd hs⟩)).trans (p.anti ht)

theorem antitoneOnSSup (p : AntiAntitoneIocPfData E e) : AntitoneOn (sSupInProof_3 e) (Ioc 0 E) := fun _ h₁ _ h₂ le =>
  (p.sSupIff h₁ _).2 (le.trans ((p.sSupIff h₂ _).1 le_rfl))

theorem aEMeasurableSSup (p : AntiAntitoneIocPfData E e) : AEMeasurable (sSupInProof_3 e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.antitoneOnSSup

theorem ptsLeEval (p : AntiAntitoneIocPfData E e) : ∃ C, ∀ h ∈ Ioc 0 E, |sSupInProof_3 e h| ≤ C := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  refine ⟨max |a| |b|, fun h hh => abs_le_max_abs_abs ?_ ?_⟩
  · exact (p.sSupIff hh a).2 (hh.2.trans_eq (ha a le_rfl).symm)
  · exact le_of_not_ge fun le => hh.1.not_ge (((p.sSupIff hh b).1 le).trans_eq (hb b le_rfl))

theorem integrableOnGtSSup (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    IntegrableOn (fun h => sSupInProof_3 e h * sSupInProof_3 e' h) (Ioc 0 E) := by
  obtain ⟨C, hC⟩ := p.ptsLeEval
  obtain ⟨C', hC'⟩ := p'.ptsLeEval
  refine (integrable_const (C * C')).mono' (p.aEMeasurableSSup.mul p'.aEMeasurableSSup).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun h hh => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem intervalIntegrableGtSSup (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    IntervalIntegrable (fun h => sSupInProof_3 e h * sSupInProof_3 e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.eNonneg_2).2 (p.integrableOnGtSSup p')

def castGtNeSec (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (sSupInProof_3 e h, sSupInProof_3 e' h)

instance : IsFiniteMeasure (castGtNeSec E e e') := by unfold castGtNeSec; infer_instance

theorem realEqMin (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') (s t : ℝ) :
    (castGtNeSec E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have distBound_4 : MeasurableSet (Ici s ×ˢ Ici t) := measurableSet_Ici.prod measurableSet_Ici
  have pre : (fun h => (sSupInProof_3 e h, sSupInProof_3 e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hh⟩
      exact ⟨hh.1, (p.sSupIff hh s).1 h₁, (p'.sSupIff hh t).1 h₂⟩
    · rintro ⟨h₀, h₁, h₂⟩
      have hh : h ∈ Ioc 0 E := ⟨h₀, h₁.trans (p.le s)⟩
      exact ⟨⟨(p.sSupIff hh s).2 h₁, (p'.sSupIff hh t).2 h₂⟩, hh⟩
  rw [measureReal_def, castGtNeSec, Measure.map_apply_of_aemeasurable (p.aEMeasurableSSup.prodMk p'.aEMeasurableSSup) distBound_4,
    Measure.restrict_apply' measurableSet_Ioc, pre, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_min (p.valueNonneg_3 s) (p'.valueNonneg_3 t))]

theorem integrableIff (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (castGtNeSec E e e') :=
  (integrable_map_measure (by fun_prop) (p.aEMeasurableSSup.prodMk p'.aEMeasurableSSup)).2 (p.integrableOnGtSSup p')

theorem integralEqSSup (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    ∫ z, z.1 * z.2 ∂castGtNeSec E e e' = ∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e' h := by
  rw [castGtNeSec, integral_map (p.aEMeasurableSSup.prodMk p'.aEMeasurableSSup) (by fun_prop),
    intervalIntegral.integral_of_le p.eNonneg_2]

theorem sSupIdentity_5 (valuationLtOne_3 : AntiAntitoneIocPfData E e) (pe' : AntiAntitoneIocPfData E e') (pf : AntiAntitoneIocPfData F f) (pf' : AntiAntitoneIocPfData F f')
    (subringInProof_22 : AntiAntitoneIocPfData G g) (pfInProof : AntiAntitoneIocPfData G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, sSupInProof_3 g h * sSupInProof_3 g' h =
      (∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e' h) + ∫ h in (0 : ℝ)..F, sSupInProof_3 f h * sSupInProof_3 f' h := by
  have sum : castGtNeSec G g g' = castGtNeSec E e e' + castGtNeSec F f f' := L2Filtration.genMeasurableSpaceEq fun s t => by
    rw [measureReal_add_apply, subringInProof_22.realEqMin pfInProof, valuationLtOne_3.realEqMin pe', pf.realEqMin pf', h]
  rw [← subringInProof_22.integralEqSSup pfInProof, ← valuationLtOne_3.integralEqSSup pe', ← pf.integralEqSSup pf', sum,
    integral_add_measure (valuationLtOne_3.integrableIff pe') (pf.integrableIff pf')]

theorem sSupIdentity_6 (valuationLtOne_3 : AntiAntitoneIocPfData E e) (pf : AntiAntitoneIocPfData F f) (subringInProof_22 : AntiAntitoneIocPfData G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, sSupInProof_3 g h * sSupInProof_3 g h =
      (∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e h) + ∫ h in (0 : ℝ)..F, sSupInProof_3 f h * sSupInProof_3 f h := by
  refine sSupIdentity_5 valuationLtOne_3 valuationLtOne_3 pf pf subringInProof_22 subringInProof_22 fun s t => ?_
  rcases le_total s t with st | st
  · rw [min_eq_right (subringInProof_22.anti st), min_eq_right (valuationLtOne_3.anti st), min_eq_right (pf.anti st), h]
  · rw [min_eq_left (subringInProof_22.anti st), min_eq_left (valuationLtOne_3.anti st), min_eq_left (pf.anti st), h]

theorem intervalIntegralIntegralOfLeLe (p : AntiAntitoneIocPfData E e) (h : ∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.eNonneg_2, setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => mul_self_nonneg _) (p.integrableOnGtSSup p)] at h
  have null : ∀ a b, 0 ≤ a → b ≤ E → (∀ r ∈ Ioc a b, sSupInProof_3 e r ≠ 0) → b ≤ a := fun a b ha hb ne => by
    have : volume (Ioc a b) = 0 := by
      refine measure_mono_null (fun r hr => ?_) ((ae_restrict_iff' measurableSet_Ioc).1 h)
      exact fun zero => ne r hr (mul_self_eq_zero.1 (zero ⟨ha.trans_lt hr.1, hr.2.trans hb⟩))
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨fun t ht => le_antisymm (null 0 _ le_rfl (p.le t) fun r hr => ?_) (p.valueNonneg_3 t), fun t ht => ?_⟩
  · exact (ht.trans_le ((p.sSupIff ⟨hr.1, hr.2.trans (p.le t)⟩ t).2 hr.2)).ne'
  · obtain ⟨ε, hε, isOpenMemTarget⟩ := p.left t
    rw [← isOpenMemTarget (t - ε / 2) ⟨by linarith, by linarith⟩]
    refine le_antisymm (p.le _) (null _ _ (p.valueNonneg_3 _) le_rfl fun r hr zero => hr.1.not_ge ?_)
    exact (p.sSupIff ⟨(p.valueNonneg_3 _).trans_lt hr.1, hr.2⟩ _).1 (by rw [zero]; linarith)

theorem sSupIdentity (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * sSupInProof_3 e h - sSupInProof_3 e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e h) +
      (∫ h in (0 : ℝ)..E, sSupInProof_3 e' h * sSupInProof_3 e' h) - 2 * c * ∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e' h := by
  have i₁ := (p.intervalIntegrableGtSSup p).const_mul (c ^ 2)
  have i₂ := p'.intervalIntegrableGtSSup p'
  have i₃ := (p.intervalIntegrableGtSSup p').const_mul (2 * c)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i₁ i₂, ← intervalIntegral.integral_sub (i₁.add i₂) i₃]
  exact intervalIntegral.integral_congr fun h _ => by ring

theorem sSupBound_8 (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    (∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e h) * ∫ h in (0 : ℝ)..E, sSupInProof_3 e' h * sSupInProof_3 e' h := by
  have := discrim_le_zero (a := ∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e' h) (c := ∫ h in (0 : ℝ)..E, sSupInProof_3 e' h * sSupInProof_3 e' h)
    fun c => by
      have nonneg : 0 ≤ ∫ h in (0 : ℝ)..E, (c * sSupInProof_3 e h - sSupInProof_3 e' h) ^ 2 :=
        intervalIntegral.integral_nonneg p.eNonneg_2 fun _ _ => sq_nonneg _
      rw [p.sSupIdentity p'] at nonneg
      linarith
  rw [discrim] at this
  linarith

end AntiAntitoneIocPfData
end ArithmeticProofFramework.RenamingLeBotIffTheory
