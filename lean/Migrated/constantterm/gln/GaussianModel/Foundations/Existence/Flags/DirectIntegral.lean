-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Existence.Flags.Barycentre
import GaussianModel.Foundations.Existence.Flags.Images
import GaussianModel.Foundations.Existence.Flags.FiniteSums

noncomputable section
namespace GaussianFoundations.Existence.Flags
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology
variable {L : Lin} [Tensor L] [Complete L] {ι : Type} [Finite ι] {T Ω I : Type*} [MeasurableSpace T] {u : Label L T} {S : Set Site}
  {y z : T → Flag (L.Sub ι)} {Y Z : Flag (L.Sub ι)} {a b : ℝ}

theorem integral_of_steps (o : u.In (On S)) (k : ∀ t s, On Sᶜ (y t s)) (h : ∀ t, (y t).LawSupportedIn (Icc a b)) (m : ∀ s, StronglyMeasurable (y · s)) :
    Integral u S y (flagIntegral u y) := by
  have i s := Label.hasIntegral (m s) o (k · s); have e t := lawSupportedIn_Icc_iff.1 (h t)
  refine ⟨o, k, ⟨a, b, h⟩, fun s => ⟨(i s).1, Classical.epsilon_spec (p := fun Y : Flag _ => ∀ s, u.integral (y · s) = Y s) ⟨ofSteps (fun s => u.integral (y · s))
    (.of_bounded (fun s r l => (i r).le (i s) fun t => (y t).antitone l) ((i a).unique .top fun t => (e t).1) ((i (b + 1)).unique .bot fun t => (e t).2 _ (by simp)))
    fun s => tendsto_rk (tendsto_iff_seq_tendsto.2 fun r l => ?_), fun _ => rfl⟩ s⟩⟩
  exact (i s).tendsto (fun n => i (r n)) fun t => ((y t).tendsto_lt s).comp l

theorem Random.integral (h : Random y a b) (o : u.In (On S)) (k : ∀ t s, On Sᶜ (y t s)) : Integral u S y (flagIntegral u y) :=
  integral_of_steps o k h.lawSupportedIn₂ (measurable_step h.measurable)

namespace Integral

theorem const (o : u.In (On S)) (k : ∀ s, On Sᶜ (Y s)) (h : Bdd Y) : Integral u S (fun _ => Y) Y :=
  ⟨o, fun _ => k, h.imp fun _ => .imp fun _ h _ => h, fun s => Label.hasIntegral_on o (k s)⟩

theorem ind {A : T → L.Sub ι} {X} (o : u.In (On S)) (k : ∀ t, On Sᶜ (A t)) (h : u.HasIntegral A X) : Integral u S (fun t => .ind (A t)) (.ind X) :=
  ⟨o, fun t => (isLat_class _).ind (k t), ⟨0, 1, fun _ => lawSupportedIn_Icc_iff.2 (by simp only [ind_apply]; grind)⟩, fun s => by
    simp only [ind_apply]; split_ifs; exacts [.top, h, .bot]⟩

variable (h : Integral u S y Y) (k : Integral u S z Z)
include h

omit [Complete L] in
theorem congr (e : ∀ t, y t = z t) : Integral u S z Y := funext e ▸ h

theorem comp {φ} (s : Score φ) : Integral u S (fun t => (y t).comp φ s) (Y.comp φ s) := by
  have ⟨a, b, m⟩ := h.bounded
  refine ⟨h.label, fun t => In.comp (h.on t) (isLat_class _) s, ⟨_, _, fun t => (m t).comp s measurableSet_Icc s.mono.mapsTo_Icc⟩, fun r => ?_⟩
  obtain e | e | ⟨a, e⟩ := s.cases r <;> simp only [comp_eq_on, e, on_Ici, ofPred_false, ofPred_true, on_empty, Flag.on_univ]
  exacts [.bot, .top, h.step a]

theorem smul (c : ℝ) : Integral u S (fun t => c • y t) (c • Y) := h.comp _

theorem copy (g : Equiv.Perm Site) (f : ∀ s ∈ S, g s = s) : Integral u S (fun t => img (perm g) (y t)) (img (perm g) Y) :=
  ⟨h.label, fun t s => by simpa [g.image_compl, Site.image_of_fix f] using On.image (h.on t s) g, h.bounded.imp fun _ => .imp fun _ m t => (m t).map _,
    fun s => h.label.fixed f ▸ (h.step s).copy g⟩

theorem meanOn_eq {A X} (i : u.HasIntegral A X) : (Measurable fun t => (y t).meanOn (A t)) ∧ Y.meanOn X = ∫ t, (y t).meanOn (A t) ∂u.law := by
  have ⟨a, b, m⟩ := h.bounded
  have e (y : Flag (L.Sub ι)) A : Integrates (fun s => rk (y s ⊓ A) - rk ((0 : Flag (L.Sub ι)) s ⊓ A)) (y.meanOn A) :=
    (y.integrates_meanOn A).congr (fun s => by rw [Flag.zero_apply]; split_ifs <;> simp) rfl
  have p s := (h.step s).inf i; have q s := ((const h.label (isLat_class _).zero .zero).step s).inf i
  refine (integrates_integral (μ := u.law) (fun t => e (y t) (A t)) (fun s => ((continuous_rk.comp_stronglyMeasurable (p s).measurable).sub
    (continuous_rk.comp_stronglyMeasurable (q s).measurable)).measurable)
    (fun t s => (tendsto_rk ((tendsto_left ..).inf_nhds tendsto_const_nhds)).sub (tendsto_rk ((tendsto_left ..).inf_nhds tendsto_const_nhds))) _ (max |a| |b|)
    (fun t s => (abs_rk_sub_le ..).trans (dist_le_card ..)) fun t s l => by rw [step_outside (m t) l, sub_self]).imp_right fun j => (e Y X).unique j fun s => ?_
  rw [(p s).rk_eq, (q s).rk_eq, integral_sub (integrable_rk (p s).measurable) (integrable_rk (q s).measurable)]

theorem mean_eq : Y.mean = ∫ t, (y t).mean ∂u.law := by simpa using (h.meanOn_eq .top).2

theorem integrable_mean : Integrable (fun t => (y t).mean) u.law := by
  have ⟨a, b, m⟩ := h.bounded
  simpa using Integrable.of_bound (μ := u.law) (h.meanOn_eq .top).1.aestronglyMeasurable _ (.of_forall fun t => abs_meanOn_le_rk (m t) ⊤)

include k

omit [Complete L] in
theorem unique (e : ∀ t, y t = z t) : Y = Z := Flag.ext fun s => (h.step s).unique (k.step s) (by simp [e])

theorem le (l : ∀ t, y t ≤ z t) : Y ≤ Z := fun s => (h.step s).le (k.step s) (l · s)

omit [Complete L] in
theorem common : ∃ a b, ∀ t, (y t).LawSupportedIn (Icc a b) ∧ (z t).LawSupportedIn (Icc a b) :=
  let ⟨a, b, m⟩ := h.bounded; let ⟨c, d, n⟩ := k.bounded; ⟨min a c, max b d, fun t => ⟨(m t).mono (by grind), (n t).mono (by grind)⟩⟩

theorem inf : Integral u S (fun t => y t ⊓ z t) (Y ⊓ Z) := ⟨h.label, fun t s => Class.inf _ (h.on t s) (k.on t s),
  (h.common k).imp fun _ => .imp fun _ m t => lawSupportedIn_inf (m t).1 (m t).2, fun s => (h.step s).inf (k.step s)⟩

theorem sup : Integral u S (fun t => y t ⊔ z t) (Y ⊔ Z) := ⟨h.label, fun t s => Class.sup _ (h.on t s) (k.on t s),
  (h.common k).imp fun _ => .imp fun _ m t => lawSupportedIn_sup (m t).1 (m t).2, fun s => (h.step s).sup (k.step s)⟩

theorem add : Integral u S (fun t => y t + z t) (Y + Z) := by
  have ⟨a, b, m⟩ := h.common k
  have i := integral_of_steps h.label (fun t => In.add (h.on t) (k.on t) (isLat_class _) (On.closed ..)) (fun t => lawSupportedIn_Icc_add (m t).1 (m t).2) fun s =>
    stronglyMeasurable_of_tendsto atTop (fun F : Finset ℚ => (Label.HasIntegral.finsetInf (s := F) (A := fun t q => y t q ⊔ z t (s - q))
      fun q _ => (h.step q).sup (k.step (s - q))).measurable) (tendsto_pi_nhds.2 fun t => tendsto_finset_inf_glb _)
  rwa [add_eq (fun a b => ((h.step a).inf (k.step b)).le (i.step _) fun t => inf_le_add _ _ le_rfl)
    (by simp [i.mean_eq, h.mean_eq, k.mean_eq, integral_add h.integrable_mean k.integrable_mean])]

omit h k

end Integral

end GaussianFoundations.Existence.Flags
