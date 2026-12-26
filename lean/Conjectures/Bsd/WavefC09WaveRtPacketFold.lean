import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09WaveRtPacketFold :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} (w : Conjectures.Bsd.LowerWaveFV1.Wave) (x : G) (z y : Conjectures.Bsd.SeedC07.Z G) (p q : Conjectures.Bsd.LowerWaveFV1.Packet) (c s t : ℝ), (w.b / 2 ≤ Conjectures.Bsd.LowerWaveFV1.Wave.harmonic w x ∧ Conjectures.Bsd.LowerWaveFV1.Wave.harmonic w x ≤ 3 * w.b / 2 ∧ 0 ≤ Conjectures.Bsd.LowerWaveFV1.Wave.harmonic w x) ∧ (Conjectures.Bsd.LowerWaveFV1.Wave.density w z = Real.exp (-(Conjectures.Bsd.SeedC07.Z.t z) / 2) * Conjectures.Bsd.LowerWaveFV1.Wave.harmonic w (Conjectures.Bsd.SeedC07.Z.g z) / Conjectures.Bsd.LowerWaveFV1.Wave.L w ∧ 0 ≤ Conjectures.Bsd.LowerWaveFV1.Wave.density w z ∧ Conjectures.Bsd.LowerWaveFV1.Wave.density w z ≤ Real.exp (-(Conjectures.Bsd.SeedC07.Z.t z) / 2) * (3 * w.b / 2) / Conjectures.Bsd.LowerWaveFV1.Wave.L w) ∧ ((Conjectures.Bsd.SeedC07.Z.t z ∈ Conjectures.Bsd.LowerWaveFV1.Wave.I w ↔ w.left < Conjectures.Bsd.SeedC07.Z.t z ∧ Conjectures.Bsd.SeedC07.Z.t z < w.right) ∧ (w.left + w.right) / 2 ∈ Conjectures.Bsd.LowerWaveFV1.Wave.I w ∧ 1 < Conjectures.Bsd.LowerWaveFV1.Wave.L w) ∧ ((Conjectures.Bsd.LowerWaveFV1.Wave.profile G w) z = Set.indicator (Conjectures.Bsd.SeedC07.Z.t ⁻¹' Conjectures.Bsd.LowerWaveFV1.Wave.I w) (Conjectures.Bsd.LowerWaveFV1.Wave.density w) z ∧ (Conjectures.Bsd.SeedC07.Z.t z ∈ Conjectures.Bsd.LowerWaveFV1.Wave.I w → (Conjectures.Bsd.LowerWaveFV1.Wave.profile G w) z = Conjectures.Bsd.LowerWaveFV1.Wave.density w z) ∧ (Conjectures.Bsd.SeedC07.Z.t z ∉ Conjectures.Bsd.LowerWaveFV1.Wave.I w → (Conjectures.Bsd.LowerWaveFV1.Wave.profile G w) z = 0) ∧ 0 ≤ (Conjectures.Bsd.LowerWaveFV1.Wave.profile G w) z) ∧ ((Conjectures.Bsd.LowerWaveFV1.Wave.rt y w).left = w.left + Conjectures.Bsd.SeedC07.Z.t y ∧ (Conjectures.Bsd.LowerWaveFV1.Wave.rt y w).right = w.right + Conjectures.Bsd.SeedC07.Z.t y ∧ (Conjectures.Bsd.LowerWaveFV1.Wave.rt y w).b = Real.exp (Conjectures.Bsd.SeedC07.Z.t y / 2) * w.b ∧ Conjectures.Bsd.LowerWaveFV1.Wave.L (Conjectures.Bsd.LowerWaveFV1.Wave.rt y w) = Conjectures.Bsd.LowerWaveFV1.Wave.L w ∧ Conjectures.Bsd.LowerWaveFV1.Wave.δ (Conjectures.Bsd.LowerWaveFV1.Wave.rt y w) = Real.exp (Conjectures.Bsd.SeedC07.Z.t y / 2) * Conjectures.Bsd.LowerWaveFV1.Wave.δ w ∧ Conjectures.Bsd.LowerWaveFV1.Wave.mass (Conjectures.Bsd.LowerWaveFV1.Wave.rt y w) = Conjectures.Bsd.LowerWaveFV1.Wave.mass w ∧ Conjectures.Bsd.LowerWaveFV1.Wave.comass (Conjectures.Bsd.LowerWaveFV1.Wave.rt y w) = Real.exp (Conjectures.Bsd.SeedC07.Z.t y) * Conjectures.Bsd.LowerWaveFV1.Wave.comass w ∧ (Conjectures.Bsd.LowerWaveFV1.Wave.rt y w).q = w.q * (Real.exp (Conjectures.Bsd.SeedC07.Z.t y / 2) • ((Conjectures.Bsd.SeedC07.Z.g y : Quaternion ℝ)))) ∧ (Conjectures.Bsd.LowerWaveFV1.Packet.q (p + q) = Conjectures.Bsd.LowerWaveFV1.Packet.q p + Conjectures.Bsd.LowerWaveFV1.Packet.q q ∧ Conjectures.Bsd.LowerWaveFV1.Packet.b (p + q) = Conjectures.Bsd.LowerWaveFV1.Packet.b p + Conjectures.Bsd.LowerWaveFV1.Packet.b q ∧ Conjectures.Bsd.LowerWaveFV1.Packet.δ (p + q) = Conjectures.Bsd.LowerWaveFV1.Packet.δ p + Conjectures.Bsd.LowerWaveFV1.Packet.δ q ∧ Conjectures.Bsd.LowerWaveFV1.Packet.q 0 = 0 ∧ Conjectures.Bsd.LowerWaveFV1.Packet.b 0 = 0 ∧ Conjectures.Bsd.LowerWaveFV1.Packet.δ 0 = 0 ∧ Conjectures.Bsd.LowerWaveFV1.Packet.q {w} = w.q ∧ Conjectures.Bsd.LowerWaveFV1.Packet.b {w} = w.b ∧ Conjectures.Bsd.LowerWaveFV1.Packet.δ {w} = Conjectures.Bsd.LowerWaveFV1.Wave.δ w) ∧ (Conjectures.Bsd.LowerWaveFV1.Packet.q (star p) = star (Conjectures.Bsd.LowerWaveFV1.Packet.q p) ∧ Conjectures.Bsd.LowerWaveFV1.Packet.b (star p) = Conjectures.Bsd.LowerWaveFV1.Packet.b p ∧ Conjectures.Bsd.LowerWaveFV1.Packet.δ (star p) = Conjectures.Bsd.LowerWaveFV1.Packet.δ p) ∧ (Conjectures.Bsd.LowerWaveFV1.Packet.q (Conjectures.Bsd.LowerWaveFV1.Packet.biscale s t p) = Real.exp ((s + t) / 2) • Conjectures.Bsd.LowerWaveFV1.Packet.q p ∧ Conjectures.Bsd.LowerWaveFV1.Packet.b (Conjectures.Bsd.LowerWaveFV1.Packet.biscale s t p) = Real.exp ((s + t) / 2) * Conjectures.Bsd.LowerWaveFV1.Packet.b p ∧ Conjectures.Bsd.LowerWaveFV1.Packet.δ (Conjectures.Bsd.LowerWaveFV1.Packet.biscale s t p) = Real.exp ((s + t) / 2) * Conjectures.Bsd.LowerWaveFV1.Packet.δ p) ∧ ((Conjectures.Bsd.LowerWaveFV1.Wave.scale c w).q = max 0 c • w.q ∧ (Conjectures.Bsd.LowerWaveFV1.Wave.scale c w).b = max 0 c * w.b ∧ Conjectures.Bsd.LowerWaveFV1.Wave.δ (Conjectures.Bsd.LowerWaveFV1.Wave.scale c w) = max 0 c * Conjectures.Bsd.LowerWaveFV1.Wave.δ w ∧ Conjectures.Bsd.LowerWaveFV1.Wave.L (Conjectures.Bsd.LowerWaveFV1.Wave.scale c w) = Conjectures.Bsd.LowerWaveFV1.Wave.L w ∧ (Conjectures.Bsd.LowerWaveFV1.Wave.oppo w).q = -w.q ∧ (Conjectures.Bsd.LowerWaveFV1.Wave.oppo w).b = w.b ∧ Conjectures.Bsd.LowerWaveFV1.Wave.δ (Conjectures.Bsd.LowerWaveFV1.Wave.oppo w) = Conjectures.Bsd.LowerWaveFV1.Wave.δ w ∧ Conjectures.Bsd.LowerWaveFV1.Wave.δ (star w) = Conjectures.Bsd.LowerWaveFV1.Wave.δ w ∧ Conjectures.Bsd.LowerWaveFV1.Wave.L (star w) = Conjectures.Bsd.LowerWaveFV1.Wave.L w ∧ Conjectures.Bsd.LowerWaveFV1.Wave.δ (Conjectures.Bsd.LowerWaveFV1.Wave.biscale s t w) = Real.exp ((s + t) / 2) * Conjectures.Bsd.LowerWaveFV1.Wave.δ w ∧ Conjectures.Bsd.LowerWaveFV1.Wave.L (Conjectures.Bsd.LowerWaveFV1.Wave.biscale s t w) = Conjectures.Bsd.LowerWaveFV1.Wave.L w)) := by
  classical
  intro G w x z y p q c s t
  have hb : 0 ≤ w.b := (by positivity : (0 : ℝ) ≤ 8 * ‖w.q‖).trans w.amp
  have hL : 1 < w.L := by unfold Wave.L; linarith [w.len]
  have hLpos : 0 < w.L := by linarith
  have hharm : ∀ u : G, w.b / 2 ≤ w.harmonic u ∧ w.harmonic u ≤ 3 * w.b / 2
      ∧ 0 ≤ w.harmonic u := by
    intro u
    have h := abs_le.mp (abs_real_inner_le_norm (u : Quaternion ℝ) w.q)
    rw [Conjectures.Bsd.SeedC07.QGroup.norm_coe, one_mul] at h
    unfold Wave.harmonic
    constructor
    · linarith [w.amp, h.1]
    constructor
    · linarith [w.amp, h.2]
    · linarith [w.amp, h.1, hb]
  have hLstar : ∀ u : Wave, (star u).L = u.L := by
    intro u
    have h1 : (star u).left = -u.right := rfl
    have h2 : (star u).right = -u.left := rfl
    unfold Wave.L
    rw [h1, h2]
    ring
  have hδstar : ∀ u : Wave, (star u).δ = u.δ := by
    intro u
    have h3 : (star u).b = u.b := rfl
    unfold Wave.δ
    rw [h3, hLstar]
  have hfold_add : ∀ {M : Type} [AddCommMonoid M] (f : Wave → M)
      (a b : Packet), Packet.fold f (a + b)
        = Packet.fold f a + Packet.fold f b := by
    intro M _ f a b
    simp [Packet.fold, Multiset.map_add, Multiset.sum_add]
  have hfold_zero : ∀ {M : Type} [AddCommMonoid M] (f : Wave → M),
      Packet.fold f 0 = 0 := by
    intro M _ f
    simp [Packet.fold]
  have hfold_sing : ∀ {M : Type} [AddCommMonoid M] (f : Wave → M)
      (u : Wave), Packet.fold f {u} = f u := by
    intro M _ f u
    simp [Packet.fold]
  have hstar_packet : ∀ (f : Wave → ℝ) (hf : ∀ u : Wave, f (star u) = f u)
      (a : Packet), Packet.fold f (star a) = Packet.fold f a := by
    intro f hf a
    induction a using Multiset.induction with
    | empty => simp [Packet.fold]
    | cons u s ih =>
      have h1 : star (u ::ₘ s : Packet) = {star u} + star s := by
        rw [show (u ::ₘ s : Packet) = {u} + s from by simp, star_add]
        congr 1
      rw [h1, hfold_add, ih, hfold_sing, hf]
      rw [show (u ::ₘ s : Packet) = {u} + s from by simp, hfold_add,
        hfold_sing]
  have hq_star : ∀ a : Packet, Packet.q (star a) = star (Packet.q a) := by
    intro a
    induction a using Multiset.induction with
    | empty => simp [Packet.q, Packet.fold]
    | cons u s ih =>
      have h1 : star (u ::ₘ s : Packet) = {star u} + star s := by
        rw [show (u ::ₘ s : Packet) = {u} + s from by simp, star_add]
        congr 1
      have hq : ∀ a b : Packet, Packet.q (a + b) = Packet.q a + Packet.q b := by
        intro a b
        exact hfold_add Wave.q a b
      rw [h1, hq, ih]
      have hsing : Packet.q {star u} = (star u).q := hfold_sing Wave.q _
      have hsing2 : Packet.q {u} = u.q := hfold_sing Wave.q u
      rw [hsing]
      have hqu : (star u).q = star u.q := rfl
      rw [hqu, ← star_add]
      congr 1
      rw [show (u ::ₘ s : Packet) = {u} + s from by simp, hq, hsing2]
  have hbis_packet : ∀ (f : Wave → ℝ)
      (hf : ∀ u : Wave, f (u.biscale s t) = Real.exp ((s + t) / 2) * f u)
      (a : Packet), Packet.fold f (Packet.biscale s t a)
        = Real.exp ((s + t) / 2) * Packet.fold f a := by
    intro f hf a
    induction a using Multiset.induction with
    | empty => simp [Packet.biscale, Packet.fold]
    | cons u s' ih =>
      rw [show Packet.biscale s t (u ::ₘ s')
          = {u.biscale s t} + Packet.biscale s t s' from by
        simp [Packet.biscale, Packet.fold]]
      rw [hfold_add, ih, hfold_sing, hf]
      rw [show (u ::ₘ s' : Packet) = {u} + s' from by simp, hfold_add,
        hfold_sing]
      ring
  have hδ_biscale : ∀ u : Wave,
      (u.biscale s t).δ = Real.exp ((s + t) / 2) * u.δ := by
    intro u
    have hLb : (u.biscale s t).L = u.L := by
      unfold Wave.L Wave.biscale
      ring
    unfold Wave.δ
    rw [hLb]
    show Real.exp ((s + t) / 2) * u.b / Real.sqrt u.L
        = Real.exp ((s + t) / 2) * (u.b / Real.sqrt u.L)
    ring
  refine ⟨hharm x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : w.density z
        = Real.exp (-z.t / 2) * w.harmonic z.g / w.L := rfl
    refine ⟨hd, ?_, ?_⟩
    · rw [hd]
      apply div_nonneg _ hLpos.le
      exact mul_nonneg (Real.exp_pos _).le (hharm z.g).2.2
    · rw [hd]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hharm z.g).2.1 (Real.exp_pos _).le)
        (inv_nonneg.mpr hLpos.le)
  · refine ⟨?_, ?_, hL⟩
    · rfl
    · show w.left < (w.left + w.right) / 2
        ∧ (w.left + w.right) / 2 < w.right
      constructor <;> linarith [w.len]
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · intro hz
      show Set.indicator (Conjectures.Bsd.SeedC07.Z.t ⁻¹' w.I) w.density z = w.density z
      exact Set.indicator_of_mem (show z ∈ Conjectures.Bsd.SeedC07.Z.t ⁻¹' w.I from hz) _
    · intro hz
      show Set.indicator (Conjectures.Bsd.SeedC07.Z.t ⁻¹' w.I) w.density z = 0
      exact Set.indicator_of_notMem (show z ∉ Conjectures.Bsd.SeedC07.Z.t ⁻¹' w.I from hz) _
    · exact (w.profile G).nonneg z
  · have hLrt : (w.rt y).L = w.L := by
      unfold Wave.L Wave.rt
      ring
    have hmass_rt : (w.rt y).mass = w.mass := by
      simp only [Wave.rt, Wave.mass, Wave.L]
      rw [show w.right + y.t - (w.left + y.t) = w.right - w.left by ring,
        show -(w.left + y.t) / 2 = -w.left / 2 + (-y.t / 2) by ring,
        show -(w.right + y.t) / 2 = -w.right / 2 + (-y.t / 2) by ring,
        Real.exp_add, Real.exp_add]
      have hexp : Real.exp (-y.t / 2) * Real.exp (y.t / 2) = 1 := by
        rw [← Real.exp_add, show -y.t / 2 + y.t / 2 = 0 by ring]
        simp
      calc 2 * (Real.exp (-w.left / 2) * Real.exp (-y.t / 2)
            - Real.exp (-w.right / 2) * Real.exp (-y.t / 2))
            * (Real.exp (y.t / 2) * w.b) / (w.right - w.left)
          = (Real.exp (-y.t / 2) * Real.exp (y.t / 2))
            * (2 * (Real.exp (-w.left / 2) - Real.exp (-w.right / 2))
              * w.b / (w.right - w.left)) := by ring
        _ = 2 * (Real.exp (-w.left / 2) - Real.exp (-w.right / 2))
            * w.b / (w.right - w.left) := by rw [hexp]; ring
    have hcomass_rt : (w.rt y).comass = Real.exp y.t * w.comass := by
      unfold Wave.comass
      have h1 : (star (w.rt y)).left = -(w.right + y.t) := rfl
      have h2 : (star (w.rt y)).right = -(w.left + y.t) := rfl
      have h3 : (star (w.rt y)).b = Real.exp (y.t / 2) * w.b := rfl
      have h4 : (star w).left = -w.right := rfl
      have h5 : (star w).right = -w.left := rfl
      have h6 : (star w).b = w.b := rfl
      simp only [Wave.mass, Wave.L, h1, h2, h3, h4, h5, h6]
      rw [show -(w.left + y.t) - -(w.right + y.t) = -w.left - -w.right by ring,
        show -(-(w.right + y.t)) / 2 = w.right / 2 + y.t / 2 by ring,
        show -(-(w.left + y.t)) / 2 = w.left / 2 + y.t / 2 by ring,
        Real.exp_add, Real.exp_add]
      have hexp : Real.exp (y.t / 2) * Real.exp (y.t / 2)
          = Real.exp y.t := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc 2 * (Real.exp (w.right / 2) * Real.exp (y.t / 2)
            - Real.exp (w.left / 2) * Real.exp (y.t / 2))
            * (Real.exp (y.t / 2) * w.b) / (-w.left - -w.right)
          = Real.exp y.t * (2 * (Real.exp (w.right / 2)
              - Real.exp (w.left / 2)) * w.b / (-w.left - -w.right)) := by
            rw [← hexp]; ring
        _ = Real.exp y.t * (2 * (Real.exp (- -w.right / 2)
              - Real.exp (- -w.left / 2)) * w.b / (-w.left - -w.right)) := by
            ring_nf
    refine ⟨rfl, rfl, rfl, hLrt, ?_, hmass_rt, hcomass_rt, rfl⟩
    unfold Wave.δ
    rw [hLrt]
    show Real.exp (y.t / 2) * w.b / Real.sqrt w.L
        = Real.exp (y.t / 2) * (w.b / Real.sqrt w.L)
    ring
  · refine ⟨hfold_add Wave.q p q, hfold_add Wave.b p q,
      hfold_add Wave.δ p q, hfold_zero Wave.q, hfold_zero Wave.b,
      hfold_zero Wave.δ, hfold_sing Wave.q w, hfold_sing Wave.b w,
      hfold_sing Wave.δ w⟩
  · refine ⟨hq_star p, ?_, ?_⟩
    · exact hstar_packet Wave.b (fun u => rfl) p
    · exact hstar_packet Wave.δ hδstar p
  · refine ⟨?_, ?_, ?_⟩
    · induction p using Multiset.induction with
      | empty => simp [Packet.biscale, Packet.q, Packet.fold]
      | cons u s' ih =>
        rw [show Packet.biscale s t (u ::ₘ s')
            = {u.biscale s t} + Packet.biscale s t s' from by
          simp [Packet.biscale, Packet.fold]]
        have hqadd : ∀ a b : Packet,
            Packet.q (a + b) = Packet.q a + Packet.q b :=
          fun a b => hfold_add Wave.q a b
        have hqsing : ∀ u : Wave, Packet.q {u} = u.q :=
          fun u => hfold_sing Wave.q u
        rw [hqadd, ih, hqsing]
        have hqu : (u.biscale s t).q = Real.exp ((s + t) / 2) • u.q := rfl
        rw [hqu]
        rw [show (u ::ₘ s' : Packet) = {u} + s' from by simp,
          hqadd, hqsing, smul_add]
    · exact hbis_packet Wave.b (fun u => rfl) p
    · exact hbis_packet Wave.δ hδ_biscale p
  · have hLscale : (Wave.scale c w).L = w.L := rfl
    have hδscale : (Wave.scale c w).δ = max 0 c * w.δ := by
      unfold Wave.δ
      rw [hLscale]
      show max 0 c * w.b / Real.sqrt w.L = max 0 c * (w.b / Real.sqrt w.L)
      ring
    have hLbis : (w.biscale s t).L = w.L := by
      unfold Wave.L Wave.biscale
      ring
    exact ⟨rfl, rfl, hδscale, hLscale, rfl, rfl, rfl, hδstar w,
      hLstar w, hδ_biscale w, hLbis⟩
