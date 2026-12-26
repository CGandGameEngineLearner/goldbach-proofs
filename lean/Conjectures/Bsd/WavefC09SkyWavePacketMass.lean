import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyWavePacketMass :
    (∀ (w : Conjectures.Bsd.LowerWaveFV1.Wave) (p q : Conjectures.Bsd.LowerWaveFV1.Packet) (x y c : ℝ), 0 ≤ w.b ∧ 1 < w.L ∧ 0 ≤ w.mass ∧ 0 ≤ w.comass ∧ w.comass = Real.exp ((w.left + w.right) / 2) * w.mass ∧ (w.biscale x y).mass = Real.exp y * w.mass ∧ (w.biscale x y).comass = Real.exp x * w.comass ∧ (Conjectures.Bsd.LowerWaveFV1.Wave.scale c w).mass = max 0 c * w.mass ∧ (Conjectures.Bsd.LowerWaveFV1.Wave.scale c w).comass = max 0 c * w.comass ∧ w.oppo.mass = w.mass ∧ w.oppo.comass = w.comass ∧ (star w).mass = w.comass ∧ (star w).comass = w.mass ∧ star (star w) = w ∧ (w.biscale x y).δ = Real.exp ((x + y) / 2) * w.δ ∧ Conjectures.Bsd.LowerWaveFV1.Packet.mass (p + q) = Conjectures.Bsd.LowerWaveFV1.Packet.mass p + Conjectures.Bsd.LowerWaveFV1.Packet.mass q ∧ Conjectures.Bsd.LowerWaveFV1.Packet.comass (p + q) = Conjectures.Bsd.LowerWaveFV1.Packet.comass p + Conjectures.Bsd.LowerWaveFV1.Packet.comass q ∧ Conjectures.Bsd.LowerWaveFV1.Packet.mass 0 = 0 ∧ Conjectures.Bsd.LowerWaveFV1.Packet.comass 0 = 0 ∧ Conjectures.Bsd.LowerWaveFV1.Packet.mass (star p) = Conjectures.Bsd.LowerWaveFV1.Packet.comass p ∧ Conjectures.Bsd.LowerWaveFV1.Packet.comass (star p) = Conjectures.Bsd.LowerWaveFV1.Packet.mass p ∧ Conjectures.Bsd.LowerWaveFV1.Packet.mass (Conjectures.Bsd.LowerWaveFV1.Packet.biscale x y p) = Real.exp y * Conjectures.Bsd.LowerWaveFV1.Packet.mass p ∧ Conjectures.Bsd.LowerWaveFV1.Packet.comass (Conjectures.Bsd.LowerWaveFV1.Packet.biscale x y p) = Real.exp x * Conjectures.Bsd.LowerWaveFV1.Packet.comass p ∧ 0 ≤ Conjectures.Bsd.LowerWaveFV1.Packet.mass p ∧ 0 ≤ Conjectures.Bsd.LowerWaveFV1.Packet.comass p) := by
  intro w p q x y c
  have hb : 0 ≤ w.b :=
    (by positivity : (0:ℝ) ≤ 8 * ‖w.q‖).trans w.amp
  have hL : 1 < w.L := by
    unfold Wave.L
    linarith [w.len]
  have hLpos : (0:ℝ) < w.L := by linarith
  have hform : ∀ u : Wave, u.mass =
      2 * (Real.exp (-u.left / 2) - Real.exp (-u.right / 2)) * u.b / u.L := by
    intro u
    rfl
  have hcomassform : ∀ u : Wave, u.comass =
      2 * (Real.exp (u.right / 2) - Real.exp (u.left / 2)) * u.b / u.L := by
    intro u
    unfold Wave.comass
    rw [hform]
    have h1 : (star u).left = -u.right := rfl
    have h2 : (star u).right = -u.left := rfl
    have h3 : (star u).b = u.b := rfl
    have h4 : (star u).L = u.L := by
      unfold Wave.L
      rw [h1, h2]
      ring
    rw [h1, h2, h3, h4, show - -u.right / 2 = u.right / 2 from by ring,
      show - -u.left / 2 = u.left / 2 from by ring]
  have hmassnn : ∀ u : Wave, 0 ≤ u.mass := by
    intro u
    rw [hform]
    have hub : 0 ≤ u.b :=
      (by positivity : (0:ℝ) ≤ 8 * ‖u.q‖).trans u.amp
    have huL : (0:ℝ) < u.L := by
      unfold Wave.L
      linarith [u.len]
    apply div_nonneg _ huL.le
    apply mul_nonneg _ hub
    have hexp : Real.exp (-u.right / 2) ≤ Real.exp (-u.left / 2) :=
      Real.exp_le_exp.mpr (by linarith [u.len])
    linarith
  have hcomassnn : ∀ u : Wave, 0 ≤ u.comass := by
    intro u
    rw [hcomassform]
    have hub : 0 ≤ u.b :=
      (by positivity : (0:ℝ) ≤ 8 * ‖u.q‖).trans u.amp
    have huL : (0:ℝ) < u.L := by
      unfold Wave.L
      linarith [u.len]
    apply div_nonneg _ huL.le
    apply mul_nonneg _ hub
    have hexp : Real.exp (u.left / 2) ≤ Real.exp (u.right / 2) :=
      Real.exp_le_exp.mpr (by linarith [u.len])
    linarith
  have hcomass : w.comass =
      Real.exp ((w.left + w.right) / 2) * w.mass := by
    have hexp : Real.exp ((w.left + w.right) / 2) *
        (Real.exp (-w.left / 2) - Real.exp (-w.right / 2)) =
        Real.exp (w.right / 2) - Real.exp (w.left / 2) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      congr 1 <;> congr 1 <;> ring
    calc w.comass =
          2 * (Real.exp (w.right / 2) - Real.exp (w.left / 2)) * w.b /
            w.L := hcomassform w
      _ = (Real.exp ((w.left + w.right) / 2) *
            (Real.exp (-w.left / 2) - Real.exp (-w.right / 2))) *
            (2 * w.b / w.L) := by rw [hexp]; ring
      _ = Real.exp ((w.left + w.right) / 2) * w.mass := by
            rw [hform]; ring
  have hbiscale_mass : ∀ (u : Wave) (x' y' : ℝ),
      (u.biscale x' y').mass = Real.exp y' * u.mass := by
    intro u x' y'
    rw [hform, hform]
    have h1 : (u.biscale x' y').left = u.left + (x' - y') := rfl
    have h2 : (u.biscale x' y').right = u.right + (x' - y') := rfl
    have h3 : (u.biscale x' y').b =
        Real.exp ((x' + y') / 2) * u.b := rfl
    have h4 : (u.biscale x' y').L = u.L := by
      unfold Wave.L
      rw [h1, h2]
      ring
    rw [h1, h2, h3, h4]
    have hexp : Real.exp (-(u.left + (x' - y')) / 2) -
        Real.exp (-(u.right + (x' - y')) / 2) =
        Real.exp ((y' - x') / 2) *
          (Real.exp (-u.left / 2) - Real.exp (-u.right / 2)) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      congr 1 <;> congr 1 <;> ring
    have hexp2 : Real.exp ((y' - x') / 2) *
        Real.exp ((x' + y') / 2) = Real.exp y' := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 2 * (Real.exp (-(u.left + (x' - y')) / 2) -
            Real.exp (-(u.right + (x' - y')) / 2)) *
            (Real.exp ((x' + y') / 2) * u.b) / u.L
        = (Real.exp ((y' - x') / 2) * Real.exp ((x' + y') / 2)) *
            (2 * (Real.exp (-u.left / 2) - Real.exp (-u.right / 2)) *
              u.b / u.L) := by rw [hexp]; ring
      _ = Real.exp y' * u.mass := by rw [hexp2, hform]
  have hbiscale_comass : ∀ (u : Wave) (x' y' : ℝ),
      (u.biscale x' y').comass = Real.exp x' * u.comass := by
    intro u x' y'
    rw [hcomassform, hcomassform]
    have h1 : (u.biscale x' y').left = u.left + (x' - y') := rfl
    have h2 : (u.biscale x' y').right = u.right + (x' - y') := rfl
    have h3 : (u.biscale x' y').b =
        Real.exp ((x' + y') / 2) * u.b := rfl
    have h4 : (u.biscale x' y').L = u.L := by
      unfold Wave.L
      rw [h1, h2]
      ring
    rw [h1, h2, h3, h4]
    have hexp : Real.exp ((u.right + (x' - y')) / 2) -
        Real.exp ((u.left + (x' - y')) / 2) =
        Real.exp ((x' - y') / 2) *
          (Real.exp (u.right / 2) - Real.exp (u.left / 2)) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      congr 1 <;> congr 1 <;> ring
    have hexp2 : Real.exp ((x' - y') / 2) *
        Real.exp ((x' + y') / 2) = Real.exp x' := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 2 * (Real.exp ((u.right + (x' - y')) / 2) -
            Real.exp ((u.left + (x' - y')) / 2)) *
            (Real.exp ((x' + y') / 2) * u.b) / u.L
        = (Real.exp ((x' - y') / 2) * Real.exp ((x' + y') / 2)) *
            (2 * (Real.exp (u.right / 2) - Real.exp (u.left / 2)) *
              u.b / u.L) := by rw [hexp]; ring
      _ = Real.exp x' *
            (2 * (Real.exp (u.right / 2) - Real.exp (u.left / 2)) *
              u.b / u.L) := by rw [hexp2]
  have hscale_mass : (Wave.scale c w).mass = max 0 c * w.mass := by
    rw [hform, hform]
    have h1 : (Wave.scale c w).left = w.left := rfl
    have h2 : (Wave.scale c w).right = w.right := rfl
    have h3 : (Wave.scale c w).b = max 0 c * w.b := rfl
    have h4 : (Wave.scale c w).L = w.L := by
      unfold Wave.L
      rw [h1, h2]
    rw [h1, h2, h3, h4]
    ring
  have hscale_comass : (Wave.scale c w).comass =
      max 0 c * w.comass := by
    rw [hcomassform, hcomassform]
    have h1 : (Wave.scale c w).left = w.left := rfl
    have h2 : (Wave.scale c w).right = w.right := rfl
    have h3 : (Wave.scale c w).b = max 0 c * w.b := rfl
    have h4 : (Wave.scale c w).L = w.L := by
      unfold Wave.L
      rw [h1, h2]
    rw [h1, h2, h3, h4]
    ring
  have hoppo_mass : w.oppo.mass = w.mass := by
    rw [hform, hform]
    have h1 : w.oppo.left = w.left := rfl
    have h2 : w.oppo.right = w.right := rfl
    have h3 : w.oppo.b = w.b := rfl
    have h4 : w.oppo.L = w.L := by
      unfold Wave.L
      rw [h1, h2]
    rw [h1, h2, h3, h4]
  have hoppo_comass : w.oppo.comass = w.comass := by
    rw [hcomassform, hcomassform]
    have h1 : w.oppo.left = w.left := rfl
    have h2 : w.oppo.right = w.right := rfl
    have h3 : w.oppo.b = w.b := rfl
    have h4 : w.oppo.L = w.L := by
      unfold Wave.L
      rw [h1, h2]
    rw [h1, h2, h3, h4]
  have hstar_mass : (star w).mass = w.comass := rfl
  have hstar_comass : (star w).comass = w.mass := by
    unfold Wave.comass
    rw [star_star]
  have hdelta : (w.biscale x y).δ =
      Real.exp ((x + y) / 2) * w.δ := by
    unfold Wave.δ
    have h3 : (w.biscale x y).b =
        Real.exp ((x + y) / 2) * w.b := rfl
    have h4 : (w.biscale x y).L = w.L := by
      unfold Wave.L
      have h1 : (w.biscale x y).left = w.left + (x - y) := rfl
      have h2 : (w.biscale x y).right = w.right + (x - y) := rfl
      rw [h1, h2]
      ring
    rw [h3, h4]
    ring
  have hpmass_add : ∀ u v : Packet,
      Packet.mass (u + v) = Packet.mass u + Packet.mass v := by
    intro u v
    unfold Packet.mass Packet.fold
    rw [Multiset.map_add, Multiset.sum_add]
  have hpcomass_add : ∀ u v : Packet,
      Packet.comass (u + v) = Packet.comass u + Packet.comass v := by
    intro u v
    unfold Packet.comass Packet.fold
    rw [Multiset.map_add, Multiset.sum_add]
  have hpmass_single : ∀ u : Wave, Packet.mass ({u} : Packet) = u.mass := by
    intro u
    simp [Packet.mass, Packet.fold]
  have hpcomass_single : ∀ u : Wave,
      Packet.comass ({u} : Packet) = u.comass := by
    intro u
    simp [Packet.comass, Packet.fold]
  have hpmass_star : ∀ u : Packet,
      Packet.mass (star u) = Packet.comass u := by
    intro u
    induction u using Multiset.induction with
    | empty => simp [Packet.mass, Packet.comass, Packet.fold]
    | cons a s ih =>
      have hss : star ({a} : Packet) = {star a} := by
        change (Multiset.map (fun w => ({star w} : Packet)) {a}).sum = _
        simp
      rw [← Multiset.singleton_add, star_add, hss, hpmass_add, ih,
        hpcomass_add, hpmass_single, hpcomass_single]
      have hsm : (star a).mass = a.comass := rfl
      rw [hsm]
  have hpcomass_star : ∀ u : Packet,
      Packet.comass (star u) = Packet.mass u := by
    intro u
    induction u using Multiset.induction with
    | empty => simp [Packet.mass, Packet.comass, Packet.fold]
    | cons a s ih =>
      have hss : star ({a} : Packet) = {star a} := by
        change (Multiset.map (fun w => ({star w} : Packet)) {a}).sum = _
        simp
      rw [← Multiset.singleton_add, star_add, hss, hpcomass_add, ih,
        hpmass_add, hpcomass_single, hpmass_single]
      have hsc : (star a).comass = a.mass := by
        unfold Wave.comass
        rw [star_star]
      rw [hsc]
  have hpbiscale_mass : ∀ u : Packet,
      Packet.mass (Packet.biscale x y u) =
        Real.exp y * Packet.mass u := by
    intro u
    induction u using Multiset.induction with
    | empty => simp [Packet.mass, Packet.biscale, Packet.fold]
    | cons a s ih =>
      have hcons : Packet.biscale x y (a ::ₘ s) =
          ({a.biscale x y} : Packet) + Packet.biscale x y s := by
        unfold Packet.biscale Packet.fold
        simp [Multiset.map_cons, Multiset.sum_cons]
      rw [hcons, hpmass_add, ih, hpmass_single, hbiscale_mass]
      have hmasscons : Packet.mass (a ::ₘ s) =
          a.mass + Packet.mass s := by
        rw [← Multiset.singleton_add, hpmass_add, hpmass_single]
      rw [hmasscons]
      ring
  have hpbiscale_comass : ∀ u : Packet,
      Packet.comass (Packet.biscale x y u) =
        Real.exp x * Packet.comass u := by
    intro u
    induction u using Multiset.induction with
    | empty => simp [Packet.comass, Packet.biscale, Packet.fold]
    | cons a s ih =>
      have hcons : Packet.biscale x y (a ::ₘ s) =
          ({a.biscale x y} : Packet) + Packet.biscale x y s := by
        unfold Packet.biscale Packet.fold
        simp [Multiset.map_cons, Multiset.sum_cons]
      rw [hcons, hpcomass_add, ih, hpcomass_single, hbiscale_comass]
      have hcomasscons : Packet.comass (a ::ₘ s) =
          a.comass + Packet.comass s := by
        rw [← Multiset.singleton_add, hpcomass_add, hpcomass_single]
      rw [hcomasscons]
      ring
  have hpmass_nn : ∀ u : Packet, 0 ≤ Packet.mass u := by
    intro u
    induction u using Multiset.induction with
    | empty => simp [Packet.mass, Packet.fold]
    | cons a s ih =>
      rw [← Multiset.singleton_add, hpmass_add, hpmass_single]
      have h1 := hmassnn a
      linarith
  have hpcomass_nn : ∀ u : Packet, 0 ≤ Packet.comass u := by
    intro u
    induction u using Multiset.induction with
    | empty => simp [Packet.comass, Packet.fold]
    | cons a s ih =>
      rw [← Multiset.singleton_add, hpcomass_add, hpcomass_single]
      have h1 := hcomassnn a
      linarith
  refine ⟨hb, hL, hmassnn w, hcomassnn w, hcomass,
    hbiscale_mass w x y, hbiscale_comass w x y, hscale_mass,
    hscale_comass, hoppo_mass, hoppo_comass, hstar_mass, hstar_comass,
    star_star w, hdelta, hpmass_add p q, hpcomass_add p q, ?_, ?_,
    hpmass_star p, hpcomass_star p, hpbiscale_mass p,
    hpbiscale_comass p, hpmass_nn p, hpcomass_nn p⟩
  · simp [Packet.mass, Packet.fold]
  · simp [Packet.comass, Packet.fold]
