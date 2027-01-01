import Conjectures.LanglandsBridges.V3LevelKatoUnitaryWeightTransport

noncomputable section
namespace Bruhat

def low {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V] {H : Subgroup W}
    (len : H → ℕ) (B : H → Module.End ℂ V) (u : V) (n : ℕ) :=
  Submodule.span ℂ {z : V | ∃ w : H, len w < n ∧ z = B w u}

variable {X W S V : Type} [CommGroup X] [Group W] [AddCommGroup V] [Module ℂ V]
  {H : Subgroup W} {J : Type}

theorem shift (q : ℕ) (T : S → Module.End ℂ V) (j : J → S) (p : J → H)
    (len : H → ℕ) (B : H → Module.End ℂ V)
    (hlen : ∀ i w, len (p i * w) = len w + 1 ∨ len (p i * w) + 1 = len w)
    (hmul : ∀ i w, T (j i) * B w = if len (p i * w) = len w + 1 then B (p i * w)
      else (q : ℂ) • B (p i * w) + ((q : ℂ) - 1) • B w)
    (u : V) (n : ℕ) (i : J) (v : V) (hv : v ∈ low len B u n) :
    T (j i) v ∈ low len B u (n + 1) := by
  unfold low at hv
  let L := low len B u (n + 1)
  have mem (w : H) (hw : len w < n + 1) : B w u ∈ L :=
    Submodule.subset_span ⟨w, hw, rfl⟩
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    change (T (j i) * B w) u ∈ L
    have hw' : len (p i * w) < n + 1 := by
      rcases hlen i w with h | h <;> omega
    rw [hmul]
    split
    · exact mem _ hw'
    · exact L.add_mem (L.smul_mem (q : ℂ) (mem _ hw'))
        (L.smul_mem ((q : ℂ) - 1) (mem w (Nat.lt_succ_of_lt hw)))
  | zero => rw [map_zero]; exact L.zero_mem
  | add v w _ _ hv hw => rw [map_add]; exact L.add_mem hv hw
  | smul c v _ hv => rw [map_smul]; exact L.smul_mem c hv

theorem tri (r : W →* MulAut X) (s : S → W) (α : S → X)
    (t : X →* ℂˣ) (q : ℕ) (θ : Representation ℂ X V) (T : S → Module.End ℂ V)
    (j : J → S) (p : J → H) (len : H → ℕ) (B : H → Module.End ℂ V)
    (hs : ∀ i, s i * s i = 1)
    (hc : ∀ i x, ∃ c : X →₀ ℂ, T i * θ x - θ (r (s i) x) * T i =
      c.sum (fun y a => a • θ y))
    (hH : ∀ w : W, w ∈ H ↔ t.comp (r w).toMonoidHom = t)
    (hp : ∀ i, (p i).val = s (j i) ∧ t (α (j i)) = 1)
    (hd : ∀ w : H, w ≠ 1 → ∃ i, len (p i * w) + 1 = len w)
    (hlen : ∀ i w, len (p i * w) = len w + 1 ∨ len (p i * w) + 1 = len w)
    (hB : B 1 = 1)
    (hmul : ∀ i w, T (j i) * B w = if len (p i * w) = len w + 1 then B (p i * w)
      else (q : ℂ) • B (p i * w) + ((q : ℂ) - 1) • B w)
    (u : V) (hu : ∀ x, θ x u = (t x : ℂ) • u) (x : X) (w : H) :
    θ x (B w u) - (t x : ℂ) • B w u ∈ low len B u (len w) := by
  have aux (n : ℕ) : ∀ w : H, len w < n → ∀ x : X,
      θ x (B w u) - (t x : ℂ) • B w u ∈ low len B u (len w) := by
    induction n with
    | zero => exact fun w h => (Nat.not_lt_zero (len w) h).elim
    | succ n ih =>
      intro w hw x
      by_cases e : w = 1
      · subst w
        rw [hB]
        change θ x u - (t x : ℂ) • u ∈ low len B u (len 1)
        rw [hu, sub_self]
        exact Submodule.zero_mem _
      obtain ⟨i, hi⟩ := hd w e
      let w' := p i * w
      have dec : len w' + 1 = len w := hi
      have hn : len w' < n := by omega
      have inv : p i * p i = 1 := by
        apply Subtype.ext
        change (p i).val * (p i).val = 1
        rw [(hp i).1, hs]
      have back : p i * w' = w := by
        unfold w'
        rw [← mul_assoc, inv, one_mul]
      have word : T (j i) * B w' = B w := by
        rw [hmul, ite_eq_left (by rw [back, dec]), back]
      have step : T (j i) (B w' u) = B w u := by
        rw [← mul_apply_eq_comp, word]
      let y := r (s (j i)) x
      have hy : r (s (j i)) y = x := by
        change (r (s (j i)) * r (s (j i))) x = x
        rw [← map_mul, hs, map_one]
        rfl
      have hj : s (j i) ∈ H := by rw [← (hp i).1]; exact (p i).property
      have ht : t y = t x := DFunLike.congr_fun ((hH _).mp hj) x
      have hs' := shift q T j p len B hlen hmul u (len w') i _ (ih w' hn y)
      rw [dec, map_sub, map_smul, step, ht] at hs'
      let L := low len B u (len w)
      have mem (z : X) : θ z (B w' u) ∈ L := by
        have inc : low len B u (len w') ≤ L := by
          apply Submodule.span_mono
          rintro _ ⟨d, hd', rfl⟩
          exact ⟨d, by omega, rfl⟩
        have hb : B w' u ∈ L := Submodule.subset_span ⟨w', by omega, rfl⟩
        have h := L.add_mem (inc (ih w' hn z)) (L.smul_mem (t z : ℂ) hb)
        rw [sub_add_cancel] at h
        exact h
      obtain ⟨c, he⟩ := hc (j i) y
      rw [hy] at he
      have hm : T (j i) (θ y (B w' u)) - θ x (B w u) ∈ L := by
        rw [← step]
        change (T (j i) * θ y - θ x * T (j i)) (B w' u) ∈ L
        rw [he, Finsupp.sum, LinearMap.sum_apply]
        exact L.sum_mem (fun z _ => L.smul_mem (c z) (mem z))
      have h := L.sub_mem hs' hm
      rw [sub_sub_sub_cancel_left] at h
      exact h
  exact aux (len w + 1) w (Nat.lt_succ_self _) x

end Bruhat
end

namespace Rise
variable {H S J V : Type} [Group H] [AddCommGroup V] [Module ℂ V]

theorem positive (q : ℕ) (T : S → Module.End ℂ V)
    (j : J → S) (p : J → H) (l : H → ℕ) (B D : H → Module.End ℂ V) (u : V)
    (hu : u ≠ 0) (hpp : ∀ i, p i * p i = 1)
    (hl : l 1 = 0) (hinv : ∀ w, l w⁻¹ = l w)
    (hd : ∀ w, w ≠ 1 → ∃ i, l (p i * w) + 1 = l w)
    (hs : ∀ i w, l (p i * w) = l w + 1 ∨ l (p i * w) + 1 = l w)
    (hb : B 1 = 1)
    (hm : ∀ i w, T (j i) * B w = if l (p i * w) = l w + 1 then B (p i * w)
      else (q : ℂ) • B (p i * w) + ((q : ℂ) - 1) • B w)
    (hz : ∀ x, D x u = 0)
    (hc : ∀ a i, l (p i * a) = l a + 1 → ∀ w (Q : Module.End ℂ V),
      (∀ z, l z < l w → Q (B z u) = 0) →
      ∃ c : ℝ, 0 < c ∧ Q (D a (T (j i) (B w u))) =
        Q (T (j i) (D (p i * a) (B w u))) + (c : ℂ) • Q (B w u)) :
    ∀ w, ∃ c : ℝ, 0 < c ∧ (D 1 ^ l w) (B w u) = (c : ℂ) • u := by
  have one (w : H) (h : l w = 0) : w = 1 := by
    by_contra hn
    obtain ⟨i,hi⟩ := hd w hn
    omega
  have inv (i : J) : (p i)⁻¹ = p i := inv_eq_of_mul_eq_one_right (hpp i)
  have dec (w : H) (hw : l w ≠ 0) :
      ∃ i v, w = p i * v ∧ l v + 1 = l w := by
    obtain ⟨i,h⟩ := hd w (fun e => hw (e ▸ hl))
    exact ⟨i,p i * w, by rw [← mul_assoc,hpp,one_mul],h⟩
  have sub (n : ℕ) (w a : H) (hw : l w = n) : l (w⁻¹ * a) ≤ l w + l a := by
    induction n generalizing w a with
    | zero => rw [one w hw, inv_one, one_mul, hl, zero_add]
    | succ n ih =>
      obtain ⟨i,v,rfl,hv⟩ := dec w (by omega)
      rw [mul_inv_rev, inv, mul_assoc]
      have h := ih v (p i * a) (by omega)
      have h' := hs i a
      omega
  let P (Q : Module.End ℂ V) (n : ℕ) :=
    (∀ z, l z + 1 < n → Q (B z u) = 0) ∧
    (∀ z, l z + 1 = n → ∃ c : ℝ, 0 ≤ c ∧ Q (B z u) = (c : ℂ) • u)
  have aux (n : ℕ) (w a : H) (hw : l w = n) (ha : l (w⁻¹*a) = l w + l a)
      (Q : Module.End ℂ V) (hq : P Q n) :
      ∃ c : ℝ, 0 ≤ c ∧ Q (D a (B w u)) = (c : ℂ) • u ∧
        (0 < n → (∀ z, l z + 1 = n → Q (B z u) ≠ 0) → 0 < c) := by
    induction n generalizing w a Q with
    | zero =>
      refine ⟨0,le_rfl,?_,by omega⟩
      rw [one w hw, hb, one_apply_eq_self, hz, map_zero, Complex.ofReal_zero, zero_smul]
    | succ n ih =>
      obtain ⟨i,v,rfl,hv⟩ := dec w (by omega)
      have hnv : l v = n := by omega
      rw [mul_inv_rev, inv, mul_assoc] at ha
      have hx := sub n v (p i * a) hnv
      have sy := hs i a
      have hq' : P (Q * T (j i)) n := by
        have he (z : H) : (Q * T (j i)) (B z u) = Q ((T (j i) * B z) u) := rfl
        constructor
        · intro z h
          have hh := hs i z
          rw [he, hm]
          split
          · exact hq.1 _ (by omega)
          · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
              map_add, map_smul, map_smul, hq.1 (p i * z) (by omega),
              hq.1 z (by omega), smul_zero, smul_zero, add_zero]
        · intro z h
          have hh := hs i z
          rw [he, hm]
          split
          · exact hq.2 _ (by omega)
          · refine ⟨0, le_rfl, ?_⟩
            rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
              map_add, map_smul, map_smul, hq.1 (p i * z) (by omega),
              hq.1 z (by omega), smul_zero, smul_zero, add_zero, Complex.ofReal_zero, zero_smul]
      obtain ⟨b,hb0,hbQ,-⟩ := ih v (p i * a) hnv (by omega) _ hq'
      obtain ⟨c,hc0,hcQ⟩ := hc a i (by omega) v Q (fun z h => hq.1 z (by omega))
      obtain ⟨d,hd0,hdQ⟩ := hq.2 v (by omega)
      have ht : B (p i * v) = T (j i) * B v := by
        rw [hm, ite_eq_left hv.symm]
      refine ⟨b+c*d,add_nonneg hb0 (mul_nonneg hc0.le hd0),?_,?_⟩
      · rw [ht, mul_apply_eq_comp, hcQ, ← mul_apply_eq_comp, hbQ, hdQ,
          Complex.ofReal_add, Complex.ofReal_mul, add_smul, mul_smul]
      · intro _ hp
        have dd : d ≠ 0 := by
          intro e
          apply hp v (by omega)
          rw [hdQ, e, Complex.ofReal_zero, zero_smul]
        exact add_pos_of_nonneg_of_pos hb0 (mul_pos hc0 (lt_of_le_of_ne hd0 (Ne.symm dd)))
  have main (n : ℕ) (w : H) (hw : l w = n) :
      ∃ c : ℝ, 0 < c ∧ (D 1 ^ l w) (B w u) = (c : ℂ) • u := by
    induction n using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      cases n with
      | zero =>
        refine ⟨1, one_pos, ?_⟩
        rw [hw, pow_zero, one w hw, hb, one_apply_eq_self, one_apply_eq_self,
          Complex.ofReal_one, one_smul]
      | succ n =>
        let Q := D 1 ^ n
        have kill (z : H) (h : l z < n) : Q (B z u) = 0 := by
          obtain ⟨c,_,hc'⟩ := ih (l z) (by omega) z rfl
          unfold Q
          rw [show n = (n - (l z + 1)) + (1 + l z) by omega, pow_add, pow_add, pow_one,
            mul_apply_eq_comp, mul_apply_eq_comp, hc', map_smul, hz, smul_zero, map_zero]
        have pos (z : H) (h : l z + 1 = n+1) :
            ∃ c : ℝ, 0 < c ∧ Q (B z u) = (c : ℂ) • u := by
          obtain ⟨c,hc',he⟩ := ih (l z) (by omega) z rfl
          exact ⟨c,hc',by unfold Q; rwa [← Nat.succ.inj h]⟩
        have hp : P Q (n+1) := by
          refine ⟨fun z h => kill z (by omega), ?_⟩
          intro z h
          obtain ⟨c,hc',he⟩ := pos z h
          exact ⟨c,hc'.le,he⟩
        obtain ⟨c,_,he,hs'⟩ := aux (n+1) w 1 hw (by rw [mul_one, hinv, hl, add_zero]) Q hp
        refine ⟨c, hs' (by omega) ?_, ?_⟩
        · intro z h
          obtain ⟨d,hd,he'⟩ := pos z h
          rw [he']
          exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne') hu
        · rw [hw, pow_succ, mul_apply_eq_comp]
          exact he
  exact fun w => main (l w) w rfl
end Rise

namespace KatoBruhat

theorem independent {H S J V : Type} [Group H] [AddCommGroup V] [Module ℂ V]
    (q : ℕ) (T : S → Module.End ℂ V) (j : J → S) (p : J → H)
    (len : H → ℕ) (w₀ : H) (B : H → Module.End ℂ V) (N : Module.End ℂ V) (u : V)
    (hpp : ∀ i, p i * p i = 1)
    (hinv : ∀ w : H, len w⁻¹ = len w)
    (hcomp : ∀ w : H, len (w₀ * w⁻¹) + len w = len w₀)
    (hdesc : ∀ w : H, w ≠ 1 → ∃ i, len (p i * w) + 1 = len w)
    (hstep : ∀ i w, len (p i * w) = len w + 1 ∨ len (p i * w) + 1 = len w)
    (hTB : ∀ i w, T (j i) * B w = if len (p i * w) = len w + 1 then B (p i * w)
      else (q : ℂ) • B (p i * w) + ((q : ℂ) - 1) • B w)
    (hu : u ≠ 0) (hNu : N u = 0)
    (hpos : ∀ w : H, ∃ c : ℝ, 0 < c ∧ (N ^ len w) (B w u) = (c : ℂ) • u) :
    LinearIndependent ℂ (fun w : H => B w u) := by
  classical
  have h1 : len 1 = 0 := by
    have h := hcomp 1
    rw [inv_one, mul_one] at h
    omega
  have trivial_len (g : H) (hg : len g = 0) : g = 1 := by
    by_contra h
    obtain ⟨i, hi⟩ := hdesc g h
    omega
  have short (g v : H) (hs : len g + len v < len w₀) : g * v ≠ w₀ := by
    intro he
    have h := hcomp v
    rw [← he, mul_assoc, mul_inv_cancel, mul_one, he] at h
    omega
  have kill (v : H) (hv : v ≠ w₀) : (N ^ len w₀) (B v u) = 0 := by
    have hl : len v < len w₀ := by
      have hc := hcomp v
      by_contra h
      have ht := trivial_len (w₀ * v⁻¹) (by omega)
      apply hv
      calc
        v = (w₀ * v⁻¹) * v := by rw [ht, one_mul]
        _ = w₀ := by rw [mul_assoc, inv_mul_cancel, mul_one]
    obtain ⟨c, _, he⟩ := hpos v
    have hzero : (N ^ (len v + 1)) (B v u) = 0 := by
      rw [pow_succ', mul_apply_eq_comp, he, map_smul, hNu, smul_zero]
    exact Module.End.pow_map_zero_of_le hl hzero
  have hsmul {a : ℂ} {v : V} (ha : a ≠ 0) (hv : v ≠ 0) : a • v ≠ 0 := by
    intro h
    apply hv
    calc
      v = a⁻¹ • (a • v) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = 0 := by rw [h, smul_zero]
  let top := (N ^ len w₀) (B w₀ u)
  have htop : top ≠ 0 := by
    obtain ⟨c, hc, he⟩ := hpos w₀
    unfold top
    rw [he]
    exact hsmul (Complex.ofReal_ne_zero.mpr hc.ne') hu
  -- Left multiplication by a reduced word, followed by the top power of N,
  -- picks out its unique complementary element in the allowed length range.
  have aux (n : ℕ) : ∀ g : H, len g = n → ∃ L : Module.End ℂ V,
      ∀ v : H, len g + len v ≤ len w₀ →
        L (B v u) = if g * v = w₀ then top else 0 := by
    induction n with
    | zero =>
      intro g hg
      have hg1 := trivial_len g hg
      subst g
      refine ⟨N ^ len w₀, ?_⟩
      intro v _
      rw [one_mul]
      by_cases hv : v = w₀
      · rw [ite_eq_left hv, hv]
      rw [ite_eq_right hv]
      exact kill v hv
    | succ n ih =>
      intro g hg
      have hne : g⁻¹ ≠ 1 := by
        intro h
        have := hinv g
        rw [h] at this
        omega
      obtain ⟨i, hi⟩ := hdesc g⁻¹ hne
      have hp : (p i)⁻¹ = p i := inv_eq_of_mul_eq_one_right (hpp i)
      have hgi : len (g * p i) = n := by
        rw [← hinv (g * p i), mul_inv_rev, hp]
        rw [hinv g] at hi
        omega
      obtain ⟨L, hL⟩ := ih (g * p i) hgi
      refine ⟨L * T (j i), ?_⟩
      intro v hv
      have hprod : g * p i * (p i * v) = g * v := by
        rw [mul_assoc, ← mul_assoc (p i), hpp, one_mul]
      have heval : (L * T (j i)) (B v u) = L ((T (j i) * B v) u) := rfl
      rw [heval, hTB]
      rcases hstep i v with ha | hd
      · rw [ite_eq_left ha, hL (p i * v) (by omega), hprod]
      have hl₁ : len (g * p i) + len (p i * v) < len w₀ := by omega
      have hl₂ : len (g * p i) + len v < len w₀ := by omega
      have hvne := short _ _ hl₁
      rw [hprod] at hvne
      rw [ite_eq_right (show len (p i * v) ≠ len v + 1 by omega), ite_eq_right hvne]
      change L ((q : ℂ) • B (p i * v) u + ((q : ℂ) - 1) • B v u) = 0
      rw [map_add, map_smul, map_smul, hL _ hl₁.le, hL _ hl₂.le,
        ite_eq_right (short _ _ hl₁), ite_eq_right (short _ _ hl₂), smul_zero, smul_zero, add_zero]
  apply linearIndependent_iff'.mpr
  intro s a ha w hw
  by_contra hn
  let S' := s.filter fun v => a v ≠ 0
  have hS : S'.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw, hn⟩⟩
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image S' len hS
  obtain ⟨hzs, haz⟩ := Finset.mem_filter.mp hz
  let g := w₀ * z⁻¹
  have hgz : g * z = w₀ := by unfold g; rw [mul_assoc, inv_mul_cancel, mul_one]
  have hlen : len g + len z = len w₀ := hcomp z
  obtain ⟨L, hL⟩ := aux _ g rfl
  have hsum := congrArg L ha
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem z hzs] at hsum
  · rw [map_smul, hL z hlen.le, ite_eq_left hgz] at hsum
    exact hsmul haz htop hsum
  · intro v hv hvz
    rw [map_smul]
    by_cases hzero : a v = 0
    · rw [hzero, zero_smul]
    have hle := hmax v (Finset.mem_filter.mpr ⟨hv, hzero⟩)
    have hg : g * v ≠ w₀ := fun h => hvz (mul_left_cancel (h.trans hgz.symm))
    rw [hL v (by omega), ite_eq_right hg, smul_zero]

end KatoBruhat

open KatoFlag Module

theorem BruhatBound : (by
  classical
  exact
    ∀ (X W S V : Type) [CommGroup X] [Group W] [Finite W]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (r : W →* MulAut X) (s : S → W) (α : S → X)
      (t : X →* ℂˣ) (q : ℕ) (θ : Representation ℂ X V)
      (T : S → Module.End ℂ V) (H : Subgroup W) (J : Type) (j : J → S) (p : J → H)
      (len : H → ℕ) (w₀ : H) (B : H → Module.End ℂ V) (x₀ : X),
    let stable := fun U : Submodule ℂ V =>
      (∀ x, ∀ u ∈ U, θ x u ∈ U) ∧ (∀ i, ∀ u ∈ U, T i u ∈ U)
    let weight := fun v : V => ∀ x, θ x v = (t x : ℂ) • v
    let N := ((t x₀ : ℂ)⁻¹) • θ x₀ - (1 : Module.End ℂ V)
    1 < q → Subgroup.closure (Set.range s) = ⊤ →
    (∀ i, s i * s i = 1) → (∀ i, r (s i) (α i) = (α i)⁻¹) →
    (∀ x, ‖(t x : ℂ)‖ = 1) →
    (∀ i, T i * T i = ((q : ℂ) - 1) • T i + (q : ℂ) • (1 : Module.End ℂ V)) →
    (∀ i, T i * θ (α i) - θ (α i)⁻¹ * T i = ((q : ℂ) - 1) • (θ (α i) + 1)) →
    (∀ i x, (T i * θ x - θ (r (s i) x) * T i) * (1 - θ (α i)⁻¹) =
      ((q : ℂ) - 1) • (θ x - θ (r (s i) x))) →
    (∀ i x, ∃ c : X →₀ ℂ, T i * θ x - θ (r (s i) x) * T i =
      c.sum (fun y a => a • θ y)) →
    (∃ v : V, v ≠ 0 ∧ weight v ∧ ∀ U, stable U → v ∈ U → U = ⊤) →
    (∀ w : W, w ∈ H ↔ t.comp (r w).toMonoidHom = t) →
    (∀ i, (p i).val = s (j i) ∧ t (α (j i)) = 1) →
    len 1 = 0 → (∀ w : H, len w⁻¹ = len w) →
    (∀ w : H, len (w₀ * w⁻¹) + len w = len w₀) →
    (∀ w : H, w ≠ 1 → ∃ i, len (p i * w) + 1 = len w) →
    (∀ i w, len (p i * w) = len w + 1 ∨ len (p i * w) + 1 = len w) →
    B 1 = 1 →
    (∀ i w, T (j i) * B w = if len (p i * w) = len w + 1 then B (p i * w)
      else (q : ℂ) • B (p i * w) + ((q : ℂ) - 1) • B w) →
    (∀ (w : H) i, len (p i * w) = len w + 1 →
      let x := r w.val x₀
      let a := α (j i)
      ∃ n : ℕ, 0 < n ∧ r (s (j i)) x = x * (a ^ n)⁻¹ ∧
        θ x * T (j i) - T (j i) * θ (r (s (j i)) x) =
          ((q : ℂ) - 1) • ∑ k ∈ Finset.range n, θ (x * (a ^ k)⁻¹)) →
    (∀ u : V, u ≠ 0 → weight u →
      (∀ w : H, ∃ c : ℝ, 0 < c ∧ (N ^ len w) (B w u) = (c : ℂ) • u) ∧
      LinearIndependent ℂ (fun w : H => B w u)) →
    (∀ U : Submodule ℂ V, stable U → U ≠ ⊥ → Nat.card W ≤ Module.finrank ℂ U) ∧
    (Module.finrank ℂ V = Nat.card W →
      ∀ U : Submodule ℂ V, stable U → U ≠ ⊥ → U = ⊤)) := by
  classical
  intro X W S V _ _ _ _ _ _ r s α t q θ T H J j p len w₀ B x₀ stable weight N
    hq hg hs ha ht hT hA hB hC hv hH hp _ _ _ hdesc _ hB1 hmul _ hfirst
  -- The empty singular set supplies the weight vectors and the invertible intertwiners.
  let tr := fun (c : X →* ℂˣ) (w : W) => c.comp (r w).toMonoidHom
  let O := Set.range (tr t)
  let D := fun i => T i * (1 - θ (α i)⁻¹) - ((q : ℂ) - 1) • (1 : Module.End ℂ V)
  obtain ⟨hd, hw, _⟩ :=
    Conjectures.LanglandsBridges.V3LevelKatoUnitaryWeightTransport X W S V r s α t q θ T ∅
      hq hg hs ha ht hT hA hB hC (by simp) (by simp) hv
  have tr1 (c) : tr c 1 = c := by ext x; simp [tr]
  have trm (c) (w z : W) : tr (tr c w) z = tr c (w*z) := by
    simp only [tr, map_mul]
    rfl
  have hinv (i : S) (x : X) : r (s i) (r (s i) x) = x := by
    change (r (s i) * r (s i)) x = _
    rw [← map_mul, hs, map_one]
    rfl
  have fo : O.Finite := Set.finite_range _
  have card : Nat.card W ≤ O.ncard * Nat.card H := by
    have : Finite O := fo.to_subtype
    choose a he using (fun c : O => (show ∃ w, tr t w = c.val from c.property))
    let f : O × H → W := fun z => z.2.val * a z.1
    have hsurj : Function.Surjective f := by
      intro w
      let c : O := ⟨tr t w, w, rfl⟩
      have he' : tr t (a c) = tr t w := he c
      have hmem : w * (a c)⁻¹ ∈ H := by
        apply (hH _).mpr
        change tr t (w * (a c)⁻¹) = t
        rw [← trm, ← he', trm, mul_inv_cancel, tr1]
      exact ⟨(c, ⟨_, hmem⟩), inv_mul_cancel_right w (a c)⟩
    simpa only [Nat.card_prod, Nat.card_coe_set_eq] using Nat.card_le_card_of_surjective f hsurj
  suffices lower : ∀ U : Submodule ℂ V, stable U → U ≠ ⊥ → Nat.card W ≤ finrank ℂ U by
    refine ⟨lower, fun e U hu hn => Submodule.eq_top_of_finrank_eq ?_⟩
    exact le_antisymm U.finrank_le (e.le.trans (lower U hu hn))
  intro U hu hn
  obtain ⟨u, huU, hu0, hut⟩ := (hw U hu hn).1 t ⟨1, tr1 t⟩
  -- Maximize a single-weight flag inside U. It is closed under the stabilizer generators.
  let pred := fun n : ℕ => ∃ P : Submodule ℂ V, P ≤ U ∧ KatoFlag.Flag θ {t} P ∧ u ∈ P ∧ finrank ℂ P = n
  let F := (Finset.range (finrank ℂ V + 1)).filter pred
  have memF (P : Submodule ℂ V) (hp : P ≤ U) (hf : KatoFlag.Flag θ {t} P) (huP : u ∈ P) :
      finrank ℂ P ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le P.finrank_le), P, hp, hf, huP, rfl⟩
  have base : KatoFlag.Flag θ {t} (ℂ ∙ u) := by
    simpa using KatoFlag.Flag.step (a := θ) (v := u) (L := {t}) .nil (Set.mem_singleton t)
      (fun x => by simp [hut x])
  have fn : F.Nonempty := ⟨_, memF _ (lineIn huU) base (Submodule.mem_span_singleton_self _)⟩
  obtain ⟨P, hPU, hf, huP, hmax⟩ := (Finset.mem_filter.mp (F.max'_mem fn)).2
  have close (i : J) (v : V) (hvP : v ∈ P) : T (j i) v ∈ P := by
    have hfix : tr t (s (j i)) = t := by
      apply (hH (s (j i))).mp
      rw [← (hp i).1]
      exact (p i).property
    have hplus : KatoFlag.Flag θ {t} (P ⊔ P.map (T (j i))) := by
      apply hf.push hf
      rintro R _ c hc y hy hr
      have hct : c = t := hc
      subst c
      refine ⟨t, Set.mem_singleton t, fun x => ?_⟩
      let z := r (s (j i)) x
      have htx : t z = t x := DFunLike.congr_fun hfix x
      have err : T (j i) (θ z y) - θ x (T (j i) y) ∈ P := by
        obtain ⟨a, he⟩ := hC (j i) z
        have hh : r (s (j i)) z = x := hinv _ _
        rw [hh] at he
        change (T (j i) * θ z - θ x * T (j i)) y ∈ P
        rw [he, Finsupp.sum, LinearMap.sum_apply]
        exact P.sum_mem fun a _ => P.smul_mem _ (hf.stab a y hy)
      have hz : T (j i) (θ z y - (t z : ℂ) • y) ∈ R.map (T (j i)) := ⟨_, hr z, rfl⟩
      rw [map_sub, map_smul, htx] at hz
      have hh := (P ⊔ R.map (T (j i))).sub_mem
        (Submodule.mem_sup_right hz) (Submodule.mem_sup_left err)
      convert hh using 1
      abel
    have hi : P ⊔ P.map (T (j i)) ≤ U := by
      refine sup_le hPU ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hu.2 _ _ (hPU hy)
    have hle : finrank ℂ (P ⊔ P.map (T (j i)) : Submodule ℂ V) ≤ finrank ℂ P := by
      rw [hmax]
      exact F.le_max' _ (memF _ hi hplus (Submodule.mem_sup_left huP))
    have he := Submodule.eq_of_le_of_finrank_le (show P ≤ P ⊔ P.map (T (j i)) from le_sup_left) hle
    exact he.ge (Submodule.mem_sup_right ⟨v, hvP, rfl⟩)
  have hpinv (i : J) : p i * p i = 1 := by
    apply Subtype.ext
    change (p i).val * (p i).val = 1
    rw [(hp i).1, hs]
  have hBmem (w : H) : B w u ∈ P := by
    suffices ∀ n : ℕ, ∀ z : H, len z = n → B z u ∈ P from this _ w rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hz
      by_cases h : z = 1
      · rw [h, hB1]
        exact huP
      obtain ⟨i, hi⟩ := hdesc z h
      have hrev : p i * (p i * z) = z := by rw [← mul_assoc, hpinv, one_mul]
      have hr := hmul i (p i * z)
      rw [hrev, ite_eq_left hi.symm] at hr
      have hh := close i _ (ih (len (p i*z)) (by omega) (p i*z) rfl)
      change (T (j i) * B (p i * z)) u ∈ P at hh
      rwa [hr] at hh
  have hdim : Nat.card H ≤ finrank ℂ P := by
    let _inst : Fintype H := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card]
    have hlin : LinearIndependent ℂ (fun w : H => (⟨B w u, hBmem w⟩ : P)) :=
      LinearIndependent.of_comp P.subtype (hfirst u hu0 hut).2
    exact hlin.fintype_card_le_finrank
  -- Transport the entire flag and sum dimensions over the orbit.
  let good := fun c : X →* ℂˣ => ∃ Q ≤ U, KatoFlag.Flag θ {c} Q ∧ Nat.card H ≤ finrank ℂ Q
  have step (i : S) (c : X →* ℂˣ) (hc : good c) : good (tr c (s i)) := by
    obtain ⟨Q, hQU, hQ, hsize⟩ := hc
    refine ⟨Q.map (D i), ?_, ?_, hsize.trans_eq (imageDim (hd i).1.1 Q).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hyU := hQU hy
      exact U.sub_mem (hu.2 i _ (U.sub_mem hyU (hu.1 _ _ hyU))) (U.smul_mem _ hyU)
    · have hi : ∀ x, D i * θ x = θ (r (s i) x) * D i := (hd i).2.1
      simpa using hQ.push (Q := ⊥) (M := {tr c (s i)}) .nil (D i) (by
        rintro A _ d hd' v _ hr
        obtain rfl : d = c := hd'
        refine ⟨_, Set.mem_singleton _, fun x => Submodule.mem_sup_right ⟨_, hr (r (s i) x), ?_⟩⟩
        rw [map_sub, map_smul]
        change (D i * θ (r (s i) x)) v - _ = _
        rw [hi, hinv]
        rfl)
  let acts := fun w : W => ∀ c, good c → good (tr c w)
  have hm (a b : W) (ha : acts a) (hb : acts b) : acts (a*b) := by
    intro c hc
    rw [← trm]
    exact hb _ (ha c hc)
  have all (w : W) : acts w := by
    have hw' : w ∈ Subgroup.closure (Set.range s) := by rw [hg]; trivial
    suffices acts w ∧ acts w⁻¹ from this.1
    induction hw' using Subgroup.closure_induction with
    | mem w hw' =>
      obtain ⟨i, rfl⟩ := hw'
      rw [inv_eq_of_mul_eq_one_right (hs i)]
      exact ⟨step i, step i⟩
    | one =>
      have e : acts 1 := by intro c hc; rwa [tr1]
      rw [inv_one]
      exact ⟨e, e⟩
    | mul a b _ _ ia ib =>
      rw [mul_inv_rev]
      exact ⟨hm _ _ ia.1 ib.1, hm _ _ ib.2 ia.2⟩
    | inv a _ ia => rw [inv_inv]; exact ia.symm
  obtain ⟨Q, hQU, _, hsize⟩ := KatoFlag.bound (a := θ) (U := U) fo.toFinset (Nat.card H) (by
    intro c hc
    obtain ⟨z, rfl⟩ := fo.mem_toFinset.mp hc
    exact all z t ⟨P, hPU, hf, hdim⟩)
  rw [Set.ncard_eq_toFinset_card O fo] at card
  exact card.trans (hsize.trans (Submodule.finrank_mono hQU))

theorem Conjectures.LanglandsBridges.V3LevelKatoSingularBruhatIndependence : (by
  classical
  exact
    ∀ (X W S V : Type) [CommGroup X] [Group W] [Finite W]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (r : W →* MulAut X) (s : S → W) (α : S → X)
      (t : X →* ℂˣ) (q : ℕ) (θ : Representation ℂ X V)
      (T : S → Module.End ℂ V) (H : Subgroup W) (J : Type) (j : J → S) (p : J → H)
      (len : H → ℕ) (w₀ : H) (B : H → Module.End ℂ V) (x₀ : X),
    let stable := fun U : Submodule ℂ V =>
      (∀ x, ∀ u ∈ U, θ x u ∈ U) ∧ (∀ i, ∀ u ∈ U, T i u ∈ U)
    let weight := fun v : V => ∀ x, θ x v = (t x : ℂ) • v
    let N := ((t x₀ : ℂ)⁻¹) • θ x₀ - (1 : Module.End ℂ V)
    1 < q → Subgroup.closure (Set.range s) = ⊤ →
    (∀ i, s i * s i = 1) → (∀ i, r (s i) (α i) = (α i)⁻¹) →
    (∀ x, ‖(t x : ℂ)‖ = 1) →
    (∀ i, T i * T i = ((q : ℂ) - 1) • T i + (q : ℂ) • (1 : Module.End ℂ V)) →
    (∀ i, T i * θ (α i) - θ (α i)⁻¹ * T i = ((q : ℂ) - 1) • (θ (α i) + 1)) →
    (∀ i x, (T i * θ x - θ (r (s i) x) * T i) * (1 - θ (α i)⁻¹) =
      ((q : ℂ) - 1) • (θ x - θ (r (s i) x))) →
    (∀ i x, ∃ c : X →₀ ℂ, T i * θ x - θ (r (s i) x) * T i =
      c.sum (fun y a => a • θ y)) →
    (∃ v : V, v ≠ 0 ∧ weight v ∧ ∀ U, stable U → v ∈ U → U = ⊤) →
    (∀ w : W, w ∈ H ↔ t.comp (r w).toMonoidHom = t) →
    (∀ i, (p i).val = s (j i) ∧ t (α (j i)) = 1) →
    len 1 = 0 → (∀ w : H, len w⁻¹ = len w) →
    (∀ w : H, len (w₀ * w⁻¹) + len w = len w₀) →
    (∀ w : H, w ≠ 1 → ∃ i, len (p i * w) + 1 = len w) →
    (∀ i w, len (p i * w) = len w + 1 ∨ len (p i * w) + 1 = len w) →
    B 1 = 1 →
    (∀ i w, T (j i) * B w = if len (p i * w) = len w + 1 then B (p i * w)
      else (q : ℂ) • B (p i * w) + ((q : ℂ) - 1) • B w) →
    (∀ (w : H) i, len (p i * w) = len w + 1 →
      let x := r w.val x₀
      let a := α (j i)
      ∃ n : ℕ, 0 < n ∧ r (s (j i)) x = x * (a ^ n)⁻¹ ∧
        θ x * T (j i) - T (j i) * θ (r (s (j i)) x) =
          ((q : ℂ) - 1) • ∑ k ∈ Finset.range n, θ (x * (a ^ k)⁻¹)) →
    (∀ u : V, u ≠ 0 → weight u →
      (∀ w : H, ∃ c : ℝ, 0 < c ∧ (N ^ len w) (B w u) = (c : ℂ) • u) ∧
      LinearIndependent ℂ (fun w : H => B w u)) ∧
    (∀ U : Submodule ℂ V, stable U → U ≠ ⊥ → Nat.card W ≤ Module.finrank ℂ U) ∧
    (Module.finrank ℂ V = Nat.card W →
      ∀ U : Submodule ℂ V, stable U → U ≠ ⊥ → U = ⊤)) := by
  classical
  intro X W S V _ _ _ _ _ _ r s α t q θ T H J j p len w₀ B x₀ stable weight N
    hq gen hs hroot ht hquad hcross hbern hc hv hH hp hl hinv hcomp hd hlen hB hmul hx
  have hpp (i : J) : p i * p i = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, (hp i).1, hs, Subgroup.coe_one]
  let b := (t x₀ : ℂ)
  have bn : b ≠ 0 := (t x₀).ne_zero
  let D := fun a : H => b⁻¹ • θ (r a.val x₀) - (1 : Module.End ℂ V)
  have eD : D 1 = N := by simp [D, N, b]
  have ha (a : H) : (t (r a.val x₀) : ℂ) = b := by
    exact congrArg (fun v : ℂˣ => (v : ℂ)) (DFunLike.congr_fun ((hH _).1 a.property) x₀)
  have first : ∀ u : V, u ≠ 0 → weight u →
      (∀ w : H, ∃ c : ℝ, 0 < c ∧ (N ^ len w) (B w u) = (c : ℂ) • u) ∧
      LinearIndependent ℂ (fun w : H => B w u) := by
    intro u hu hw
    change ∀ x, θ x u = (t x : ℂ) • u at hw
    have hz (a : H) : D a u = 0 := by
      simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hw, ha,
        inv_smul_smul₀ bn, sub_self]
    have pos : ∀ w : H, ∃ c : ℝ, 0 < c ∧ (N ^ len w) (B w u) = (c : ℂ) • u := by
      rw [← eD]
      refine Rise.positive q T j p len B D u hu hpp hl hinv hd hlen hB hmul hz ?_
      intro a i hi w Q hQ
      have htri (x : X) : Q (θ x (B w u)) = (t x : ℂ) • Q (B w u) := by
        have le : Bruhat.low len B u (len w) ≤ LinearMap.ker Q := by
          apply Submodule.span_le.mpr
          rintro z ⟨d,hd',rfl⟩
          exact hQ d hd'
        have eq := le (Bruhat.tri r s α t q θ T j p len B hs hc hH hp hd hlen hB hmul u hw x w)
        rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at eq
        exact eq
      obtain ⟨n,hn,_,e⟩ := hx a i hi
      let f := fun k : ℕ => r a.val x₀ * (α (j i) ^ k)⁻¹
      have hf (k : ℕ) : (t (f k) : ℂ) = b := by
        simp only [f, map_mul, map_inv, map_pow, (hp i).2, one_pow, inv_one, mul_one, ha]
      have htw : r (p i * a).val x₀ = r (s (j i)) (r a.val x₀) := by
        rw [Subgroup.coe_mul, (hp i).1, map_mul]
        rfl
      have hsum : Q ((∑ k ∈ Finset.range n, θ (f k)) (B w u)) =
          (n : ℂ) • b • Q (B w u) := by
        rw [LinearMap.sum_apply, map_sum]
        simp only [htri, hf, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
      have he : D a * T (j i) - T (j i) * D (p i * a) =
          b⁻¹ • (((q : ℂ) - 1) • (∑ k ∈ Finset.range n, θ (f k))) := by
        unfold D
        rw [htw, sub_mul, mul_sub, one_mul, mul_one, sub_sub_sub_cancel_right,
          smul_mul_assoc, mul_smul_comm, ← smul_sub, e]
      have he' := congrArg (fun L : Module.End ℂ V => Q (L (B w u))) he
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub, LinearMap.smul_apply,
        map_smul, hsum] at he'
      refine ⟨((q:ℝ)-1)*n, mul_pos (sub_pos.mpr (by exact_mod_cast hq))
        (by exact_mod_cast hn), ?_⟩
      rw [add_comm, ← sub_eq_iff_eq_add]
      rw [he', Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast,
        Complex.ofReal_one, smul_smul, smul_smul, smul_smul]
      congr 1
      field_simp
    exact ⟨pos, KatoBruhat.independent q T j p len w₀ B N u hpp hinv hcomp hd hlen hmul hu
      (eD ▸ hz 1) pos⟩
  exact ⟨first, BruhatBound X W S V r s α t q θ T H J j p len w₀ B x₀
    hq gen hs hroot ht hquad hcross hbern hc hv hH hp hl hinv hcomp hd hlen hB hmul hx first⟩
