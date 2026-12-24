import Conjectures.Bsd.ClosureC07PrslotTheory.SlotTailJoint

/-!
Elementary prime-window lower bound, crossing maps, slot costs, crossing payment,
and `weak_eval_epi` for `Conjectures.Bsd.ClosureC07PrslotTheory`.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
ST/PNT (theta window), C04/Slot/{Cross,Cost,Pay,MaxRank}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07PrslotTheoryAux

open Filter Topology Real Set
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.RadcomProviders1.Engine

/-! ### Elementary Chebotarev prime window lower bound -/

private def logWindow (n : ℝ) (s : Set ℝ) : Finset Nat.Primes :=
  open scoped Classical in
  if hs : BddAbove s then
    let hfin : {p : Nat.Primes | SeedC07.logPrime p - n ∈ s}.Finite :=
      let ⟨M, hM⟩ := hs
      ((Set.finite_Iic (Nat.floor (Real.exp (n + M)))).preimage
        (f := fun p : Nat.Primes => p.val) (fun _ _ _ _ h => Subtype.ext h)).subset fun p hp => by
        have hle : SeedC07.logPrime p ≤ n + M := by linarith [hM hp]
        exact Nat.le_floor ((Real.exp_log (by exact_mod_cast p.property.pos)).symm.trans_le
          (Real.exp_le_exp.mpr hle))
    hfin.toFinset
  else ∅

private lemma mem_logWindow_local {n : ℝ} {s : Set ℝ} {p : Nat.Primes} (hs : BddAbove s) :
    p ∈ logWindow n s ↔ SeedC07.logPrime p - n ∈ s := by
  classical
  rw [logWindow, dite_eq_left hs]
  exact Set.Finite.mem_toFinset _

private lemma eventually_logWindow_Icc {L U : ℝ} {P : Nat.Primes → Prop}
    (h : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ X : ℝ in atTop, ∀ p ∈ logWindow X (Icc L U), P p := by
  have hfin : {p : Nat.Primes | ¬ P p}.Finite := h
  let bad := hfin.toFinset
  let B : ℝ := if hne : bad.Nonempty then bad.sup' hne (fun p => SeedC07.logPrime p) else 0
  filter_upwards [eventually_ge_atTop (B + 1 - L)] with X hX p hp
  rw [mem_logWindow_local bddAbove_Icc, mem_Icc] at hp
  by_contra hbad
  have hmem : p ∈ bad := hfin.mem_toFinset.mpr hbad
  have hne : bad.Nonempty := ⟨p, hmem⟩
  have hle : SeedC07.logPrime p ≤ B := by
    simp only [B, dite_eq_left hne]
    exact Finset.le_sup' (fun q => SeedC07.logPrime q) hmem
  linarith [hp.1]

private lemma tendsto_logPrime_atTop : Tendsto logPrime cofinite atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  have hfin : {p : Nat.Primes | (p.val : ℝ) ≤ exp r}.Finite :=
    (Set.finite_Iic ⌊exp r⌋₊).preimage (by intro a _ b _ h; exact Subtype.ext h) |>.subset
      fun p hp => (Nat.le_floor_iff (exp_pos r).le).mpr hp
  filter_upwards [hfin.compl_mem_cofinite] with p hp
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp
  have hpos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  exact ((Real.lt_log_iff_exp_lt hpos).mpr hp).le

private lemma theta_sub_eq_sum_logWindow_local (n a b : ℝ) (hab : a ≤ b) :
    Chebyshev.theta (exp (n + b)) - Chebyshev.theta (exp (n + a)) =
      ∑ p ∈ logWindow n (Ioc a b), Real.log p.val := by
  have hxy : exp (n + a) ≤ exp (n + b) := exp_le_exp.mpr (by linarith)
  have hsub :
      (Finset.Ioc 0 ⌊exp (n + a)⌋₊).filter Nat.Prime ⊆
        (Finset.Ioc 0 ⌊exp (n + b)⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy))
  rw [Chebyshev.theta, Chebyshev.theta, ← Finset.sum_sdiff_eq_sub hsub]
  refine (Finset.sum_bij (fun (p : Nat.Primes) _ => (p.val : ℕ)) ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [mem_logWindow_local bddAbove_Ioc, mem_Ioc] at hp
    change a < Real.log p.val - n ∧ Real.log p.val - n ≤ b at hp
    have hpos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    have h1 : ⌊exp (n + a)⌋₊ < p.val :=
      (Nat.floor_lt (exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt hpos).mp (by linarith [hp.1]))
    have h2 : p.val ≤ ⌊exp (n + b)⌋₊ :=
      (Nat.le_floor_iff (exp_pos _).le).mpr ((Real.log_le_iff_le_exp hpos).mp (by linarith [hp.2]))
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨p.property.pos, h2⟩,
      p.property⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc, not_and]
    intro hle _; exact not_lt_of_ge hle.2 h1
  · intro p₁ _ p₂ _ heq; exact Subtype.ext heq
  · intro q hq
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_filter,
      Finset.mem_Ioc] at hq
    refine ⟨(⟨q, hq.1.2⟩ : Nat.Primes), ?_, rfl⟩
    apply (mem_logWindow_local bddAbove_Ioc).mpr
    rw [mem_Ioc]
    have hgt : ⌊exp (n + a)⌋₊ < q := by
      by_contra hle; exact hq.2 ⟨⟨hq.1.1.1, not_lt.mp hle⟩, hq.1.2⟩
    have hpos : (0 : ℝ) < q := by exact_mod_cast hq.1.2.pos
    change a < Real.log q - n ∧ Real.log q - n ≤ b
    exact ⟨by linarith [(Real.lt_log_iff_exp_lt hpos).mpr ((Nat.floor_lt (exp_pos _).le).mp hgt)],
           by linarith [(Real.log_le_iff_le_exp hpos).mpr ((Nat.le_floor_iff (exp_pos _).le).mp hq.1.1.2)]⟩
  · intro _ _; rfl

private lemma tendsto_theta_window_local (a b : ℝ) :
    Tendsto (fun n : ℝ => (Chebyshev.theta (exp (n + b)) - Chebyshev.theta (exp (n + a))) / exp n)
      atTop (𝓝 (exp b - exp a)) := by
  have hlim (c : ℝ) :
      Tendsto (fun n : ℝ => (Chebyshev.theta (exp (n + c)) / exp (n + c)) * exp c)
        atTop (𝓝 (exp c)) := by
    have hshift : Tendsto (fun n : ℝ => exp (n + c)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
    simpa only [one_mul, Function.comp_def] using
      (Chebyshev.tendsto_theta_div_atTop.comp hshift).mul_const (exp c)
  refine ((hlim b).sub (hlim a)).congr fun n => ?_
  rw [exp_add n b, exp_add n a]
  have hn := exp_ne_zero n
  have ha := exp_ne_zero a
  have hb := exp_ne_zero b
  field_simp

lemma pWeight_window_lower (L U r : ℝ) (hLU : L < U) (hr : r < U - L) :
    ∀ᶠ X : ℝ in atTop, r ≤ ∑ p ∈ logWindow X (Icc L U), pWeight p := by
  have hgap : 0 < U - L := sub_pos.mpr hLU
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) * (1 - exp (-(U - L) / N))) atTop (𝓝 (U - L)) := by
    have h0 : HasDerivAt (fun t : ℝ => 1 - exp (-t)) 1 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        ((Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg) using 1
      · rfl
      · norm_num
    have hslope := h0.tendsto_slope_zero_right
    have ht : Tendsto (fun N : ℕ => (U - L) / (N : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        ((eventually_gt_atTop 0).mono fun N hN => div_pos hgap (Nat.cast_pos.mpr hN))
    have hc := (hslope.comp ht).const_mul (U - L)
    simp only [mul_one, Function.comp_def, smul_eq_mul, neg_zero, exp_zero, sub_self, sub_zero] at hc
    refine hc.congr' ((eventually_gt_atTop 0).mono fun N hN => ?_)
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hD : U - L ≠ 0 := hgap.ne'
    dsimp only
    rw [zero_add, ← neg_div]
    field_simp
  obtain ⟨N, hN_pos, hN_gt⟩ := ((eventually_gt_atTop 0).and (hlim.eventually (lt_mem_nhds hr))).exists
  let Δ := (U - L) / (N : ℝ)
  have hΔ : 0 < Δ := div_pos hgap (Nat.cast_pos.mpr hN_pos)
  let t (k : ℕ) : ℝ := L + k * Δ
  have hN_gt' : r < (N : ℝ) * (1 - exp (-Δ)) := by simpa only [Δ, neg_div] using hN_gt
  have hstep (k : ℕ) :
      ∀ᶠ X : ℝ in atTop,
        (1 - exp (-Δ)) - ((N : ℝ) * (1 - exp (-Δ)) - r) / (N : ℝ) ≤
          ∑ p ∈ logWindow X (Ioc (t k) (t (k + 1))), pWeight p := by
    have hε : 0 < ((N : ℝ) * (1 - exp (-Δ)) - r) / (N : ℝ) :=
      div_pos (sub_pos.mpr hN_gt') (Nat.cast_pos.mpr hN_pos)
    have ht_lim : Tendsto (fun X : ℝ =>
        exp (-(t (k + 1))) *
          ((Chebyshev.theta (exp (X + t (k + 1))) - Chebyshev.theta (exp (X + t k))) / exp X))
        atTop (𝓝 (1 - exp (-Δ))) := by
      have h := (tendsto_theta_window_local (t k) (t (k + 1))).const_mul (exp (-(t (k + 1))))
      have heq : exp (-(t (k + 1))) * (exp (t (k + 1)) - exp (t k)) = 1 - exp (-Δ) := by
        rw [mul_sub, ← exp_add, ← exp_add, neg_add_cancel, exp_zero]
        congr 2; simp only [t, Nat.cast_add, Nat.cast_one]; ring
      rwa [heq] at h
    filter_upwards [ht_lim.eventually (le_mem_nhds (sub_lt_self _ hε))] with X hX
    refine hX.trans ?_
    rw [theta_sub_eq_sum_logWindow_local X (t k) (t (k + 1)) (by simp [t]; linarith),
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [mem_logWindow_local bddAbove_Ioc, mem_Ioc] at hp
    change t k < Real.log p.val - X ∧ Real.log p.val - X ≤ t (k + 1) at hp
    rw [pWeight, SeedC07.logPrime]
    have hpos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    have hle_exp : (p.val : ℝ) ≤ exp (X + t (k + 1)) :=
      (Real.log_le_iff_le_exp hpos).mp (by linarith [hp.2])
    have hl_nn : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
    have hinv : exp (-(t (k + 1))) * (exp X)⁻¹ ≤ (p.val : ℝ)⁻¹ := by
      have heq : exp (-(t (k + 1))) * (exp X)⁻¹ = (exp (X + t (k + 1)))⁻¹ := by
        rw [exp_add, mul_inv, mul_comm, exp_neg]
      rw [heq]
      exact (inv_le_inv₀ (exp_pos _) hpos).mpr hle_exp
    calc exp (-(t (k + 1))) * (Real.log p.val / exp X)
        = Real.log p.val * (exp (-(t (k + 1))) * (exp X)⁻¹) := by ring
      _ ≤ Real.log p.val * (p.val : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv hl_nn
      _ = Real.log p.val / p.val := by rw [div_eq_mul_inv]
  filter_upwards [eventually_all.mpr fun k : Fin N => hstep k.val] with X hX
  have hsub : (Finset.univ : Finset (Fin N)).biUnion
      (fun k => logWindow X (Ioc (t k.val) (t (k.val + 1)))) ⊆ logWindow X (Icc L U) := by
    intro p hp
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hp
    rw [mem_logWindow_local bddAbove_Ioc, mem_Ioc] at hk
    rw [mem_logWindow_local bddAbove_Icc, mem_Icc]
    have h0 : L ≤ t k.val := by simp [t]; exact mul_nonneg (Nat.cast_nonneg _) hΔ.le
    have h1 : t (k.val + 1) ≤ U := by
      simp only [t, Δ]; push_cast
      have hk' : (k.val + 1 : ℝ) ≤ N := by exact_mod_cast k.isLt
      calc L + (k.val + 1 : ℝ) * ((U - L) / N)
          ≤ L + N * ((U - L) / N) := by gcongr
        _ = U := by rw [mul_div_cancel₀ _ (by exact_mod_cast hN_pos.ne')]; ring
    exact ⟨h0.trans hk.1.le, hk.2.trans h1⟩
  have hdisj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      (fun k => logWindow X (Ioc (t k.val) (t (k.val + 1)))) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun p hpi hpj => ?_
    rw [mem_logWindow_local bddAbove_Ioc, mem_Ioc] at hpi hpj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have : t (i.val + 1) ≤ t j.val := by
        simp only [t]; push_cast
        have : (i.val + 1 : ℝ) ≤ j.val := by exact_mod_cast hlt
        nlinarith
      linarith [hpi.2, hpj.1]
    · have : t (j.val + 1) ≤ t i.val := by
        simp only [t]; push_cast
        have : (j.val + 1 : ℝ) ≤ i.val := by exact_mod_cast hlt
        nlinarith
      linarith [hpj.2, hpi.1]
  have hsum_le : ∑ k : Fin N, ∑ p ∈ logWindow X (Ioc (t k.val) (t (k.val + 1))), pWeight p ≤
      ∑ p ∈ logWindow X (Icc L U), pWeight p := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => (pWeight_pos p).le
  refine le_trans ?_ hsum_le
  have hsum_lb := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hX k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lb
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  have : (N : ℝ) * ((1 - exp (-Δ)) - ((N : ℝ) * (1 - exp (-Δ)) - r) / (N : ℝ)) = r := by
    field_simp; ring
  rwa [this] at hsum_lb

/-! ### Crossing maps (`C04/Slot/Cross`) -/

section CrossAndCost
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}

private def redRadial (v : W.Place) (d : ℝ) (X : W.C.Radial) : W.C.Radial where
  obj w := v.red d (X.obj w)
  arr e := v.redArr d (X.arr e)

private lemma redRadial_laws (v : W.Place) (d : ℝ) {X : W.C.Radial}
    (hx : X.RadialLaws P) : (redRadial v d X).RadialLaws P where
  valid e := redArr_on v (hx.valid e)
  rad_self hp u := by
    change v.redArr d (X.rad _ u u) = (v.red d (X.obj u)).id
    rw [hx.rad_self hp u, redArr_id]
  rad_comp hp _ _ _ hu hv := by
    change Arr.comp (v.redArr d (X.rad _ _ _)) (v.redArr d (X.rad _ _ _)) = v.redArr d (X.rad _ _ _)
    rw [← redArr_comp v d ((hx.valid.rad _ _ _).tgt.trans (hx.valid.rad _ _ _).src.symm),
      hx.rad_comp hp hu hv]
  rad_comm p q _ _ _ _ diff := by
    change Arr.comp (v.redArr d (X.rad q _ _)) (v.redArr d (X.rad p _ _)) =
      Arr.comp (v.redArr d (X.rad p _ _)) (v.redArr d (X.rad q _ _))
    rw [← redArr_comp v d ((hx.valid.rad p _ _).tgt.trans (hx.valid.rad q _ _).src.symm),
      ← redArr_comp v d ((hx.valid.rad q _ _).tgt.trans (hx.valid.rad p _ _).src.symm),
      hx.rad_comm p q diff]
  rad_zero h := by
    change v.redArr d (X.rad _ _ _) = (v.red d _).zero (v.red d _)
    rw [hx.rad_zero h, redArr_zero_arr]

private lemma isCross_res (h : F.RFLaws P) (p : Nat.Primes) (d : ℝ) {A B : Box} (a : A ≤ B) :
    F.IsCross p d B A fun w => (W.place (some p)).redArr d (F.res B A w) where
  on w := redArr_on _ (h.valid.res B A w)
  eval w := by
    rw [← redArr_comp _ d ((h.valid.eval B w).tgt.trans (h.valid.res B A w).src.symm),
      h.res_eval a w]
  rad q s t := by
    rw [← redArr_comp _ d (((h.valid.slot B).rad q s t).tgt.trans (h.valid.res B A t).src.symm),
      (h.res_hom B A).rad q s t,
      redArr_comp _ d ((h.valid.res B A s).tgt.trans ((h.valid.slot A).rad q s t).src.symm)]

private lemma isCross_comp {p : Nat.Primes} {d : ℝ} {A B C : Box} {m m' : ℝ → W.C.Arr}
    (h : F.IsCross p d B A m) (h' : F.IsCross p d C B m') :
    F.IsCross p d C A fun w => Arr.comp (m w) (m' w) where
  on w := (h.on w).comp (h'.on w)
  eval w := by rw [Arr.comp_assoc, h'.eval, h.eval]
  rad q s t := by
    rw [Arr.comp_assoc, h'.rad, ← Arr.comp_assoc, h.rad, Arr.comp_assoc]

private lemma weak_exists_isCross (h : F.WeakRF P) {p : Nat.Primes} (hp : p ∈ P)
    {d : ℝ} (hd : 0 ≤ d) {B A : Box} (x : Box.Cross p d B A) :
    ∃ m, F.IsCross p d B A m := by
  have ex_of_ker {C : Box}
      (hk : ∀ᶠ w in atTop,
        ((W.place (some p)).redArr d (F.eval C w)).ker ≤
          ((W.place (some p)).redArr d (F.eval A w)).ker) :
      ∃ m, F.IsCross p d C A m := by
    obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
    have hiso : IsIsoRad (redRadial (W.place (some p)) d (F.slot A)) q :=
      fun u v huv => h.other A hp hq ne.symm huv d hd
    have hke : (redRadial (W.place (some p)) d F.tape).IsHom
        (redRadial (W.place (some p)) d (F.slot C))
        (fun w => (W.place (some p)).redArr d (F.eval C w)) :=
      Table.isHom_radial (fun w => redArr_on _ (h.valid.eval C w)) fun q' u v => by
        change Arr.comp ((W.place (some p)).redArr d (F.eval C v))
            ((W.place (some p)).redArr d (F.tape.rad q' u v)) =
          Arr.comp ((W.place (some p)).redArr d ((F.slot C).rad q' u v))
            ((W.place (some p)).redArr d (F.eval C u))
        rw [← redArr_comp _ d ((h.valid.tape.rad ..).tgt.trans (h.valid.eval C v).src.symm),
          ← redArr_comp _ d ((h.valid.eval C u).tgt.trans ((h.valid.slot C).rad ..).src.symm),
          (h.eval_hom C).rad q' u v]
    have hfe : (redRadial (W.place (some p)) d F.tape).IsHom
        (redRadial (W.place (some p)) d (F.slot A))
        (fun w => (W.place (some p)).redArr d (F.eval A w)) :=
      Table.isHom_radial (fun w => redArr_on _ (h.valid.eval A w)) fun q' u v => by
        change Arr.comp ((W.place (some p)).redArr d (F.eval A v))
            ((W.place (some p)).redArr d (F.tape.rad q' u v)) =
          Arr.comp ((W.place (some p)).redArr d ((F.slot A).rad q' u v))
            ((W.place (some p)).redArr d (F.eval A u))
        rw [← redArr_comp _ d ((h.valid.tape.rad ..).tgt.trans (h.valid.eval A v).src.symm),
          ← redArr_comp _ d ((h.valid.eval A u).tgt.trans ((h.valid.slot A).rad ..).src.symm),
          (h.eval_hom A).rad q' u v]
    obtain ⟨m, hm, ev⟩ := isIsoRad_factor hiso
      (redRadial_laws _ d (h.slot_laws C)) (redRadial_laws _ d (h.slot_laws A))
      hke hfe (period_eventually_epi_red_eval h.toPeriodRF hp C hd) hk
    exact ⟨m, hm.on, ev, hm.rad⟩
  rcases x.factor with le | ⟨C, le, a⟩
  · exact ⟨_, isCross_res h.toRFLaws p d le⟩
  · obtain ⟨m, hm⟩ := ex_of_ker (h.crossing hp hd a)
    exact ⟨_, isCross_comp hm (isCross_res h.toRFLaws p d le)⟩

/-! ### Slot costs (`C04/Slot/Cost`) -/

private lemma qdeg_diff_mem {A B : W.C.Ob} {f : W.C.Arr}
    (on : Arr.On f A B) (e : (W.η.arr f).Epi) (a : W.Bundle A) {Y : W.G.Cut} (b : W.Reg B Y) :
    (W.d B - W.deg B Y) - (W.d A - W.deg A ((W.η.arr f).comap Y)) ∈ Set.Icc 0 (cohLoss W f) := by
  have hxy : (W.η.arr f).map (W.η.ob A).full = (W.η.ob B).full := by
    rw [Arr.map_full (by rw [W.η.src_arr, on.src]), e.im, W.η.tgt_arr, on.tgt]
  have eq : (W.d B - W.deg B Y) - (W.d A - W.deg A ((W.η.arr f).comap Y)) =
      cohCutLoss W f (W.η.ob A).full Y := by
    rw [cutLoss_eq on, inf_of_le_right (by rw [← on.src, ← W.η.src_arr]; exact (W.η.arr f).comap_le_full Y),
      hxy, sup_of_le_left b.le, deg_full, deg_full]
    abel
  rw [eq, ← cutLoss_full_bot on b.bundle]
  exact ⟨cutLoss_nonneg on (bundle_reg_full a) b,
    cutLoss_le_of_split on (bundle_reg_full a) (bundle_reg_bot b.bundle) b bot_le
      (by rw [hxy, sup_bot_eq]; exact b.le)⟩

private lemma base_reg_evalKer (h : F.BaseRF P) (B : Box) (w : ℝ) :
    W.Reg (F.T w) (F.evalKer B w) :=
  bundle_reg_ker (h.bundle_T w) (h.valid.eval B w).src

private lemma base_defect_eq_loss (h : F.BaseRF P) {B : Box} {w : ℝ}
    (e : (W.η.arr (F.eval B w)).Epi) : F.defect B w = cohLoss W (F.eval B w) := by
  rw [loss_of_eta_epi (h.valid.eval B w) e, (h.tape.neutral w).eq, sub_zero, add_comm]
  rfl

private lemma base_deg_S_le (h : F.BaseRF P) {B : Box} {w : ℝ}
    (e : (W.η.arr (F.eval B w)).Epi) {Y : W.G.Cut} (hy : W.Reg (F.S B w) Y) :
    W.deg (F.S B w) Y ≤ W.d (F.S B w) := by
  have h1 := (qdeg_diff_mem (h.valid.eval B w) e (h.bundle_T w) hy).1
  have h2 := (h.tape.neutral w).le (reg_comap hy (h.bundle_T w) (h.valid.eval B w))
  have h3 := (h.tape.neutral w).eq
  linarith

private lemma sharp_deg_cut_le_period (h : F.SharpRF P) {B : Box} {p : Nat.Primes} (hp : p ∈ P)
    {w : ℝ} (hw : B.h * logPrime p ≤ w) {Y : W.G.Cut} (hy : W.Reg (F.S B w) Y) :
    W.deg (F.S B w) Y ≤ W.d (F.S B (B.h * logPrime p)) + w * B.nuHi * len Y := by
  let u := B.h * logPrime p
  have s := h.sharp B hp hw
  have hy' := isogeny_reg_comap s.toIsogeny hy
  have move' := isogeny_map_comap s.toIsogeny hy.toHost
  have main := (sharp_deg_interval s (bundle_reg_bot s.source) hy' bot_le
    (Arr.map_bot _) move').2
  rw [W.place_weight, one_mul, bundle_deg_bot s.source, bundle_deg_bot s.target,
    sub_zero, sub_zero, Cut.len_bot, sub_zero,
    ← s.generic.1.len_map (by rw [W.η.src_arr, s.on.src]; exact hy'.le), move'] at main
  have hdeg := base_deg_S_le h.toBaseRF (period_epi_eval h.toPeriodRF hp le_rfl) hy'
  have hhd : B.highDepth p (w - u) = w * B.nuHi := by
    change (w - B.h * logPrime p + B.h * logPrime p) * B.nuHi = w * B.nuHi
    rw [sub_add_cancel]
  rw [hhd] at main
  linarith

/-! ### Crossing payment (`C04/Slot/Pay`) -/

private lemma weak_pay_cross (h : F.WeakRF P) {w : ℝ} {X : W.G.Cut} (hx : W.Reg (F.T w) X)
    {B A : Box} (le : X ≤ F.evalKer B w)
    {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d) (c : Box.Cross p d B A) :
    d * len ((W.η.arr (F.eval A w)).map X) ≤
      placeTotalCutDefect (W.place (some p)) (F.eval A w) X ⊥ := by
  obtain ⟨m, hm⟩ := weak_exists_isCross h hp hd c
  have zero : (W.η.arr (F.eval B w)).map X = ⊥ :=
    (Arr.map_eq_bot_iff (by rw [W.η.src_arr, (h.valid.eval B w).src]; exact hx.le)).mpr le
  have vanish := dom_map_spec (hx.dom (W.place (some p))) hd
    ((bundle_reg_bot (h.bundle_S B w)).dom (W.place (some p))) (h.valid.eval B w) zero.le
  rw [spec_bot _ hd (h.bundle_S B w), le_bot_iff] at vanish
  refine le_trans ?_ (cutDefect_le_total (W.place (some p)) (h.valid.eval A w) hx
    (bundle_reg_bot (h.bundle_S A w)) hd)
  rw [cutDefect_eq _ d (h.valid.eval A w), W.place_weight, one_mul,
    ← hm.eval w, Arr.map_comp, vanish, Arr.map_bot, spec_bot _ hd (h.bundle_S A w), gap_eq]
  simp [Charge.gap]

private lemma weak_eval_cutLoss_le (h : F.WeakRF P) {w : ℝ} {X : W.G.Cut} (hx : W.Reg (F.T w) X)
    (A : Box) :
    cohCutLoss W (F.eval A w) X ⊥ ≤
      -W.deg (F.T w) X + W.deg (F.S A w) ((W.η.arr (F.eval A w)).map X) := by
  rw [cutLoss_eq (h.valid.eval A w), sup_bot_eq, Arr.comap_bot,
    bundle_deg_bot (h.bundle_S A w)]
  have k := (h.tape.neutral w).le (reg_inf hx (base_reg_evalKer h.toBaseRF A w))
  change W.deg (F.T w) (X ⊓ (W.η.arr (F.eval A w)).ker) ≤ 0 at k
  linarith

private lemma weak_thin_cut (h : F.WeakRF P) {w : ℝ} (hw : 0 < w) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, ∀ A : Box, A.h < h₀ →
      ∀ Y, W.Reg (F.S A w) Y →
      W.deg (F.S A w) Y ≤ A.nuLo * (w * len Y + C * A.mass * (A.ell + A.allowance)) := by
  obtain ⟨p, hp⟩ := P.exists_mem
  have nn : 0 ≤ F.ρ := by
    have := r_nonneg W (F.T 1)
    rwa [h.rank_T, max_eq_left zero_le_one, mul_one] at this
  have h1le_aux (B : Box) : 1 ≤ Real.log (2 / B.ell) := by
    have hl := B.ell_pos
    have hu := B.ell_le
    rw [← Real.exp_le_exp, Real.exp_log (div_pos (by norm_num) hl)]
    have he := Real.exp_le_two_add_div_two_sub (x := 1) (by norm_num) (by norm_num)
    norm_num at he
    rw [le_div_iff₀ hl]
    nlinarith
  obtain ⟨K, hK, b⟩ := (by
    obtain ⟨K, hb⟩ := h.bound
    exact ⟨max K 0, le_max_right .., fun B u => (hb B u).trans (by
      have hv : 0 ≤ B.vol := B.vol_nonneg
      have ha_nn : 0 ≤ B.allowance := mul_nonneg B.h_nonneg (zero_le_one.trans (h1le_aux B))
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left K 0) ha_nn))
        (mul_nonneg nn hv))⟩ :
    ∃ K : ℝ, 0 ≤ K ∧ F.Bound K)
  have lp := SeedC07.logPrime_pos p
  let M := max w (SeedC07.logPrime p + K)
  have wM : w ≤ M := le_max_left ..
  have lM : SeedC07.logPrime p + K ≤ M := le_max_right ..
  refine ⟨w / SeedC07.logPrime p, by positivity, 2 * F.ρ * M, fun A ha Y y => ?_⟩
  have hy : len Y ≤ F.ρ * A.mass := by
    rw [← h.rank_S A w]; exact len_mono y.le
  have yn := Y.len_nonneg
  have h1le : 1 ≤ Real.log (2 / A.ell) := h1le_aux A
  have h_le_all : A.h ≤ A.allowance := by
    unfold Box.allowance; exact le_mul_of_one_le_right A.h_nonneg h1le
  have an : 0 ≤ A.allowance := A.h_nonneg.trans h_le_all
  have e : A.h * logPrime p + K * A.allowance ≤ A.allowance * M := calc
    A.h * logPrime p + K * A.allowance
        ≤ A.allowance * logPrime p + K * A.allowance := by gcongr
    _ = A.allowance * (logPrime p + K) := by ring
    _ ≤ A.allowance * M := by gcongr
  apply (sharp_deg_cut_le_period h.toSharpRF hp ((lt_div_iff₀ lp).mp ha).le y).trans
  calc W.d (F.S A (A.h * logPrime p)) + w * A.nuHi * len Y
      ≤ F.ρ * (2 * A.nuLo * A.mass) * (A.allowance * M) +
          w * (A.nuLo * (1 + 2 * A.ell)) * len Y := by
        apply add_le_add
        · apply (b A (A.h * SeedC07.logPrime p)).trans
          have hv := box_vol_le_two_mul A
          have hm : 0 ≤ A.mass := mul_nonneg A.h_nonneg A.ell_pos.le
          have h1 : 0 ≤ A.h * SeedC07.logPrime p + K * A.allowance := by
            linarith [mul_nonneg A.h_nonneg lp.le, mul_nonneg hK an]
          have h2 : 0 ≤ F.ρ * (2 * A.nuLo * A.mass) :=
            mul_nonneg nn (mul_nonneg (mul_nonneg (by norm_num) A.nuLo_pos.le) hm)
          gcongr
        · gcongr; exact (band_nuHi_lt A.band).le
    _ = A.nuLo * (w * len Y + 2 * A.ell * w * len Y +
          2 * F.ρ * A.mass * A.allowance * M) := by ring
    _ ≤ A.nuLo * (w * len Y + 2 * A.ell * M * (F.ρ * A.mass) +
          2 * F.ρ * A.mass * A.allowance * M) := by
        have hnu : 0 ≤ A.nuLo := A.nuLo_pos.le
        have h2e : 0 ≤ 2 * A.ell := mul_nonneg (by norm_num) A.ell_pos.le
        have h2em : 0 ≤ 2 * A.ell * M := mul_nonneg h2e (hw.le.trans wM)
        gcongr
    _ = A.nuLo * (w * len Y + 2 * F.ρ * M * A.mass * (A.ell + A.allowance)) := by ring

/-! ### MaxRank (`C04/Slot/MaxRank`) -> `weak_eval_epi` -/

open Classical in
private def mrPlaces (P : GoodSet) : Places Nat.Primes Unit where
  P := logPrime
  price p := if p ∈ P then pWeight p else 0
  step _ := id

private lemma mrWindows (P : GoodSet) : Windows (mrPlaces P) := by
  intro a b L U r h hr
  simp only [Fintype.card_unique, Nat.cast_one, div_one] at hr
  filter_upwards [(pWeight_window_lower L U r h hr),
    eventually_logWindow_Icc (L := L) (U := U) P.eventually_mem] with X sum good
  refine ⟨logWindow X (Icc L U), fun p hp => ?_, sum.trans ?_⟩
  · obtain ⟨l, u⟩ := (mem_logWindow_local bddAbove_Icc).mp hp
    refine ⟨Subsingleton.elim .., ?_⟩
    change SeedC07.logPrime p ∈ Icc (X + L) (X + U)
    exact ⟨by linarith, by linarith⟩
  · exact (Finset.sum_congr rfl fun p hp => by simp [mrPlaces, good p hp]).le

private abbrev MRSpace (F : W.C.RF) (w : ℝ) :=
  OrderDual (Set.Iic (W.η.ob (F.T w)).full)

private def mrVal {F : W.C.RF} {w : ℝ} (x : MRSpace F w) : W.G.Cut :=
  (OrderDual.ofDual x).val

private def mrSize (F : W.C.RF) (w : ℝ) (x : MRSpace F w) : ℝ :=
  W.r (F.T w) - len (mrVal x)

private lemma mrGain {F : W.C.RF} {w : ℝ} (x y : MRSpace F w) :
    mrSize F w (x ⊔ y) - mrSize F w y = gap (mrVal y) (mrVal x) := by
  rw [mrSize, mrSize, gap_eq, inf_comm, show mrVal (x ⊔ y) = mrVal x ⊓ mrVal y from rfl]
  ring

private def mrPkt (h : F.WeakRF P) (w : ℝ) (A : Box) (_ : Unit) : MRSpace F w :=
  OrderDual.toDual ⟨F.evalKer A w, (base_reg_evalKer h.toBaseRF A w).le⟩

private lemma mrSpanVal (h : F.WeakRF P) {w : ℝ} {ι : Type} [Fintype ι]
    (B : ι → Box) (b : ι → Unit) :
    mrVal (Finset.univ.sup fun i => mrPkt h w (B i) (b i)) = (W.η.arr (F.joint B w)).ker := by
  let y := Finset.univ.sup fun i => mrPkt h w (B i) (b i)
  have iff := ker_arr_joint_iff h.valid B w
  obtain ⟨hy, sub⟩ := (iff _).mp le_rfl
  apply le_antisymm
  · exact (iff _).mpr ⟨(OrderDual.ofDual y).property, fun i =>
      show mrPkt h w (B i) (b i) ≤ y from
        Finset.le_sup (f := fun j => mrPkt h w (B j) (b j)) (Finset.mem_univ i)⟩
  · exact show y ≤ OrderDual.toDual ⟨_, hy⟩ from Finset.sup_le fun i _ => sub i

private lemma mrSpanSize (h : F.WeakRF P) {w : ℝ} {ι : Type} [Fintype ι]
    (B : ι → Box) (b : ι → Unit) :
    mrSize F w (Finset.univ.sup fun i => mrPkt h w (B i) (b i)) =
      len (W.η.arr (F.joint B w)) := by
  rw [mrSize, mrSpanVal, sub_eq_iff_eq_add, ← rk_eta, ← (F.joint_on B w).src, ← W.η.src_arr,
    Arr.len_add_ker]

private lemma mrPays (h : F.WeakRF P) {w : ℝ} (hw : 0 < w) {ι : Type} [Fintype ι]
    (B : ι → Box) (b : ι → Unit) :
    Pays (mrPlaces P) w (mrSize F w) (mrPkt h w) B b := by
  let Y := Finset.univ.sup fun i => mrPkt h w (B i) (b i)
  have hy : W.Reg (F.T w) (mrVal Y) := by
    unfold Y; rw [mrSpanVal]; exact bundle_reg_ker (h.bundle_T w) (F.joint_on B w).src
  obtain ⟨h₀, pos, C, thin⟩ := weak_thin_cut h hw
  refine ⟨h₀, pos, C, -W.deg (F.T w) (mrVal Y), fun A a hA s H matchings => ?_⟩
  have gain_eq : mrSize F w (mrPkt h w A a ⊔ Y) - mrSize F w Y =
      len ((W.η.arr (F.eval A w)).map (mrVal Y)) := by
    rw [mrGain, Arr.len_map (by rw [W.η.src_arr, (h.valid.eval A w).src]; exact hy.le)]
    rfl
  dsimp only
  rw [gain_eq, Finset.mul_sum]
  apply le_trans (?_ : _ ≤ cohCutLoss W (F.eval A w) (mrVal Y) ⊥)
    ((weak_eval_cutLoss_le h hy A).trans (add_le_add le_rfl (thin A hA _
      (reg_map hy (h.bundle_S A w) (h.valid.eval A w)))))
  have cop : Pairwise fun p q : Nat.Primes => (W.place (some p)).Coprime (W.place (some q)) :=
    fun _ _ ne => W.coprime (by simpa)
  have on := h.valid.eval A w
  have bot := bundle_reg_bot (h.bundle_S A w)
  refine le_trans (Finset.sum_le_sum fun p hp => ?_)
    (sum_totalCutDefect_le (fun p : Nat.Primes => W.place (some p)) cop on hy bot s)
  by_cases good : p ∈ P
  · obtain ⟨i, ⟨cross, lt, _⟩, hei⟩ := matchings p hp
    have incl : mrVal Y ≤ F.evalKer (B i) w :=
      show mrPkt h w (B i) (b i) ≤ Y from
        Finset.le_sup (f := fun j => mrPkt h w (B j) (b j)) (Finset.mem_univ i)
    apply le_trans _ (weak_pay_cross h hy incl good (boxWindowDepth_nonneg lt.le p)
      (cross_boxWindow lt.le (mem_boxWindow.mpr cross)))
    rw [hei, show (mrPlaces P).price p = pWeight p by simp [mrPlaces, good], boxWindowDepth]
    exact le_of_eq (by ring)
  · rw [show (mrPlaces P).price p = 0 by simp [mrPlaces, good], mul_zero, mul_zero]
    exact totalCutDefect_nonneg (W.place (some p)) on hy bot

private lemma mrSupUnit {κ : Type} {L : Type*} [Fintype κ] [SemilatticeSup L] [OrderBot L]
    (g : κ → Unit → L) :
    (Finset.univ.sup fun q : κ × Unit => g q.1 q.2) = Finset.univ.sup fun i => g i () :=
  le_antisymm
    (Finset.sup_le fun q _ => Finset.le_sup (f := fun i => g i ()) (Finset.mem_univ q.1))
    (Finset.sup_le fun i _ => Finset.le_sup (f := fun q : κ × Unit => g q.1 q.2) (Finset.mem_univ (i, ())))

private lemma mrPeriod (h : F.WeakRF P) {w : ℝ} (hw : 0 < w) {p : Nat.Primes} (hp : p ∈ P) :
    Period F.ρ w (mrSize F w) (mrPkt h w) (logPrime p) := by
  intro x κ _ f part
  let B i := (f i).box (w / logPrime p)
  have hp' := SeedC07.logPrime_pos p
  have pr : Box.Period p (w / SeedC07.logPrime p) B :=
    ⟨⟨x, part⟩, fun _ => max_eq_left (by positivity)⟩
  have iso := period_iso_period h.toBaseRF hp pr
  rw [div_mul_cancel₀ _ hp'.ne'] at iso
  rw [mrSupUnit (fun i => mrPkt h w (B i)), mrSpanSize h B (fun _ => ()),
    iso.1.len_eq, W.η.src_arr, (F.joint_on B w).src,
    rk_eta, h.rank_T, max_eq_left hw.le]
  simp

private lemma mrPaid (h : F.WeakRF P) {w : ℝ} (hw : 0 < w) :
    Paid (mrPlaces P) F.ρ w (mrSize F w) (mrPkt h w) where
  rho_nonneg := by
    have := r_nonneg W (F.T 1)
    rwa [h.rank_T, max_eq_left zero_le_one, mul_one] at this
  width_pos := hw
  bot := sub_self _
  mono _ _ e := sub_le_sub_left (len_mono e) _
  diminishing x y z e := by
    rw [mrGain, mrGain, gap_eq_sup, gap_eq_sup]
    exact sub_le_sub (len_mono (sup_le_sup e le_rfl)) le_rfl
  bound x := by
    rw [mrSize, h.rank_T, max_eq_left hw.le]
    simpa using sub_le_self (F.ρ * w) (mrVal x).len_nonneg
  packet_le A a := by
    let f := W.η.arr (F.eval A w)
    have on : Arr.On f (W.η.ob (F.T w)) (W.η.ob (F.S A w)) :=
      ⟨by rw [W.η.src_arr, (h.valid.eval A w).src], by rw [W.η.tgt_arr, (h.valid.eval A w).tgt]⟩
    change W.r (F.T w) - len f.ker ≤ F.ρ * A.mass
    rw [← rk_eta, ← on.src, ← f.len_add_ker, add_sub_cancel_right, ← h.rank_S A w,
      ← rk_eta, ← on.tgt]
    exact f.len_le_tgt
  periods r :=
    let ⟨p, hp, gt⟩ := (P.eventually_mem.and
      (tendsto_logPrime_atTop.eventually (eventually_ge_atTop r))).exists
    ⟨_, gt, mrPeriod h hw hp⟩
  pays := mrPays h hw

lemma weak_eval_epi (h : F.WeakRF P) {B : Box} {w : ℝ} (hw : B.mass ≤ w) :
    (W.η.arr (F.eval B w)).Epi := by
  have hlen : len (W.η.arr (F.joint (fun _ : Unit => B) w)) =
      F.ρ * min (max w 0) B.mass := by
    rcases le_or_gt w 0 with hw0 | hw0
    · have hm_nn : 0 ≤ B.mass := mul_nonneg B.h_nonneg B.ell_pos.le
      have hi := (W.η.arr (F.joint (fun _ : Unit => B) w)).len_le_src
      rw [W.η.src_arr, (F.joint_on _ w).src, rk_eta, h.rank_T, max_eq_right hw0, mul_zero] at hi
      rw [max_eq_right hw0, min_eq_left hm_nn, mul_zero]
      exact le_antisymm hi (Cut.len_nonneg _)
    · rw [← mrSpanSize h (fun _ : Unit => B) (fun _ => ()), max_eq_left hw0.le]
      simpa using engineThmInst.full (mrWindows P) (mrPaid h hw0)
        (fun _ : Unit => B) (fun _ => ()) (by simp [Pairwise])
  have hje : (W.η.arr (F.joint (fun _ : Unit => B) w)).Epi := by
    refine Arr.epi_of_le ?_
    rw [W.η.tgt_arr, (F.joint_on _ w).tgt, rk_eta, r_stack (F.slots (fun _ : Unit => B) w)]
    change ∑ _ : Unit, W.r (F.S B w) ≤ _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul, h.rank_S B w,
      hlen, min_eq_right (hw.trans (le_max_left ..))]
    exact le_rfl
  exact epi_arr_eval_of_joint h.valid hje ()

end CrossAndCost

end Conjectures.Bsd.ClosureC07PrslotTheoryAux
