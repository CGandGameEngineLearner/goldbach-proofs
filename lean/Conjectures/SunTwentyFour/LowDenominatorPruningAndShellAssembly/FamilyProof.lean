import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.ReciprocalSum
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.SlotInterpolation

noncomputable section
open Polynomial Finset GoldbachDesk.Hayes Function Module
open scoped Classical
namespace SunLow

section FrobeniusDescent

variable {q : ℕ} [Fact q.Prime]

lemma pow_prime_pow_add (n : ℕ) (x y : Clo q) :
    (x + y) ^ (q ^ n) = x ^ (q ^ n) + y ^ (q ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    exact (frobenius (Clo q) q).map_add _ _

lemma zmod_pow_prime_pow (n : ℕ) (c : ZMod q) : c ^ (q ^ n) = c := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, ZMod.pow_card]

lemma frobenius_iterate_apply (n : ℕ) (z : Clo q) :
    (frobenius (Clo q) q)^[n] z = z ^ (q ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, pow_succ, pow_mul]
    rfl

def fixPow (q n : ℕ) [Fact q.Prime] : Submodule (ZMod q) (Clo q) :=
  { carrier := {z : Clo q | z ^ (q ^ n) = z}, add_mem' := fun {x y} hx hy => by
      change (x + y) ^ (q ^ n) = x + y
      rw [pow_prime_pow_add, hx, hy]
    zero_mem' := by
      change (0 : Clo q) ^ (q ^ n) = 0
      exact zero_pow (pow_ne_zero n (Fact.out : q.Prime).ne_zero)
    smul_mem' := fun c {x} hx => by
      change (c • x) ^ (q ^ n) = c • x
      rw [Algebra.smul_def, mul_pow, ← map_pow, zmod_pow_prime_pow, hx] }

lemma fixPow_finiteDimensional_and_finrank (n : ℕ) (hn : 0 < n) :
    FiniteDimensional (ZMod q) (fixPow q n) ∧ Module.finrank (ZMod q) (fixPow q n) = n := by
  let E := GaloisField q n
  let _ : Fintype E := Fintype.ofFinite E
  let e : E →ₐ[ZMod q] Clo q := IsAlgClosed.lift
  have hc : Fintype.card E = q ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card q n hn.ne'
  have hmem : ∀ x : E, e x ∈ fixPow q n := by
    intro x
    change (e x) ^ (q ^ n) = e x
    rw [← map_pow, ← hc, FiniteField.pow_card]
  have hsurj : ∀ y : fixPow q n, ∃ x : E, e x = y.val := by
    intro y
    exact fixed_image e y.val (by rw [hc]; exact y.property)
  let eqv : E ≃ₗ[ZMod q] fixPow q n :=
    { toFun := fun x => ⟨e x, hmem x⟩
      map_add' := fun x y => Subtype.ext (map_add e x y)
      map_smul' := fun c x => Subtype.ext (by simp [Algebra.smul_def])
      invFun := fun y => Classical.choose (hsurj y)
      left_inv := fun x => e.injective (Classical.choose_spec (hsurj ⟨e x, hmem x⟩))
      right_inv := fun y => Subtype.ext (Classical.choose_spec (hsurj y)) }
  have hfinE : FiniteDimensional (ZMod q) E :=
    ⟨⟨(Finset.univ : Finset E), by rw [Finset.coe_univ]; exact Submodule.span_univ⟩⟩
  have hfinFix : FiniteDimensional (ZMod q) (fixPow q n) := eqv.finiteDimensional
  refine ⟨hfinFix, ?_⟩
  rw [← eqv.finrank_eq]
  have hcard : Fintype.card E = q ^ Module.finrank (ZMod q) E := by
    rw [Module.card_eq_pow_finrank (K := ZMod q), ZMod.card q]
  exact Nat.pow_right_injective (Fact.out : q.Prime).one_lt (hcard.symm.trans hc)

lemma finrank_fixPow (n : ℕ) (hn : 0 < n) :
    Module.finrank (ZMod q) (fixPow q n) = n :=
  (fixPow_finiteDimensional_and_finrank n hn).2

lemma step_mem_orbit {G : (ZMod q)[X]} {b : ZMod q} (P : Point G b) :
    step P ∈ (orbitModel G b).orbit P := by
  change step P ∈ cyc step P
  rw [cyc_mem step P (periodic P), mem_periodicOrbit_iff (periodic P)]
  exact ⟨1, rfl⟩

lemma count_step_eq {G : (ZMod q)[X]} {b : ZMod q} {r : ℕ} {D : Multiset (Point G b)}
    (hD : D ∈ (orbitModel G b).divisors r) (P : Point G b) :
    D.count (step P) = D.count P :=
  (((orbitModel G b).memD r D).mp hD).2 P (step P) (step_mem_orbit P) |>.symm

lemma step_mem_toFinset {G : (ZMod q)[X]} {b : ZMod q} {r : ℕ} {D : Multiset (Point G b)}
    (hD : D ∈ (orbitModel G b).divisors r) {P : Point G b} (hP : P ∈ D.toFinset) :
    step P ∈ D.toFinset := by
  rw [Multiset.mem_toFinset, ← Multiset.count_pos, count_step_eq hD]
  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP)

def stepSlot {G : (ZMod q)[X]} {b : ZMod q} {r : ℕ} {D : Multiset (Point G b)}
    (hD : D ∈ (orbitModel G b).divisors r) (s : Slot D) : Slot D :=
  ⟨⟨step s.1.val, step_mem_toFinset hD s.1.property⟩,
   ⟨s.2.val, by rw [count_step_eq hD]; exact s.2.isLt⟩⟩

def wFix {G : (ZMod q)[X]} {b : ZMod q} {r : ℕ} {D : Multiset (Point G b)}
    (hD : D ∈ (orbitModel G b).divisors r) :
    Submodule (ZMod q) (Slot D → Clo q) :=
  { carrier := {w | ∀ s : Slot D, frobenius (Clo q) q (w s) = w (stepSlot hD s)}, add_mem' := fun {w₁ w₂} h₁ h₂ s => by
      simp only [Pi.add_apply, map_add, h₁ s, h₂ s]
    zero_mem' := fun s => by simp
    smul_mem' := fun c {w} hw s => by
      have hfc : frobenius (Clo q) q (algebraMap (ZMod q) (Clo q) c) =
          algebraMap (ZMod q) (Clo q) c :=
        RingHom.congr_fun frobenius_comp_algebraMap c
      simp only [Pi.smul_apply, Algebra.smul_def, map_mul, hfc, hw s] }

lemma wFix_iterate {G : (ZMod q)[X]} {b : ZMod q} {r : ℕ} {D : Multiset (Point G b)}
    (hD : D ∈ (orbitModel G b).divisors r) (w : wFix hD) (k : ℕ) (s : Slot D) :
    w.val ((stepSlot hD)^[k] s) = (w.val s) ^ (q ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ← w.property, ih, pow_succ, pow_mul]
    rfl

lemma stepSlot_iterate_fst {G : (ZMod q)[X]} {b : ZMod q} {r : ℕ} {D : Multiset (Point G b)}
    (hD : D ∈ (orbitModel G b).divisors r) (k : ℕ) (s : Slot D) :
    ((stepSlot hD)^[k] s).1.val = step^[k] s.1.val ∧ ((stepSlot hD)^[k] s).2.val = s.2.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact ⟨congrArg step ih.1, ih.2⟩

lemma finrank_wFix_and_finite {G : (ZMod q)[X]} {b : ZMod q} {r : ℕ} {D : Multiset (Point G b)}
    (hD : D ∈ (orbitModel G b).divisors r) :
    FiniteDimensional (ZMod q) (wFix hD) ∧ Module.finrank (ZMod q) (wFix hD) = r := by
  let U := orbitModel G b
  let Orbs : Finset (Finset (Point G b)) := D.toFinset.image U.orbit
  have hrep_ex : ∀ O : {O // O ∈ Orbs}, ∃ P ∈ D.toFinset, U.orbit P = O.val :=
    fun O => mem_image.mp O.property
  let rep : {O // O ∈ Orbs} → Point G b := fun O => Classical.choose (hrep_ex O)
  have hrep_mem : ∀ O : {O // O ∈ Orbs}, rep O ∈ D.toFinset :=
    fun O => (Classical.choose_spec (hrep_ex O)).1
  have hrep_orb : ∀ O : {O // O ∈ Orbs}, U.orbit (rep O) = O.val :=
    fun O => (Classical.choose_spec (hrep_ex O)).2
  let per : {O // O ∈ Orbs} → ℕ := fun O => minimalPeriod step (rep O)
  have hper_pos : ∀ O : {O // O ∈ Orbs}, 0 < per O :=
    fun O => minimalPeriod_pos_of_mem_periodicPts (periodic (rep O))
  have hper_eq : ∀ O : {O // O ∈ Orbs}, O.val.card = per O := fun O => by
    rw [← hrep_orb O]; exact cyc_card step (rep O)
  let Target := ∀ O : {O // O ∈ Orbs}, Fin (D.count (rep O)) → fixPow q (per O)
  have hslot_eq : ∀ (s₁ s₂ : Slot D), s₁.1.val = s₂.1.val → s₁.2.val = s₂.2.val → s₁ = s₂ := by
    rintro ⟨⟨p₁, hp₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨j₂, hj₂⟩⟩ hp hj
    dsimp only at hp hj
    subst hp
    subst hj
    rfl
  have hto_mem : ∀ (w : wFix hD) (O : {O // O ∈ Orbs}) (j : Fin (D.count (rep O))),
      w.val ⟨⟨rep O, hrep_mem O⟩, j⟩ ∈ fixPow q (per O) := by
    intro w O j
    change (w.val ⟨⟨rep O, hrep_mem O⟩, j⟩) ^ (q ^ per O) = w.val ⟨⟨rep O, hrep_mem O⟩, j⟩
    rw [← wFix_iterate hD w (per O) ⟨⟨rep O, hrep_mem O⟩, j⟩]
    refine congrArg w.val (hslot_eq _ _ ?_ ?_)
    · rw [(stepSlot_iterate_fst hD (per O) _).1]
      exact iterate_minimalPeriod (f := step) (x := rep O)
    · exact (stepSlot_iterate_fst hD (per O) _).2
  have hidx_ex : ∀ P : {P // P ∈ D.toFinset},
      let O : {O // O ∈ Orbs} := ⟨U.orbit P.val, mem_image_of_mem _ P.property⟩
      ∃ k < per O, step^[k] (rep O) = P.val := by
    intro P O
    have hP_in : P.val ∈ U.orbit (rep O) := by
      rw [hrep_orb O]; exact U.self P.val
    obtain ⟨k, hk, hkeq⟩ := mem_image.mp hP_in
    exact ⟨k, mem_range.mp hk, hkeq⟩
  let idx : {P // P ∈ D.toFinset} → ℕ := fun P => Classical.choose (hidx_ex P)
  have hidx_lt : ∀ P : {P // P ∈ D.toFinset},
      idx P < per ⟨U.orbit P.val, mem_image_of_mem _ P.property⟩ :=
    fun P => (Classical.choose_spec (hidx_ex P)).1
  have hidx_eq : ∀ P : {P // P ∈ D.toFinset},
      step^[idx P] (rep ⟨U.orbit P.val, mem_image_of_mem _ P.property⟩) = P.val :=
    fun P => (Classical.choose_spec (hidx_ex P)).2
  have hcount_rep : ∀ P : {P // P ∈ D.toFinset},
      D.count P.val = D.count (rep ⟨U.orbit P.val, mem_image_of_mem _ P.property⟩) := by
    intro P
    let O : {O // O ∈ Orbs} := ⟨U.orbit P.val, mem_image_of_mem _ P.property⟩
    have hmem : P.val ∈ U.orbit (rep O) := by rw [hrep_orb O]; exact U.self P.val
    exact (((U.memD r D).mp hD).2 (rep O) P.val hmem).symm
  let invFunRaw : Target → (Slot D → Clo q) := fun g s =>
    let O : {O // O ∈ Orbs} := ⟨U.orbit s.1.val, mem_image_of_mem _ s.1.property⟩
    (g O ⟨s.2.val, by rw [← hcount_rep s.1]; exact s.2.isLt⟩).val ^ (q ^ idx s.1)
  have hinv_mem : ∀ g : Target, invFunRaw g ∈ wFix hD := by
    intro g s
    let O : {O // O ∈ Orbs} := ⟨U.orbit s.1.val, mem_image_of_mem _ s.1.property⟩
    let s' := stepSlot hD s
    let O' : {O // O ∈ Orbs} := ⟨U.orbit s'.1.val, mem_image_of_mem _ s'.1.property⟩
    have hOeq : O' = O := Subtype.ext (U.same s.1.val (step s.1.val) (step_mem_orbit s.1.val))
    have hstep_eq : step^[idx s.1 + 1] (rep O) = s'.1.val := by
      rw [iterate_succ_apply', hidx_eq s.1]; rfl
    have hstep_eq' : step^[idx s'.1] (rep O) = s'.1.val := by
      have := hidx_eq s'.1
      rwa [show (⟨U.orbit s'.1.val, mem_image_of_mem _ s'.1.property⟩ : {O // O ∈ Orbs}) = O from hOeq] at this
    have hlt' : idx s'.1 < per O := by
      have := hidx_lt s'.1
      rwa [show (⟨U.orbit s'.1.val, mem_image_of_mem _ s'.1.property⟩ : {O // O ∈ Orbs}) = O from hOeq] at this
    have hlt : idx s.1 < per O := hidx_lt s.1
    have hval_eq : invFunRaw g s' =
        (g O ⟨s.2.val, by rw [← hcount_rep s.1]; exact s.2.isLt⟩).val ^ (q ^ idx s'.1) := by
      dsimp only [invFunRaw]
      have harg : (⟨U.orbit s'.1.val, mem_image_of_mem _ s'.1.property⟩ : {O // O ∈ Orbs}) = O := hOeq
      have hcast : ∀ (O₁ O₂ : {O // O ∈ Orbs}) (h : O₁ = O₂) (j₁ : Fin (D.count (rep O₁)))
          (j₂ : Fin (D.count (rep O₂))), j₁.val = j₂.val → (g O₁ j₁).val = (g O₂ j₂).val := by
        rintro O₁ _ rfl ⟨a, ha⟩ ⟨b, hb⟩ hab
        dsimp only at hab; subst hab; rfl
      exact congrArg (· ^ (q ^ idx s'.1))
        (hcast _ O harg _ ⟨s.2.val, by rw [← hcount_rep s.1]; exact s.2.isLt⟩ rfl)
    rw [hval_eq]
    dsimp only [invFunRaw]
    change ((g O ⟨s.2.val, _⟩).val ^ (q ^ idx s.1)) ^ q = _
    rw [← pow_mul, ← pow_succ]
    by_cases hwrap : idx s.1 + 1 < per O
    · have hk : idx s.1 + 1 = idx s'.1 :=
        (iterate_eq_iterate_iff_of_lt_minimalPeriod hwrap hlt').mp (hstep_eq.trans hstep_eq'.symm)
      rw [hk]
    · have htop : idx s.1 + 1 = per O := by omega
      have h0 : step^[0] (rep O) = s'.1.val := by
        rw [← hstep_eq, htop, iterate_minimalPeriod]; rfl
      have hk : 0 = idx s'.1 :=
        (iterate_eq_iterate_iff_of_lt_minimalPeriod (hper_pos O) hlt').mp (h0.trans hstep_eq'.symm)
      rw [htop, ← hk, pow_zero, pow_one]
      exact (g O ⟨s.2.val, _⟩).property
  let eqv : wFix hD ≃ₗ[ZMod q] Target :=
    { toFun := fun w O j => ⟨w.val ⟨⟨rep O, hrep_mem O⟩, j⟩, hto_mem w O j⟩
      map_add' := fun w₁ w₂ => by ext O j; rfl
      map_smul' := fun c w => by ext O j; rfl
      invFun := fun g => ⟨invFunRaw g, hinv_mem g⟩
      left_inv := fun w => by
        apply Subtype.ext
        ext s
        dsimp only [invFunRaw]
        let O : {O // O ∈ Orbs} := ⟨U.orbit s.1.val, mem_image_of_mem _ s.1.property⟩
        let s0 : Slot D := ⟨⟨rep O, hrep_mem O⟩, ⟨s.2.val, by rw [← hcount_rep s.1]; exact s.2.isLt⟩⟩
        rw [← wFix_iterate hD w (idx s.1) s0]
        refine congrArg w.val (hslot_eq _ _ ?_ ?_)
        · rw [(stepSlot_iterate_fst hD (idx s.1) s0).1]
          exact hidx_eq s.1
        · exact (stepSlot_iterate_fst hD (idx s.1) s0).2
      right_inv := fun g => by
        ext O j
        dsimp only [invFunRaw]
        let P0 : {P // P ∈ D.toFinset} := ⟨rep O, hrep_mem O⟩
        have hO0 : (⟨U.orbit P0.val, mem_image_of_mem _ P0.property⟩ : {O // O ∈ Orbs}) = O :=
          Subtype.ext (hrep_orb O)
        have hidx0 : idx P0 = 0 := by
          have heq := hidx_eq P0
          rw [hO0] at heq
          have hlt0 := hidx_lt P0
          rw [hO0] at hlt0
          exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hlt0 (hper_pos O)).mp heq
        have harg : ∀ (O₁ O₂ : {O // O ∈ Orbs}) (h : O₁ = O₂) (j₁ : Fin (D.count (rep O₁)))
            (j₂ : Fin (D.count (rep O₂))), j₁.val = j₂.val → (g O₁ j₁).val = (g O₂ j₂).val := by
          rintro O₁ _ rfl ⟨a, ha⟩ ⟨b, hb⟩ hab
          dsimp only at hab; subst hab; rfl
        rw [hidx0, pow_zero, pow_one]
        exact harg _ O hO0 _ j rfl }
  have hfin_target : FiniteDimensional (ZMod q) Target := by
    have : ∀ O : {O // O ∈ Orbs}, FiniteDimensional (ZMod q) (fixPow q (per O)) :=
      fun O => (fixPow_finiteDimensional_and_finrank (per O) (hper_pos O)).1
    infer_instance
  have hfin_wFix : FiniteDimensional (ZMod q) (wFix hD) := eqv.symm.finiteDimensional
  refine ⟨hfin_wFix, ?_⟩
  have hrank_target : Module.finrank (ZMod q) Target =
      ∑ O : {O // O ∈ Orbs}, D.count (rep O) * per O := by
    have : ∀ O : {O // O ∈ Orbs}, FiniteDimensional (ZMod q) (fixPow q (per O)) :=
      fun O => (fixPow_finiteDimensional_and_finrank (per O) (hper_pos O)).1
    rw [Module.finrank_pi_fintype]
    refine sum_congr rfl fun O _ => ?_
    rw [Module.finrank_pi_fintype, finrank_fixPow (per O) (hper_pos O)]
    simp [Finset.sum_const, smul_eq_mul]
  rw [eqv.finrank_eq, hrank_target]
  have hsum_orbs : ∑ O : {O // O ∈ Orbs}, D.count (rep O) * per O =
      ∑ O ∈ Orbs, ∑ P ∈ O, D.count P := by
    rw [← Finset.sum_coe_sort Orbs (fun O => ∑ P ∈ O, D.count P)]
    refine sum_congr rfl fun O _ => ?_
    have hconst : ∀ P ∈ O.val, D.count P = D.count (rep O) := fun P hP => by
      have hP' : P ∈ U.orbit (rep O) := by rwa [hrep_orb O]
      exact (((U.memD r D).mp hD).2 (rep O) P hP').symm
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul, hper_eq O, mul_comm]
  rw [hsum_orbs]
  have hdisj : (Orbs : Set (Finset (Point G b))).PairwiseDisjoint id := by
    intro O₁ h₁ O₂ h₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hP₁ hP₂
    obtain ⟨x₁, _, rfl⟩ := mem_image.mp h₁
    obtain ⟨x₂, _, rfl⟩ := mem_image.mp h₂
    exact hne ((U.same x₁ P hP₁).symm.trans (U.same x₂ P hP₂))
  have hbiu : Orbs.biUnion id = D.toFinset := by
    ext P
    rw [mem_biUnion]
    constructor
    · rintro ⟨O, hO, hP⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hO
      rw [Multiset.mem_toFinset, ← Multiset.count_pos]
      rw [← (((U.memD r D).mp hD).2 x P hP)]
      exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
    · intro hP
      exact ⟨U.orbit P, mem_image_of_mem _ hP, U.self P⟩
  have hsum_biu := Finset.sum_biUnion (s := Orbs) (t := id) (f := fun P => D.count P) hdisj
  dsimp only [id] at hsum_biu
  rw [← hsum_biu, hbiu, Multiset.toFinset_sum_count_eq D]
  exact ((U.memD r D).mp hD).1

lemma evalSlot_frobenius_equivariant {G : (ZMod q)[X]} {b : ZMod q}
    (h3 : 3 < q) (hb : b ≠ 0) {r d : ℕ} {D : Multiset (Point G b)}
    (hD : D ∈ (orbitModel G b).divisors r) (u : BoxCoeffs (Clo q) d) (s : Slot D) :
    frobenius (Clo q) q (evalSlot G b D (rowPoly u) s) =
      evalSlot G b D (rowPoly (mapBox (frobenius (Clo q) q) u)) (stepSlot hD s) := by
  simp only [evalSlot, LinearMap.coe_mk, AddHom.coe_mk, stepSlot]
  rw [← PowerSeries.coeff_map, map_sum]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [map_mul, map_pow, map_branchTranslate, rowPoly_map,
    qBranch_map (frobenius (Clo q) q) (clo_four_ne_zero h3)
      (point_eval_ne_zero hb s.1.val) (point_mem_fibreRoots hb s.1.val),
    curveF_map_frobenius]
  rfl

def baseSlotMap {G : (ZMod q)[X]} {b : ZMod q}
    (h3 : 3 < q) (hb : b ≠ 0) {r d : ℕ} {D : Multiset (Point G b)}
    (hD : D ∈ (orbitModel G b).divisors r) :
    Params q d →ₗ[ZMod q] wFix hD where
  toFun v :=
    ⟨evalSlot G b D (rowPoly (mapBox (algebraMap (ZMod q) (Clo q)) v)), fun s => by
      rw [evalSlot_frobenius_equivariant h3 hb hD]
      have hbox : mapBox (frobenius (Clo q) q) (mapBox (algebraMap (ZMod q) (Clo q)) v) =
          mapBox (algebraMap (ZMod q) (Clo q)) v := by
        ext j i
        exact RingHom.congr_fun frobenius_comp_algebraMap (v j i)
      rw [hbox]⟩
  map_add' v₁ v₂ := by
    apply Subtype.ext
    have hbox : mapBox (algebraMap (ZMod q) (Clo q)) (v₁ + v₂) =
        mapBox (algebraMap (ZMod q) (Clo q)) v₁ + mapBox (algebraMap (ZMod q) (Clo q)) v₂ := by
      ext j i; exact map_add _ _ _
    have hrow : rowPoly (mapBox (algebraMap (ZMod q) (Clo q)) (v₁ + v₂)) =
        rowPoly (mapBox (algebraMap (ZMod q) (Clo q)) v₁) +
          rowPoly (mapBox (algebraMap (ZMod q) (Clo q)) v₂) := by
      rw [hbox, ← boxMap_rowPoly, ← boxMap_rowPoly, ← boxMap_rowPoly, map_add]
    exact (congrArg (evalSlot G b D) hrow).trans (map_add _ _ _)
  map_smul' c v := by
    apply Subtype.ext
    have hbox : mapBox (algebraMap (ZMod q) (Clo q)) (c • v) =
        (algebraMap (ZMod q) (Clo q) c) • mapBox (algebraMap (ZMod q) (Clo q)) v := by
      ext j i; exact map_mul _ _ _
    have hrow : rowPoly (mapBox (algebraMap (ZMod q) (Clo q)) (c • v)) =
        (algebraMap (ZMod q) (Clo q) c) • rowPoly (mapBox (algebraMap (ZMod q) (Clo q)) v) := by
      rw [hbox, ← boxMap_rowPoly, ← boxMap_rowPoly, LinearMap.map_smul]
    change evalSlot G b D (rowPoly (mapBox (algebraMap (ZMod q) (Clo q)) (c • v))) =
      c • evalSlot G b D (rowPoly (mapBox (algebraMap (ZMod q) (Clo q)) v))
    rw [hrow, LinearMap.map_smul]
    ext s
    simp [Algebra.smul_def]

lemma baseSlotMap_surjective {G : (ZMod q)[X]} {b : ZMod q}
    (h3 : 3 < q) (hl : 3 ≤ G.natDegree) (hu : G.natDegree ≤ 4)
    (hs : G.Separable) (hb : b ≠ 0) {r d : ℕ} {D : Multiset (Point G b)}
    (hD : D ∈ (orbitModel G b).divisors r) (hroom : r + 100 ≤ 4 * (d + 59)) :
    Function.Surjective (baseSlotMap h3 hb (d := d) hD) := by
  have hDcard : D.card = r := ((orbitModel G b).memD r D).mp hD |>.1
  have hclo : Function.Surjective ((evalSlot G b D).comp (boxMap (d + 59))) :=
    clo_box_surjective h3 hl hu hs hb D (hDcard.symm ▸ hroom)
  have ⟨hfin_w, hfw⟩ := finrank_wFix_and_finite hD
  have : FiniteDimensional (ZMod q) (wFix hD) := hfin_w
  let K₀ : Submodule (ZMod q) (wFix hD) := LinearMap.range (baseSlotMap h3 hb (d := d) hD)
  have : FiniteDimensional (ZMod q) K₀ := inferInstance
  have : Module.Free (ZMod q) K₀ := Module.Free.of_divisionRing (ZMod q) K₀
  let m : ℕ := Module.finrank (ZMod q) K₀
  let B : Module.Basis (Fin m) (ZMod q) K₀ := Module.finBasis (ZMod q) K₀
  let S : Set (Slot D → Clo q) := Set.range fun i : Fin m => (B i).val.val
  have hspan_top : Submodule.span (Clo q) S = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨u, rfl⟩ := hclo w
    let eBox : Fin 4 → Fin (d + 59) → Params q d :=
      fun j i j' i' => if j' = j ∧ i' = i then 1 else 0
    have hu_eq : u = ∑ j : Fin 4, ∑ i : Fin (d + 59),
        u j i • mapBox (algebraMap (ZMod q) (Clo q)) (eBox j i) := by
      ext j i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mapBox, eBox]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hne; simp [hne.symm]
        · intro hnot; exact absurd (mem_univ i) hnot
      · intro j' _ hne
        refine Finset.sum_eq_zero fun i' _ => ?_
        simp [hne.symm]
      · intro hnot; exact absurd (mem_univ j) hnot
    change evalSlot G b D (boxMap (d + 59) u) ∈ Submodule.span (Clo q) S
    rw [hu_eq, map_sum, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul]
    refine Submodule.smul_mem _ (u j i) ?_
    have hmemK : baseSlotMap h3 hb (d := d) hD (eBox j i) ∈ K₀ := ⟨eBox j i, rfl⟩
    let y : K₀ := ⟨baseSlotMap h3 hb (d := d) hD (eBox j i), hmemK⟩
    have hy_eq : y = ∑ k : Fin m, B.repr y k • B k := (B.sum_repr y).symm
    have hval : evalSlot G b D (boxMap (d + 59) (mapBox (algebraMap (ZMod q) (Clo q)) (eBox j i))) =
        ∑ k : Fin m, algebraMap (ZMod q) (Clo q) (B.repr y k) • (B k).val.val := by
      rw [boxMap_rowPoly]
      change y.val.val = _
      rw [hy_eq]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      ext s
      simp [Algebra.smul_def]
    rw [hval]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨k, rfl⟩
  have hle_m : r ≤ m := by
    have h1 : Module.finrank (Clo q) (Slot D → Clo q) = r := by
      rw [finrank_slot, hDcard]
    have h2 : Module.finrank (Clo q) (Submodule.span (Clo q) S) ≤ S.toFinset.card :=
      finrank_span_le_card S
    have h3' : S.toFinset.card ≤ m := by
      have hS_eq : S.toFinset = Finset.univ.image (fun i : Fin m => (B i).val.val) := by
        ext x; simp [S]
      rw [hS_eq]
      exact Finset.card_image_le.trans (by simp)
    rw [hspan_top, finrank_top, h1] at h2
    exact h2.trans h3'
  have hm_le : m ≤ r := by
    rw [← hfw]
    exact Submodule.finrank_le K₀
  have hK_top : K₀ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hfw]; omega)
  exact LinearMap.range_eq_top.mp hK_top

lemma qBranch_sq_isUnit {G : (ZMod q)[X]} {b : ZMod q}
    (h3 : 3 < q) (hb : b ≠ 0) (P : Point G b) :
    IsUnit ((qBranch (curveF G b) P.val.1 P.val.2) ^ 2) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_pow,
    qBranch_constantCoeff (clo_four_ne_zero h3) (point_eval_ne_zero hb P)
      (point_mem_fibreRoots hb P),
    isUnit_iff_ne_zero]
  exact pow_ne_zero 2 P.property.1

def rhsPowerSeries {G : (ZMod q)[X]} {b : ZMod q}
    (h3 : 3 < q) (hb : b ≠ 0) (d : ℕ) (ell0 : ZMod q) (P : Point G b) :
    PowerSeries (Clo q) :=
  let f := curveF G b
  let ell := algebraMap (ZMod q) (Clo q) ell0
  let y := qBranch f P.val.1 P.val.2
  let u := (qBranch_sq_isUnit h3 hb P).unit
  let g0 := branchTranslate P.val.1 (X ^ (d + 64) + (1 - X ^ (d + 64) % f)) +
      PowerSeries.C ell * y
  Neg.neg (((u⁻¹ : (PowerSeries (Clo q))ˣ) : PowerSeries (Clo q)) * g0)

lemma rhsPowerSeries_step {G : (ZMod q)[X]} {b : ZMod q}
    (h3 : 3 < q) (hb : b ≠ 0) (d : ℕ) (ell0 : ZMod q) (P : Point G b) :
    PowerSeries.map (frobenius (Clo q) q) (rhsPowerSeries h3 hb d ell0 P) =
      rhsPowerSeries h3 hb d ell0 (step P) := by
  let F := frobenius (Clo q) q
  let f := curveF G b
  let ell := algebraMap (ZMod q) (Clo q) ell0
  let yP := qBranch f P.val.1 P.val.2
  let yS := qBranch f (step P).val.1 (step P).val.2
  have hy_map : PowerSeries.map F yP = yS := by
    rw [qBranch_map F (clo_four_ne_zero h3) (point_eval_ne_zero hb P)
      (point_mem_fibreRoots hb P), curveF_map_frobenius]
    rfl
  let uP := (qBranch_sq_isUnit h3 hb P).unit
  let uS := (qBranch_sq_isUnit h3 hb (step P)).unit
  have huinv_map : PowerSeries.map F ((uP⁻¹ : (PowerSeries (Clo q))ˣ) : PowerSeries (Clo q)) =
      ((uS⁻¹ : (PowerSeries (Clo q))ˣ) : PowerSeries (Clo q)) := by
    have hmul : PowerSeries.map F ((uP⁻¹ : (PowerSeries (Clo q))ˣ) : PowerSeries (Clo q)) *
        (uS : PowerSeries (Clo q)) = 1 := by
      have huP : (uP : PowerSeries (Clo q)) = yP ^ 2 := (qBranch_sq_isUnit h3 hb P).unit_spec
      have huS : (uS : PowerSeries (Clo q)) = yS ^ 2 := (qBranch_sq_isUnit h3 hb (step P)).unit_spec
      rw [huS, ← hy_map, ← map_pow, ← huP, ← map_mul, Units.inv_mul, map_one]
    have h1 := congrArg (· * ((uS⁻¹ : (PowerSeries (Clo q))ˣ) : PowerSeries (Clo q))) hmul
    rw [one_mul, mul_assoc, Units.mul_inv, mul_one] at h1
    exact h1
  have hg0_map : PowerSeries.map F
      (branchTranslate P.val.1 (X ^ (d + 64) + (1 - X ^ (d + 64) % f)) + PowerSeries.C ell * yP) =
      branchTranslate (step P).val.1 (X ^ (d + 64) + (1 - X ^ (d + 64) % f)) +
        PowerSeries.C ell * yS := by
    rw [map_add, map_mul, PowerSeries.map_C, hy_map, map_branchTranslate]
    have hfF : f.map F = f := curveF_map_frobenius G b
    have hellF : F ell = ell := RingHom.congr_fun frobenius_comp_algebraMap ell0
    have hpoly : (X ^ (d + 64) + (1 - X ^ (d + 64) % f)).map F =
        X ^ (d + 64) + (1 - X ^ (d + 64) % f) := by
      simp [map_mod_eq, hfF]
    rw [hpoly, hellF]
    rfl
  unfold rhsPowerSeries
  rw [map_neg, map_mul, huinv_map, hg0_map]

def rhsSlot {G : (ZMod q)[X]} {b : ZMod q}
    (h3 : 3 < q) (hb : b ≠ 0) {r : ℕ} (d : ℕ) (ell0 : ZMod q)
    {D : Multiset (Point G b)} (hD : D ∈ (orbitModel G b).divisors r) :
    wFix hD :=
  ⟨fun s => PowerSeries.coeff s.2.val (rhsPowerSeries h3 hb d ell0 s.1.val), fun s => by
    rw [← PowerSeries.coeff_map, rhsPowerSeries_step h3 hb d ell0 s.1.val]
    rfl⟩

lemma divisor_le_iff_baseSlotMap {G : (ZMod q)[X]} {b : ZMod q}
    (h3 : 3 < q) (hl : 3 ≤ G.natDegree) (hu : G.natDegree ≤ 4) (hb : b ≠ 0)
    {r d : ℕ} (ell0 : ZMod q) {D : Multiset (Point G b)}
    (hD : D ∈ (orbitModel G b).divisors r) (v : Params q d) :
    D ≤ zeroCycle G b hb ell0 v ↔
      baseSlotMap h3 hb (d := d) hD v = rhsSlot h3 hb d ell0 hD := by
  let f := curveF G b
  let ell := algebraMap (ZMod q) (Clo q) ell0
  let vbar := mapBox (algebraMap (ZMod q) (Clo q)) v
  let H := secH G b ell0 v
  have hr_ne : (model f).resultant H ≠ 0 := by
    rw [secH_resultant]; exact secNorm_ne_zero hb hl hu ell0 v
  rw [Multiset.le_iff_count]
  constructor
  · intro hle
    apply Subtype.ext
    ext s
    let P := s.1.val
    have hP : D.count P ≤ ptOrd H P := by
      have := hle P
      rwa [zeroCycle_count h3 hb hl hu ell0 v P] at this
    have hord : (D.count P : ℕ∞) ≤
        ((H.map (branchTranslate P.val.1)).eval (qBranch f P.val.1 P.val.2)).order := by
      rw [← ptOrd_coe h3 hb H hr_ne P]
      exact Nat.cast_le.mpr hP
    have hzero : ∀ j < D.count P,
        PowerSeries.coeff j ((H.map (branchTranslate P.val.1)).eval (qBranch f P.val.1 P.val.2)) = 0 :=
      order_ge_iff_coeff_zero.mp hord
    have hev : (H.map (branchTranslate P.val.1)).eval (qBranch f P.val.1 P.val.2) =
        (branchTranslate P.val.1 (X ^ (d + 64) + (1 - X ^ (d + 64) % f)) +
          PowerSeries.C ell * qBranch f P.val.1 P.val.2) +
        (qBranch f P.val.1 P.val.2) ^ 2 *
          (∑ m : Fin 4, branchTranslate P.val.1 (rowPoly vbar m) *
            (qBranch f P.val.1 P.val.2) ^ m.val) := by
      have hc := sectionPoly_eval_on_curve f ell vbar (branchTranslate P.val.1)
        (qBranch f P.val.1 P.val.2)
        (qBranch_pow_four (clo_four_ne_zero h3) (point_eval_ne_zero hb P)
          (point_mem_fibreRoots hb P))
      rw [branchTranslate_C] at hc
      exact hc
    let u := (qBranch_sq_isUnit h3 hb P).unit
    have hu_inv : IsUnit ((u⁻¹ : (PowerSeries (Clo q))ˣ) : PowerSeries (Clo q)) := u⁻¹.isUnit
    have hzero' := (coeff_lt_mul_unit_iff hu_inv).mpr hzero s.2.val s.2.isLt
    rw [hev, mul_add] at hzero'
    have hcancel : ((u⁻¹ : (PowerSeries (Clo q))ˣ) : PowerSeries (Clo q)) *
        ((qBranch f P.val.1 P.val.2) ^ 2 *
          ∑ m : Fin 4, branchTranslate P.val.1 (rowPoly vbar m) *
            (qBranch f P.val.1 P.val.2) ^ m.val) =
        ∑ m : Fin 4, branchTranslate P.val.1 (rowPoly vbar m) *
          (qBranch f P.val.1 P.val.2) ^ m.val := by
      rw [← mul_assoc, ← (qBranch_sq_isUnit h3 hb P).unit_spec, Units.inv_mul, one_mul]
    rw [hcancel, map_add] at hzero'
    change PowerSeries.coeff s.2.val
        (∑ m : Fin 4, branchTranslate P.val.1 (rowPoly vbar m) *
          (qBranch f P.val.1 P.val.2) ^ m.val) =
      PowerSeries.coeff s.2.val (rhsPowerSeries h3 hb d ell0 P)
    unfold rhsPowerSeries
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right hzero'
  · intro heq P
    rw [zeroCycle_count h3 hb hl hu ell0 v P]
    by_cases hP : P ∈ D.toFinset
    · have hord : (D.count P : ℕ∞) ≤
          ((H.map (branchTranslate P.val.1)).eval (qBranch f P.val.1 P.val.2)).order := by
        rw [order_ge_iff_coeff_zero]
        let u := (qBranch_sq_isUnit h3 hb P).unit
        have hu_inv : IsUnit ((u⁻¹ : (PowerSeries (Clo q))ˣ) : PowerSeries (Clo q)) := u⁻¹.isUnit
        rw [← coeff_lt_mul_unit_iff hu_inv]
        intro j hj
        have hs := congrFun (congrArg Subtype.val heq) ⟨⟨P, hP⟩, ⟨j, hj⟩⟩
        have hev : (H.map (branchTranslate P.val.1)).eval (qBranch f P.val.1 P.val.2) =
            (branchTranslate P.val.1 (X ^ (d + 64) + (1 - X ^ (d + 64) % f)) +
              PowerSeries.C ell * qBranch f P.val.1 P.val.2) +
            (qBranch f P.val.1 P.val.2) ^ 2 *
              (∑ m : Fin 4, branchTranslate P.val.1 (rowPoly vbar m) *
                (qBranch f P.val.1 P.val.2) ^ m.val) := by
          have hc := sectionPoly_eval_on_curve f ell vbar (branchTranslate P.val.1)
            (qBranch f P.val.1 P.val.2)
            (qBranch_pow_four (clo_four_ne_zero h3) (point_eval_ne_zero hb P)
              (point_mem_fibreRoots hb P))
          rw [branchTranslate_C] at hc
          exact hc
        rw [hev, mul_add]
        have hcancel : ((u⁻¹ : (PowerSeries (Clo q))ˣ) : PowerSeries (Clo q)) *
            ((qBranch f P.val.1 P.val.2) ^ 2 *
              ∑ m : Fin 4, branchTranslate P.val.1 (rowPoly vbar m) *
                (qBranch f P.val.1 P.val.2) ^ m.val) =
            ∑ m : Fin 4, branchTranslate P.val.1 (rowPoly vbar m) *
              (qBranch f P.val.1 P.val.2) ^ m.val := by
          rw [← mul_assoc, ← (qBranch_sq_isUnit h3 hb P).unit_spec, Units.inv_mul, one_mul]
        rw [hcancel, map_add]
        change _ + PowerSeries.coeff j
            (∑ m : Fin 4, branchTranslate P.val.1 (rowPoly vbar m) *
              (qBranch f P.val.1 P.val.2) ^ m.val) = 0
        have hs' : PowerSeries.coeff j
            (∑ m : Fin 4, branchTranslate P.val.1 (rowPoly vbar m) *
              (qBranch f P.val.1 P.val.2) ^ m.val) =
            -PowerSeries.coeff j (((u⁻¹ : (PowerSeries (Clo q))ˣ) : PowerSeries (Clo q)) *
              (branchTranslate P.val.1 (X ^ (d + 64) + (1 - X ^ (d + 64) % f)) +
                PowerSeries.C ell * qBranch f P.val.1 P.val.2)) := by
          simpa [baseSlotMap, rhsSlot, rhsPowerSeries, evalSlot, vbar, ell, f] using hs
        rw [hs', add_neg_cancel]
      rw [← ptOrd_coe h3 hb H hr_ne P] at hord
      exact Nat.cast_le.mp hord
    · rw [Multiset.count_eq_zero_of_notMem (fun hm => hP (Multiset.mem_toFinset.mpr hm))]
      exact Nat.zero_le _

theorem linearSlots_of_divisor {G : (ZMod q)[X]} {b : ZMod q}
    (h3 : 3 < q) (hl : 3 ≤ G.natDegree) (hu : G.natDegree ≤ 4)
    (hs : G.Separable) (hb : b ≠ 0) {r d : ℕ} (ell0 : ZMod q)
    {D : Multiset (Point G b)} (hD : D ∈ (orbitModel G b).divisors r)
    (hroom : r + 100 ≤ 4 * (d + 59)) :
    LinearSlots (ZMod q) r (zeroCycle G b hb ell0 (d := d)) D := by
  have ⟨hfin_w, hfw⟩ := finrank_wFix_and_finite hD
  have : FiniteDimensional (ZMod q) (wFix hD) := hfin_w
  have hfr : Module.finrank (ZMod q) (wFix hD) = Module.finrank (ZMod q) (Fin r → ZMod q) := by
    rw [hfw, Module.finrank_pi, Fintype.card_fin]
  let e : wFix hD ≃ₗ[ZMod q] (Fin r → ZMod q) := LinearEquiv.ofFinrankEq _ _ hfr
  refine ⟨e.toLinearMap.comp (baseSlotMap h3 hb (d := d) hD),
    e (rhsSlot h3 hb d ell0 hD),
    e.surjective.comp (baseSlotMap_surjective h3 hl hu hs hb hD hroom), ?_⟩
  intro v
  rw [divisor_le_iff_baseSlotMap h3 hl hu hb ell0 hD v]
  exact (e.apply_eq_iff_eq).symm

end FrobeniusDescent

set_option maxRecDepth 4000 in
theorem familyGoal : FamilyGoal := by
  intro q hq h3 G b hl hu hs hb d hd t ht
  have ht0 : ∃ t0 : ZMod q, algebraMap (ZMod q) (Clo q) t0 = t := by
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨1, map_one _⟩
  obtain ⟨t0, rfl⟩ := ht0
  have he_ne : (G.natDegree : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ G.natDegree := (ZMod.natCast_eq_zero_iff G.natDegree q).mp h0
    have hle : q ≤ G.natDegree := Nat.le_of_dvd (by omega) hdvd
    have hne4 : q ≠ 4 := by
      intro h4; subst h4; exact absurd (Fact.out : Nat.Prime 4) (by decide)
    omega
  let ell0 : ZMod q := -(t0 * (G.natDegree : ZMod q)⁻¹)
  have hell : (G.natDegree : ZMod q) * ell0 = -t0 := by
    dsimp only [ell0]
    rw [mul_neg, mul_comm t0, ← mul_assoc, mul_inv_cancel₀ he_ne, one_mul]
  refine ⟨zeroCycle G b hb ell0 (d := d), ?_, ?_, ?_, ?_⟩
  · intro v
    exact zeroCycle_mem_divisors h3 hb hl hu ell0 v
  · intro D hD
    exact linearSlots_of_divisor h3 hl hu hs hb ell0 hD (room hd).2.1
  · intro E hE
    exact linearSlots_of_divisor h3 hl hu hs hb ell0 hE (room hd).2.2
  · intro v
    exact zeroCycle_inv_sum h3 hl hu hs hb hell v

end SunLow
