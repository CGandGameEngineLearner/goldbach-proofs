import Mathlib
import Conjectures.CenterManuscripts.LaurentOrbitSearch.Congruence
import Conjectures.CenterManuscripts.IntegralAffineParameters

/-!
# Proof of `L-center-manuscripts-laurent-orbit-search`

Combines:
- Case 0 (`¬hasPos ∧ ¬hasNeg`, constant): direct membership test + `c = 2` or non-root-of-unity
  `(q - a) / (q - σ a)`.
- Case 1 (`hasPos ∧ ¬hasNeg ∧ b = none`): calls verified `IntegralAffineParameters` excluding `0`,
  and on an infinite witness `y` scales `c = 1 + N` clearing positive-degree denominators.
- Case 2 (`¬hasPos ∧ hasNeg ∧ b = none`): reduces to Case 1 via `swapF` and `x ↦ x⁻¹`.
- Case 3 (`(hasPos ∧ hasNeg) ∨ (b.isSome ∧ (hasPos ∨ hasNeg))`): swaps if `¬hasPos ∧ hasNeg`,
  then invokes `LaurentOrbit.case3Program` (bounded-height monoid generation & coset representatives
  via `UnitClassRegulatorMajorant` + `FieldBoundedRootTable` + pre-period/period congruence search).
-/

namespace LaurentOrbitMain

open FieldSysCommon Computable RepTest LaurentOrbit
open scoped Classical

def toPoly (l : A) (p : P) : P :=
  (groupLaurent l p).map (fun t => (t.2, t.1.natAbs, 0))

lemma toPolyC : Computable₂ toPoly :=
  mapC groupLaurentC
    ((snd.comp snd).pair ((primrec_int_natAbs.to_comp.comp (fst.comp snd)).pair (const 0))).to₂

lemma evL_toPoly {K : Type} [Field K] [NumberField K] {a : K} {l : A} (hmin : minpoly ℚ a = pol l)
    {p : P} (hnn : ∀ t ∈ groupLaurent l p, 0 ≤ t.1) {x : K} (hx : x ≠ 0) :
    evL a (x, 0) (toPoly l p) = evL a (x, x⁻¹) p := by
  rw [evL_eq_sum_groupLaurent hmin p hx]
  unfold evL toPoly
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  have hk : 0 ≤ t.1 := hnn t ht
  have heq : (t.1.natAbs : ℤ) = t.1 := Int.natAbs_of_nonneg hk
  simp only [Function.comp_apply, pow_zero, mul_one]
  rw [← zpow_natCast, heq]

def invertRes (invA : A × A → A) (l : A) (r : Option B × A × A) : Option B × A × A :=
  (r.1.map (fun w => w.map (fun x => invA (l, x))), invA (l, r.2.1), invA (l, r.2.2))

lemma invertResC {invA : A × A → A} (cinv : Computable invA) :
    Computable₂ (invertRes invA) := by
  have hmap : Computable₂ (fun (l : A) (w : B) => w.map (fun x => invA (l, x))) :=
    mapC snd (cinv.comp ((fst.comp fst).pair snd)).to₂
  have hopt : Computable (fun lr : A × (Option B × A × A) =>
      lr.2.1.map (fun w => w.map (fun x => invA (lr.1, x)))) := by
    apply (option_casesOn (fst.comp snd) (const none)
      (option_some.comp (hmap.comp (fst.comp fst) snd)).to₂).of_eq
    rintro ⟨l, ⟨o, y, c⟩⟩; cases o <;> rfl
  have h1 : Computable (fun lr : A × (Option B × A × A) => invA (lr.1, lr.2.2.1)) :=
    cinv.comp (fst.pair (fst.comp (snd.comp snd)))
  have h2 : Computable (fun lr : A × (Option B × A × A) => invA (lr.1, lr.2.2.2)) :=
    cinv.comp (fst.pair (snd.comp (snd.comp snd)))
  exact (hopt.pair (h1.pair h2)).to₂

lemma invertRes_spec {K : Type} [Field K] [NumberField K] {a : K} {l : A}
    (hv : AffineParameter.valid a l) {invA : A × A → A}
    (hinv : ∀ x : A, val a x ≠ 0 → val a (invA (l, x)) = (val a x)⁻¹)
    {s : B} {F : List P} {b : Option A} {σ : K ≃ₐ[ℚ] K} {r : Option B × A × A}
    (hspec : let Ys := {x : K | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧
        ∀ p ∈ swapF F, evL a (x, x⁻¹) p ∈ Osub a s}
      (∀ w ∈ r.1, ∀ x : K, (x ∈ w.map (val a) ↔ x ∈ Ys)) ∧
      (r.1 = none → let y := val a r.2.1; let c := val a r.2.2;
        y ∈ Ys ∧ Function.Injective (fun n : ℕ => y * c ^ n) ∧
        (∀ n : ℕ, y * c ^ n ≠ 0 ∧ (b.isSome = true → (y * c ^ n) * σ (y * c ^ n) = 1)) ∧
        ∀ p ∈ swapF F, ∃ U : List (K × K),
          (∀ t ∈ U, t.2 ∈ Osub a s ∧ t.1 * (t.2 - 1) ∈ Osub a s) ∧
          ∀ n : ℕ, evL a (y * c ^ n, (y * c ^ n)⁻¹) p = (U.map (fun t => t.1 * t.2 ^ n)).sum)) :
    let Y := {x : K | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧
      ∀ p ∈ F, evL a (x, x⁻¹) p ∈ Osub a s}
    let r' := invertRes invA l r
    (∀ w ∈ r'.1, ∀ x : K, (x ∈ w.map (val a) ↔ x ∈ Y)) ∧
    (r'.1 = none → let y := val a r'.2.1; let c := val a r'.2.2;
      y ∈ Y ∧ Function.Injective (fun n : ℕ => y * c ^ n) ∧
      (∀ n : ℕ, y * c ^ n ≠ 0 ∧ (b.isSome = true → (y * c ^ n) * σ (y * c ^ n) = 1)) ∧
      ∀ p ∈ F, ∃ U : List (K × K),
        (∀ t ∈ U, t.2 ∈ Osub a s ∧ t.1 * (t.2 - 1) ∈ Osub a s) ∧
        ∀ n : ℕ, evL a (y * c ^ n, (y * c ^ n)⁻¹) p = (U.map (fun t => t.1 * t.2 ^ n)).sum) := by
  intro Y r'
  have hY_iff : ∀ x : K, (x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧
      ∀ p ∈ F, evL a (x, x⁻¹) p ∈ Osub a s) ↔
      (x⁻¹ ≠ 0 ∧ (b.isSome = true → x⁻¹ * σ x⁻¹ = 1) ∧
      ∀ p ∈ swapF F, evL a (x⁻¹, (x⁻¹)⁻¹) p ∈ Osub a s) := by
    intro x
    constructor
    · rintro ⟨hx0, hxn, hxF⟩
      refine ⟨inv_ne_zero hx0, fun hb => by rw [map_inv₀, ← mul_inv, hxn hb, inv_one],
        fun q hq => ?_⟩
      simp only [swapF, List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      rw [inv_inv, evL_swapP]
      exact hxF p hp
    · rintro ⟨hxi0, hxin, hxiF⟩
      have hx0 : x ≠ 0 := fun h0 => hxi0 (by rw [h0, inv_zero])
      refine ⟨hx0, fun hb => ?_, fun p hp => ?_⟩
      · have h1 := hxin hb
        rw [map_inv₀, ← mul_inv, inv_eq_one] at h1
        exact h1
      · have h1 := hxiF (swapP p) (List.mem_map_of_mem hp)
        rwa [inv_inv, evL_swapP] at h1
  constructor
  · intro w hw x
    dsimp only [r', invertRes] at hw
    rw [Option.mem_map] at hw
    obtain ⟨w0, hw0, rfl⟩ := hw
    have hw_spec := hspec.1 w0 hw0
    constructor
    · intro hx
      rw [List.mem_map] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      rw [List.mem_map] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      have hv_in : val a v ∈ {z : K | z ≠ 0 ∧ (b.isSome = true → z * σ z = 1) ∧
          ∀ p ∈ swapF F, evL a (z, z⁻¹) p ∈ Osub a s} := (hw_spec (val a v)).mp (List.mem_map_of_mem hv)
      rw [hinv v hv_in.1]
      exact (hY_iff (val a v)⁻¹).mpr (by simpa [inv_inv] using hv_in)
    · intro hx
      have hxi := (hY_iff x).mp hx
      have hmem := (hw_spec x⁻¹).mpr hxi
      rw [List.mem_map] at hmem
      obtain ⟨v, hv, hvx⟩ := hmem
      rw [List.mem_map]
      refine ⟨invA (l, v), List.mem_map_of_mem hv, ?_⟩
      rw [hinv v (by rw [hvx]; exact hxi.1), hvx, inv_inv]
  · intro hnone
    have hr1 : r.1 = none := by
      dsimp only [r', invertRes] at hnone
      cases h : r.1 <;> simp [h] at hnone ⊢
    obtain ⟨hy_in, hinj, hseq, hU⟩ := hspec.2 hr1
    have hy0 : val a r.2.1 ≠ 0 := hy_in.1
    have hc0 : val a r.2.2 ≠ 0 := by
      have h1 := (hseq 1).1
      rw [pow_one] at h1
      exact right_ne_zero_of_mul h1
    have hy'_eq : val a r'.2.1 = (val a r.2.1)⁻¹ := hinv r.2.1 hy0
    have hc'_eq : val a r'.2.2 = (val a r.2.2)⁻¹ := hinv r.2.2 hc0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hy'_eq]
      exact (hY_iff (val a r.2.1)⁻¹).mpr (by simpa [inv_inv] using hy_in)
    · intro m n h
      rw [hy'_eq, hc'_eq] at h
      apply hinj
      have h1 : (val a r.2.1 * (val a r.2.2) ^ m)⁻¹ = (val a r.2.1 * (val a r.2.2) ^ n)⁻¹ := by
        simpa [mul_inv, inv_pow] using h
      exact inv_injective h1
    · intro n
      rw [hy'_eq, hc'_eq]
      have heq : (val a r.2.1)⁻¹ * (val a r.2.2)⁻¹ ^ n = (val a r.2.1 * (val a r.2.2) ^ n)⁻¹ := by
        rw [inv_pow, mul_inv]
      rw [heq]
      refine ⟨inv_ne_zero (hseq n).1, fun hb => ?_⟩
      rw [map_inv₀, ← mul_inv, (hseq n).2 hb, inv_one]
    · intro p hp
      obtain ⟨U, hUok, hUev⟩ := hU (swapP p) (List.mem_map_of_mem hp)
      refine ⟨U, hUok, fun n => ?_⟩
      rw [hy'_eq, hc'_eq]
      have heq : (val a r.2.1)⁻¹ * (val a r.2.2)⁻¹ ^ n = (val a r.2.1 * (val a r.2.2) ^ n)⁻¹ := by
        rw [inv_pow, mul_inv]
      rw [heq, inv_inv, ← evL_swapP]
      exact hUev n

set_option maxHeartbeats 2000000 in
theorem solve :
    ∃ f : A × B × List P × Option A →. (Option B × A × A), Partrec f ∧
      ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), AffineParameter.valid a l →
        ∀ (s : B) (F : List P) (b : Option A) (σ : K ≃ₐ[ℚ] K),
          (∀ y : K, σ (σ y) = y) →
          (∀ t ∈ b, val a t = σ a ∧ σ a ≠ a) →
          ∃ r ∈ f (l, s, F, b),
            let Y := {x : K | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧
              ∀ p ∈ F, evL a (x, x⁻¹) p ∈ Osub a s}
            (∀ w ∈ r.1, ∀ x : K, (x ∈ w.map (val a) ↔ x ∈ Y)) ∧
            (r.1 = none → let y := val a r.2.1; let c := val a r.2.2;
              y ∈ Y ∧ Function.Injective (fun n : ℕ => y * c ^ n) ∧
              (∀ n : ℕ, y * c ^ n ≠ 0 ∧ (b.isSome = true → (y * c ^ n) * σ (y * c ^ n) = 1)) ∧
              ∀ p ∈ F, ∃ U : List (K × K),
                (∀ t ∈ U, t.2 ∈ Osub a s ∧ t.1 * (t.2 - 1) ∈ Osub a s) ∧
                ∀ n : ℕ, evL a (y * c ^ n, (y * c ^ n)⁻¹) p = (U.map (fun t => t.1 * t.2 ^ n)).sum) := by
  obtain ⟨checkO, ccheckO, hcheckO⟩ := checkOProgram
  obtain ⟨affProg, caffProg, haffProg⟩ := Conjectures.CenterManuscripts.IntegralAffineParameters
  obtain ⟨invA, cinvA, hinvA⟩ := Conjectures.CenterManuscripts.FieldPowerInverse
  obtain ⟨intTest, cintTest, hintTest⟩ := Conjectures.CenterManuscripts.FieldIntegralDecision
  obtain ⟨c3Prog, cc3Prog, hc3Prog⟩ := case3Program
  let Inp := A × B × List P × Option A
  -- Case 0 helper: find `q : ℕ` with `c(q) = (q - a)/(q - t)` not a root of unity
  let normCand (l t : A) (q : ℕ) : A :=
    mulA (subA (numA q) [0, 1]) (invA (l, subA (numA q) t))
  have cnormCand : Computable (fun z : (A × A) × ℕ => normCand z.1.1 z.1.2 z.2) :=
    mulAC.comp (subAC.comp (numAC.comp snd) (const [0, 1]))
      (cinvA.comp ((fst.comp fst).pair (subAC.comp (numAC.comp snd) (snd.comp fst))))
  let testQ : (A × A) → ℕ → Bool := fun lt q => isNotRootOfUnity lt.1 (normCand lt.1 lt.2 q)
  have ctestQ : Computable₂ testQ := (isNotRootOfUnityC.comp (fst.comp fst) cnormCand).to₂
  obtain ⟨findQ, cfindQ, hfindQ⟩ := FieldSysCommon.search ctestQ
  let checkConst : A × B × List P →. Bool :=
    allL (fun z : A × B × List P => z.2.2)
      (fun w : (A × B × List P) × P => checkO (w.1.1, w.1.2.1, coeffZ w.2 0))
  have ccheckConst : Partrec checkConst :=
    allP (snd.comp snd)
      (ccheckO.comp ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
        (coeffZC.comp snd (const (0 : ℤ))))))
  let case0 : Inp →. (Option B × A × A) := fun inp =>
    (checkConst (inp.1, inp.2.1, inp.2.2.1)).bind fun ok =>
      if ok then
        match inp.2.2.2 with
        | none => Part.some ((none : Option B), ([1] : A), ([2] : A))
        | some t => (findQ (inp.1, t)).map fun q => ((none : Option B), ([1] : A), normCand inp.1 t q)
      else Part.some (some ([] : B), ([] : A), ([] : A))
  have ccase0 : Partrec case0 := by
    have hconst : Partrec (fun inp : Inp => checkConst (inp.1, inp.2.1, inp.2.2.1)) :=
      ccheckConst.comp (fst.pair ((fst.comp snd).pair (fst.comp (snd.comp snd))))
    have hsome : Partrec₂ (fun (z : Inp × Bool) (t : A) =>
        (findQ (z.1.1, t)).map fun q => ((none : Option B), ([1] : A), normCand z.1.1 t q)) := by
      have hf : Partrec (fun z : (Inp × Bool) × A => findQ (z.1.1.1, z.2)) :=
        (cfindQ.comp ((fst.comp (fst.comp fst)).pair snd)).of_eq (fun _ => rfl)
      have hcArg : Computable (fun w : ((Inp × Bool) × A) × ℕ => ((w.1.1.1.1, w.1.2), w.2)) :=
        ((fst.comp (fst.comp (fst.comp fst))).pair (snd.comp fst)).pair snd
      have hcand : Computable (fun w : ((Inp × Bool) × A) × ℕ => normCand w.1.1.1.1 w.1.2 w.2) :=
        (cnormCand.comp hcArg).of_eq (fun _ => rfl)
      have hout : Computable₂ (fun (z : (Inp × Bool) × A) (q : ℕ) =>
          ((none : Option B), ([1] : A), normCand z.1.1.1 z.2 q)) :=
        ((const (none : Option B)).pair ((const ([1] : A)).pair hcand)).to₂
      exact (hf.map hout).of_eq (fun _ => rfl) |>.to₂
    have htr : Partrec (fun z : Inp × Bool =>
        match z.1.2.2.2 with
        | none => Part.some ((none : Option B), ([1] : A), ([2] : A))
        | some t => (findQ (z.1.1, t)).map fun q => ((none : Option B), ([1] : A), normCand z.1.1 t q)) := by
      have h := Partrec.optionCasesOn_right (snd.comp (snd.comp (snd.comp fst)))
        (const ((none : Option B), ([1] : A), ([2] : A))) hsome
      exact h.of_eq (fun ⟨inp, ok⟩ => by cases inp.2.2.2 <;> rfl)
    have hbr : Partrec₂ (fun (inp : Inp) (ok : Bool) =>
        if ok then
          match inp.2.2.2 with
          | none => Part.some ((none : Option B), ([1] : A), ([2] : A))
          | some t => (findQ (inp.1, t)).map fun q => ((none : Option B), ([1] : A), normCand inp.1 t q)
        else Part.some (some ([] : B), ([] : A), ([] : A))) := by
      exact (Partrec.cond snd htr (Partrec.const' (Part.some (some ([] : B), ([] : A), ([] : A))))).of_eq
        (fun ⟨inp, ok⟩ => by cases ok <;> rfl)
    exact Partrec.bind hconst hbr
  -- Case 1 helper (`hasPos ∧ ¬hasNeg ∧ b = none`): call `IntegralAffineParameters`, then find scaling `N ≥ 1`
  let testN : (A × List P × A) → ℕ → Bool := fun lFy N =>
    decide (0 < N) &&
    lFy.2.1.all (fun p => (groupLaurent lFy.1 p).all (fun t =>
      intTest (lFy.1, mulA (numA N) (mulA t.2 (powA lFy.2.2 t.1.natAbs)))))
  have ctestN : Computable₂ testN := by
    have h1 : Computable (fun z : (A × List P × A) × ℕ => decide (0 < z.2)) :=
      (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).decide.to_comp
    have h3 : Computable₂ (fun (w : ((A × List P × A) × ℕ) × P) (t : ℤ × A) =>
        intTest (w.1.1.1, mulA (numA w.1.2) (mulA t.2 (powA w.1.1.2.2 t.1.natAbs)))) := by
      have hl : Computable (fun u : (((A × List P × A) × ℕ) × P) × (ℤ × A) => u.1.1.1.1) :=
        fst.comp (fst.comp (fst.comp fst))
      have hN : Computable (fun u : (((A × List P × A) × ℕ) × P) × (ℤ × A) => numA u.1.1.2) :=
        numAC.comp (snd.comp (fst.comp fst))
      have hpow : Computable (fun u : (((A × List P × A) × ℕ) × P) × (ℤ × A) => powA u.1.1.1.2.2 u.2.1.natAbs) :=
        (powAC.comp (snd.comp (snd.comp (fst.comp (fst.comp fst))))
          (primrec_int_natAbs.to_comp.comp (fst.comp snd))).of_eq (fun _ => rfl)
      have hm1 : Computable (fun u : (((A × List P × A) × ℕ) × P) × (ℤ × A) =>
          mulA u.2.2 (powA u.1.1.1.2.2 u.2.1.natAbs)) :=
        (mulAC.comp (snd.comp snd) hpow).of_eq (fun _ => rfl)
      have hm2 : Computable (fun u : (((A × List P × A) × ℕ) × P) × (ℤ × A) =>
          mulA (numA u.1.1.2) (mulA u.2.2 (powA u.1.1.1.2.2 u.2.1.natAbs))) :=
        (mulAC.comp hN hm1).of_eq (fun _ => rfl)
      exact (cintTest.comp (hl.pair hm2)).of_eq (fun _ => rfl) |>.to₂
    have h2 : Computable₂ (fun (z : (A × List P × A) × ℕ) (p : P) =>
        (groupLaurent z.1.1 p).all (fun t =>
          intTest (z.1.1, mulA (numA z.2) (mulA t.2 (powA z.1.2.2 t.1.natAbs))))) :=
      (allC (groupLaurentC.comp (fst.comp (fst.comp fst)) snd) h3).of_eq (fun _ => rfl)
    have hlp : Computable (fun z : (A × List P × A) × ℕ => z.1.2.1) := fst.comp (snd.comp fst)
    exact (Primrec.and.to_comp.comp h1 ((allC hlp h2).of_eq (fun _ => rfl))).of_eq (fun _ => rfl) |>.to₂
  obtain ⟨findN, cfindN, hfindN⟩ := FieldSysCommon.search ctestN
  let case1 : A × B × List P →. (Option B × A × A) := fun lsF =>
    let l := lsF.1
    let s := lsF.2.1
    let F := lsF.2.2
    (affProg (l, s, F.map (toPoly l), [[]])).bind fun oy =>
      match oy.1 with
      | some w => Part.some (some w, [], [])
      | none => (findN (l, F, oy.2)).map fun N => (none, oy.2, numA (N + 1))
  have ccase1 : Partrec case1 := by
    have hmapF : Computable (fun lsF : A × B × List P => lsF.2.2.map (toPoly lsF.1)) :=
      mapC (snd.comp snd) (toPolyC.comp (fst.comp fst) snd).to₂
    have haff : Partrec (fun lsF : A × B × List P => affProg (lsF.1, lsF.2.1, lsF.2.2.map (toPoly lsF.1), [[]])) :=
      caffProg.comp (fst.pair ((fst.comp snd).pair (hmapF.pair (const ([[]] : B)))))
    have hnone : Partrec (fun z : (A × B × List P) × (Option B × A) =>
        (findN (z.1.1, z.1.2.2, z.2.2)).map fun N => (none, z.2.2, numA (N + 1))) :=
      (cfindN.comp ((fst.comp fst).pair ((snd.comp (snd.comp fst)).pair (snd.comp snd)))).map
        ((const (none : Option B)).pair ((snd.comp (snd.comp fst)).pair
          (numAC.comp (Primrec.succ.to_comp.comp snd)))).to₂
    have hisSome : Computable (fun z : (A × B × List P) × (Option B × A) => z.2.1.isSome) :=
      (option_casesOn (fst.comp snd) (const false) (const true).to₂).of_eq
        (fun ⟨_, ⟨o, _⟩⟩ => by cases o <;> rfl)
    have hsome' : Partrec (fun z : (A × B × List P) × (Option B × A) =>
        Part.some (z.2.1, ([] : A), ([] : A))) :=
      ((fst.comp snd).pair (const (([] : A), ([] : A)))).partrec
    have hbr : Partrec₂ (fun (lsF : A × B × List P) (oy : Option B × A) =>
        match oy.1 with
        | some w => Part.some (some w, [], [])
        | none => (findN (lsF.1, lsF.2.2, oy.2)).map fun N => (none, oy.2, numA (N + 1))) :=
      (Partrec.cond hisSome hsome' hnone).of_eq (fun ⟨lsF, ⟨o, y⟩⟩ => by cases o <;> rfl)
    exact Partrec.bind haff hbr
  -- Top-level dispatch!
  let run : Inp →. (Option B × A × A) := fun inp =>
    let l := inp.1
    let s := inp.2.1
    let F := inp.2.2.1
    let b := inp.2.2.2
    let pPos := hasPos l F
    let pNeg := hasNeg l F
    if !pPos && !pNeg then case0 inp
    else if pPos && pNeg then c3Prog inp
    else if pPos then
      if b.isSome then c3Prog inp else case1 (l, s, F)
    else
      if b.isSome then (c3Prog (l, s, swapF F, b)).map (invertRes invA l)
      else (case1 (l, s, swapF F)).map (invertRes invA l)
  have crun : Partrec run := by
    have hpPos : Computable (fun inp : Inp => hasPos inp.1 inp.2.2.1) :=
      hasPosC.comp fst (fst.comp (snd.comp snd))
    have hpNeg : Computable (fun inp : Inp => hasNeg inp.1 inp.2.2.1) :=
      hasNegC.comp fst (fst.comp (snd.comp snd))
    have hbS : Computable (fun inp : Inp => inp.2.2.2.isSome) :=
      (option_casesOn (snd.comp (snd.comp snd)) (const false) (const true).to₂).of_eq
        (fun inp => by cases inp.2.2.2 <;> rfl)
    have hsw : Computable (fun inp : Inp => (inp.1, inp.2.1, swapF inp.2.2.1, inp.2.2.2)) :=
      fst.pair ((fst.comp snd).pair ((swapFC.comp (fst.comp (snd.comp snd))).pair
        (snd.comp (snd.comp snd))))
    have hinv_map : Computable₂ (fun (inp : Inp) (r : Option B × A × A) => invertRes invA inp.1 r) :=
      ((invertResC cinvA).comp (fst.comp fst) snd).to₂
    have hc1 : Partrec (fun inp : Inp => case1 (inp.1, inp.2.1, inp.2.2.1)) :=
      ccase1.comp (fst.pair ((fst.comp snd).pair (fst.comp (snd.comp snd))))
    have hc1s : Partrec (fun inp : Inp => (case1 (inp.1, inp.2.1, swapF inp.2.2.1)).map (invertRes invA inp.1)) :=
      (ccase1.comp (fst.pair ((fst.comp snd).pair (swapFC.comp (fst.comp (snd.comp snd)))))).map hinv_map
    have hc3s : Partrec (fun inp : Inp => (c3Prog (inp.1, inp.2.1, swapF inp.2.2.1, inp.2.2.2)).map (invertRes invA inp.1)) :=
      (cc3Prog.comp hsw).map hinv_map
    have hbr_neg : Partrec (fun inp : Inp =>
        if inp.2.2.2.isSome then (c3Prog (inp.1, inp.2.1, swapF inp.2.2.1, inp.2.2.2)).map (invertRes invA inp.1)
        else (case1 (inp.1, inp.2.1, swapF inp.2.2.1)).map (invertRes invA inp.1)) :=
      (Partrec.cond hbS hc3s hc1s).of_eq (fun inp => by cases inp.2.2.2.isSome <;> rfl)
    have hbr_pos : Partrec (fun inp : Inp => if inp.2.2.2.isSome then c3Prog inp else case1 (inp.1, inp.2.1, inp.2.2.1)) :=
      (Partrec.cond hbS cc3Prog hc1).of_eq (fun inp => by cases inp.2.2.2.isSome <;> rfl)
    have hbr2 : Partrec (fun inp : Inp =>
        if hasPos inp.1 inp.2.2.1 then
          if inp.2.2.2.isSome then c3Prog inp else case1 (inp.1, inp.2.1, inp.2.2.1)
        else
          if inp.2.2.2.isSome then (c3Prog (inp.1, inp.2.1, swapF inp.2.2.1, inp.2.2.2)).map (invertRes invA inp.1)
          else (case1 (inp.1, inp.2.1, swapF inp.2.2.1)).map (invertRes invA inp.1)) :=
      (Partrec.cond hpPos hbr_pos hbr_neg).of_eq (fun inp => by cases hasPos inp.1 inp.2.2.1 <;> rfl)
    have hbr1 : Partrec (fun inp : Inp =>
        if hasPos inp.1 inp.2.2.1 && hasNeg inp.1 inp.2.2.1 then c3Prog inp
        else if hasPos inp.1 inp.2.2.1 then
          if inp.2.2.2.isSome then c3Prog inp else case1 (inp.1, inp.2.1, inp.2.2.1)
        else
          if inp.2.2.2.isSome then (c3Prog (inp.1, inp.2.1, swapF inp.2.2.1, inp.2.2.2)).map (invertRes invA inp.1)
          else (case1 (inp.1, inp.2.1, swapF inp.2.2.1)).map (invertRes invA inp.1)) :=
      (Partrec.cond (Primrec.and.to_comp.comp hpPos hpNeg) cc3Prog hbr2).of_eq (fun inp => by
        cases hasPos inp.1 inp.2.2.1 && hasNeg inp.1 inp.2.2.1 <;> rfl)
    exact (Partrec.cond
      (Primrec.and.to_comp.comp (Primrec.not.to_comp.comp hpPos) (Primrec.not.to_comp.comp hpNeg))
      ccase0 hbr1).of_eq (fun inp => by
      dsimp only [run]
      cases (!hasPos inp.1 inp.2.2.1 && !hasNeg inp.1 inp.2.2.1) <;> rfl)
  -- Proof of correctness for each branch!
  refine ⟨run, crun, ?_⟩
  intro K _ _ a l hv s F b σ hσ2 hb
  have hint' : ∀ u : A, intTest (l, u) = true ↔ IsIntegral ℤ (val a u) :=
    fun u => hintTest K a l hv u
  have hinvA' : ∀ u : A, val a u ≠ 0 → val a (invA (l, u)) = (val a u)⁻¹ :=
    fun u hu => eq_inv_of_mul_eq_one_right (hinvA K a l hv u hu).1
  -- Helper proof for Case 1 on any `F'` with `hasPos l F' = true`, `hasNeg l F' = false`, `b = none`
  have hcase1_ok : ∀ (F' : List P), hasNeg l F' = false →
      ∃ r ∈ case1 (l, s, F'),
        let Y' := {x : K | x ≠ 0 ∧ ∀ p ∈ F', evL a (x, x⁻¹) p ∈ Osub a s}
        (∀ w ∈ r.1, ∀ x : K, (x ∈ w.map (val a) ↔ x ∈ Y')) ∧
        (r.1 = none → let y := val a r.2.1; let c := val a r.2.2;
          y ∈ Y' ∧ Function.Injective (fun n : ℕ => y * c ^ n) ∧
          (∀ n : ℕ, y * c ^ n ≠ 0) ∧
          ∀ p ∈ F', ∃ U : List (K × K),
            (∀ t ∈ U, t.2 ∈ Osub a s ∧ t.1 * (t.2 - 1) ∈ Osub a s) ∧
            ∀ n : ℕ, evL a (y * c ^ n, (y * c ^ n)⁻¹) p = (U.map (fun t => t.1 * t.2 ^ n)).sum) := by
    intro F' hnegF'
    have hnn : ∀ p ∈ F', ∀ t ∈ groupLaurent l p, 0 ≤ t.1 := by
      intro p hp t ht
      by_contra hlt; push_neg at hlt
      have htrue : hasNeg l F' = true := by
        simp only [hasNeg, List.any_eq_true, hasNegP, decide_eq_true_eq]
        exact ⟨p, hp, t, ht, hlt⟩
      rw [htrue] at hnegF'; exact Bool.noConfusion hnegF'
    obtain ⟨oy, hoy_mem, hoy_ans⟩ := haffProg K a l hv s (F'.map (toPoly l)) [[]]
    have hset_eq : {x : K | x ∉ ([[]] : B).map (val a) ∧
        ∀ q ∈ F'.map (toPoly l), evL a (x, 0) q ∈ Osub a s} =
        {x : K | x ≠ 0 ∧ ∀ p ∈ F', evL a (x, x⁻¹) p ∈ Osub a s} := by
      ext x
      simp only [Set.mem_setOf_eq, List.map_cons, List.map_nil, List.mem_singleton,
        show val a [] = 0 by simp [val, pol], List.mem_map]
      constructor
      · rintro ⟨hx0, hq⟩
        exact ⟨hx0, fun p hp => by rw [← evL_toPoly hv.1 (hnn p hp) hx0]; exact hq _ ⟨p, hp, rfl⟩⟩
      · rintro ⟨hx0, hp⟩
        refine ⟨hx0, fun q hq => ?_⟩
        obtain ⟨p, hpF, rfl⟩ := hq
        rw [evL_toPoly hv.1 (hnn p hpF) hx0]
        exact hp p hpF
    cases ho : oy.1 with
    | some w =>
      rw [ho] at hoy_ans
      refine ⟨(some w, [], []), Part.mem_bind_iff.mpr ⟨oy, hoy_mem, by simp [ho]⟩, ?_, fun h => by simp at h⟩
      intro w' hw' x
      simp only [Option.mem_def, Option.some.injEq] at hw'
      subst hw'
      have h1 := hoy_ans.2 x
      change x ∈ w.map (val a) ↔ x ∈ {x : K | x ∉ ([[]] : B).map (val a) ∧
          ∀ q ∈ F'.map (toPoly l), evL a (x, 0) q ∈ Osub a s} at h1
      rwa [hset_eq] at h1
    | none =>
      rw [ho] at hoy_ans
      have hy_in : val a oy.2 ∈ {x : K | x ≠ 0 ∧ ∀ p ∈ F', evL a (x, x⁻¹) p ∈ Osub a s} := by
        rw [← hset_eq]
        exact hoy_ans.2
      have hexN : ∃ N : ℕ, testN (l, F', oy.2) N = true := by
        let vals : List K := F'.flatMap fun p =>
          (groupLaurent l p).map fun t => val a t.2 * (val a oy.2) ^ t.1.natAbs
        obtain ⟨N, hNpos, hNint⟩ := AffineParameter.allInt vals.toFinset
        refine ⟨N, ?_⟩
        simp only [testN, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨hNpos, fun p hp t ht => ?_⟩
        rw [hint', val_mulA, val_mulA, val_numA, val_powA]
        exact hNint _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, List.mem_map_of_mem ht⟩))
      obtain ⟨N, hN_mem, hN_ok⟩ := hfindN (l, F', oy.2) hexN
      simp only [testN, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hN_ok
      have hN_pos : 0 < N := hN_ok.1
      refine ⟨(none, oy.2, numA (N + 1)),
        Part.mem_bind_iff.mpr ⟨oy, hoy_mem, by simp only [ho]; exact Part.mem_map _ hN_mem⟩,
        fun w hw => by simp at hw, fun _ => ?_⟩
      have hc_val : val a (numA (N + 1)) = ((N + 1 : ℕ) : K) := val_numA a (N + 1)
      have hc_not_rot : val a (numA (N + 1)) ≠ 0 ∧ ∀ m : ℕ, 1 ≤ m → (val a (numA (N + 1))) ^ m ≠ 1 := by
        rw [hc_val]
        refine ⟨Nat.cast_ne_zero.mpr (by omega), fun m hm hpow => ?_⟩
        have hgt : 1 < (N + 1) ^ m := one_lt_pow₀ (by omega) (by omega)
        have hcast : (((N + 1) ^ m : ℕ) : K) = (1 : ℕ) := by simpa using hpow
        have heq : (N + 1) ^ m = 1 := Nat.cast_injective hcast
        omega
      refine ⟨hy_in, injective_orbit_of_not_root hy_in.1 hc_not_rot.1 hc_not_rot.2,
        fun n => mul_ne_zero hy_in.1 (pow_ne_zero n hc_not_rot.1), fun p hp => ?_⟩
      let y := val a oy.2
      let c := val a (numA (N + 1))
      refine ⟨(groupLaurent l p).map (fun t => (val a t.2 * y ^ t.1, c ^ t.1)), ?_, ?_⟩
      · intro u hu
        rw [List.mem_map] at hu
        obtain ⟨t, ht, rfl⟩ := hu
        have hk : 0 ≤ t.1 := hnn p hp t ht
        have heq : (t.1.natAbs : ℤ) = t.1 := Int.natAbs_of_nonneg hk
        have hcO : c ∈ Osub a s := by
          dsimp only [c]; rw [hc_val]; exact Algebra.subset_adjoin (Set.mem_union_right _ (isIntegral_natCast _))
        refine ⟨by dsimp only; rw [← heq, zpow_natCast]; exact (Osub a s).pow_mem hcO _, ?_⟩
        rw [← heq, zpow_natCast, zpow_natCast]
        have hint_t := hN_ok.2 p hp t ht
        rw [hint', val_mulA, val_mulA, val_numA, val_powA] at hint_t
        have hsub_div : ∃ q : ℕ, (N + 1) ^ t.1.natAbs - 1 = N * q ∧ 1 ≤ (N + 1) ^ t.1.natAbs := by
          have hge1 : 1 ≤ (N + 1) ^ t.1.natAbs := Nat.one_le_pow _ _ (by omega)
          have hdvd : N ∣ (N + 1) ^ t.1.natAbs - 1 := by
            have := Nat.sub_dvd_pow_sub_pow (N + 1) 1 t.1.natAbs
            simpa using this
          obtain ⟨q, hq⟩ := hdvd
          exact ⟨q, hq, hge1⟩
        obtain ⟨q, hq, hge1⟩ := hsub_div
        have hK : c ^ t.1.natAbs - 1 = (N : K) * (q : K) := by
          dsimp only [c]
          rw [hc_val, ← Nat.cast_pow, ← Nat.cast_mul, ← hq, Nat.cast_sub hge1, Nat.cast_one]
        rw [hK]
        have hmul_eq : val a t.2 * y ^ t.1.natAbs * ((N : K) * (q : K)) =
            ((N : K) * (val a t.2 * y ^ t.1.natAbs)) * (q : K) := by ring
        rw [hmul_eq]
        exact (Osub a s).mul_mem (Algebra.subset_adjoin (Set.mem_union_right _ hint_t))
          (Algebra.subset_adjoin (Set.mem_union_right _ (isIntegral_natCast q)))
      · intro n
        rw [evL_eq_sum_groupLaurent hv.1 p (mul_ne_zero hy_in.1 (pow_ne_zero n hc_not_rot.1)), List.map_map]
        congr 1
        apply List.map_congr_left
        intro t _
        simp only [Function.comp_apply, mul_zpow, ← zpow_natCast, ← zpow_mul, mul_comm t.1 (n : ℤ)]
        ring
  -- Now dispatch on `hasPos l F` and `hasNeg l F`!
  dsimp only [run]
  cases hPos : hasPos l F with
  | false =>
    cases hNeg : hasNeg l F with
    | false =>
      -- Case 0: all `p ∈ F` are constant!
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
      have hconst_ev : ∀ p ∈ F, ∀ x : K, x ≠ 0 → evL a (x, x⁻¹) p = val a (coeffZ p 0) := by
        intro p hp x hx
        rw [evL_eq_sum_groupLaurent hv.1 p hx]
        have hzero : ∀ t ∈ groupLaurent l p, t.1 = 0 := by
          intro t ht
          have h1 : ¬ 0 < t.1 := fun hgt => by
            have : hasPos l F = true := by
              simp only [hasPos, List.any_eq_true, hasPosP, decide_eq_true_eq]
              exact ⟨p, hp, t, ht, hgt⟩
            rw [this] at hPos; exact Bool.noConfusion hPos
          have h2 : ¬ t.1 < 0 := fun hlt => by
            have : hasNeg l F = true := by
              simp only [hasNeg, List.any_eq_true, hasNegP, decide_eq_true_eq]
              exact ⟨p, hp, t, ht, hlt⟩
            rw [this] at hNeg; exact Bool.noConfusion hNeg
          omega
        by_cases h0 : val a (coeffZ p 0) = 0
        · have hempty : groupLaurent l p = [] := by
            cases hL : groupLaurent l p with
            | nil => rfl
            | cons t ts =>
              have ht := hzero t (hL ▸ List.mem_cons_self ..)
              have hm := groupLaurent_mem hv.1 p t.1 t.2 (hL ▸ List.mem_cons_self ..)
              rw [ht] at hm
              exact absurd (hm.1 ▸ h0) hm.2.1
          rw [hempty, h0]; simp
        · have hmem0 : (0, coeffZ p 0) ∈ groupLaurent l p := by
            rw [mem_groupLaurent_iff hv.1]
            · exact h0
            · exact mem_expList_of_le (Nat.zero_le _) (Nat.zero_le _)
          -- Every element of `groupLaurent l p` equals `(0, coeffZ p 0)` and `groupLaurent l p` is Nodup
          have hnd : (groupLaurent l p).Nodup := by
            have aux (E : List ℤ) (hE : E.Nodup) :
                (E.foldr (fun k r => if isZeroA l (coeffZ p k) then r else (k, coeffZ p k) :: r) []).Nodup := by
              induction E with
              | nil => simp
              | cons k E ih =>
                rw [List.nodup_cons] at hE
                simp only [List.foldr_cons]
                split_ifs
                · exact ih hE.2
                · rw [List.nodup_cons]
                  refine ⟨fun hm => hE.1 ?_, ih hE.2⟩
                  have hfst : ∀ M : List ℤ, (k, coeffZ p k) ∈ M.foldr
                      (fun k' r => if isZeroA l (coeffZ p k') then r else (k', coeffZ p k') :: r) [] →
                      k ∈ M := by
                    intro M
                    induction M with
                    | nil => simp
                    | cons u M ihM =>
                      simp only [List.foldr_cons]; split_ifs
                      · intro h; exact List.mem_cons_of_mem _ (ihM h)
                      · intro h; rcases List.mem_cons.mp h with heq | h
                        · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; exact List.mem_cons_self ..
                        · exact List.mem_cons_of_mem _ (ihM h)
                  exact hfst E hm
            exact aux (expList (maxExp p)) (expList_nodup _)
          have hsingle : groupLaurent l p = [(0, coeffZ p 0)] := by
            cases hL : groupLaurent l p with
            | nil => rw [hL] at hmem0; simp at hmem0
            | cons t ts =>
              have ht1 : t.1 = 0 := hzero t (hL ▸ List.mem_cons_self ..)
              have ht2 : t.2 = coeffZ p 0 := by
                have := (groupLaurent_mem hv.1 p t.1 t.2 (hL ▸ List.mem_cons_self ..)).1
                rwa [ht1] at this
              have hteq : t = (0, coeffZ p 0) := Prod.ext ht1 ht2
              subst hteq
              cases ts with
              | nil => rfl
              | cons u us =>
                rw [hL, List.nodup_cons] at hnd
                have hu1 : u.1 = 0 := hzero u (hL ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
                have hu2 : u.2 = coeffZ p 0 := by
                  have := (groupLaurent_mem hv.1 p u.1 u.2 (hL ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
                  rwa [hu1] at this
                have hueq : u = (0, coeffZ p 0) := Prod.ext hu1 hu2
                exact absurd (hueq ▸ List.mem_cons_self ..) hnd.1
          rw [hsingle]; simp
      obtain ⟨ok, hok_mem, hok_iff⟩ := all_ok (xs := fun z : A × B × List P => z.2.2)
        (f := fun w : (A × B × List P) × P => checkO (w.1.1, w.1.2.1, coeffZ w.2 0))
        (u := (l, s, F)) (P := fun p => val a (coeffZ p 0) ∈ Osub a s)
        (fun p _ => hcheckO K a l hv s (coeffZ p 0))
      cases ok with
      | false =>
        have hnot : ¬ ∀ p ∈ F, val a (coeffZ p 0) ∈ Osub a s := fun h => Bool.false_ne_true (hok_iff.mpr h)
        refine ⟨(some [], [], []), Part.mem_bind_iff.mpr ⟨false, hok_mem, Part.mem_some _⟩,
          ?_, fun h => by simp at h⟩
        intro w hw x
        simp only [Option.mem_def, Option.some.injEq] at hw
        subst hw
        simp only [List.map_nil, List.not_mem_nil, false_iff, Set.mem_setOf_eq]
        rintro ⟨hx0, _, hxF⟩
        exact hnot (fun p hp => by rw [← hconst_ev p hp x hx0]; exact hxF p hp)
      | true =>
        have hallO : ∀ p ∈ F, val a (coeffZ p 0) ∈ Osub a s := hok_iff.mp rfl
        cases hb_eq : b with
        | none =>
          refine ⟨(none, [1], [2]), Part.mem_bind_iff.mpr ⟨true, hok_mem, by simp [hb_eq]⟩,
            fun w hw => by simp at hw, fun _ => ?_⟩
          have h1 : val a [1] = (1 : K) := by simp [val, pol]
          have h2 : val a [2] = (2 : K) := by simp [val, pol]
          refine ⟨⟨by rw [h1]; exact one_ne_zero, by simp, fun p hp => by
              rw [hconst_ev p hp _ (by rw [h1]; exact one_ne_zero)]; exact hallO p hp⟩,
            injective_orbit_of_not_root (by rw [h1]; exact one_ne_zero) (by rw [h2]; norm_num) (fun m hm hpow => by
              rw [h2] at hpow
              have hgt : 1 < 2 ^ m := one_lt_pow₀ (by decide) (by omega)
              have hc : ((2 ^ m : ℕ) : K) = (1 : ℕ) := by simpa using hpow
              have : 2 ^ m = 1 := Nat.cast_injective hc
              omega),
            fun n => ⟨mul_ne_zero (by rw [h1]; exact one_ne_zero) (pow_ne_zero n (by rw [h2]; norm_num)), by simp⟩,
            fun p hp => ⟨[(val a (coeffZ p 0), 1)], by simp [(Osub a s).one_mem], fun n => by
              rw [hconst_ev p hp _ (mul_ne_zero (by rw [h1]; exact one_ne_zero) (pow_ne_zero n (by rw [h2]; norm_num)))]
              simp⟩⟩
        | some t =>
          have ht := hb t (by simp [hb_eq])
          have hne_q : ∀ q : ℕ, (q : K) ≠ σ a ∧ (q : K) ≠ a := by
            intro q
            constructor
            · intro h
              have h1 := congrArg σ h
              rw [map_natCast, hσ2] at h1
              exact ht.2 (h.symm.trans h1)
            · intro h
              have h1 := congrArg σ h
              rw [map_natCast] at h1
              exact ht.2 (h.symm.trans h1).symm
          have hval_cand : ∀ q : ℕ, val a (normCand l t q) = ((q : K) - a) / ((q : K) - σ a) := by
            intro q
            have hden : val a (subA (numA q) t) ≠ 0 := by
              rw [val_subA, val_numA, ht.1]; exact sub_ne_zero.mpr (hne_q q).1
            dsimp only [normCand]; rw [val_mulA, hinvA' _ hden, val_subA, val_subA, val_numA, ht.1,
              show val a [0, 1] = a by simp [val, pol], div_eq_mul_inv]
          have hexQ : ∃ q : ℕ, testQ (l, t) q = true := by
            -- `q ↦ ((q : K) - a) / ((q : K) - σ a)` is injective on `ℕ`, while roots of unity are finite!
            have hinjQ : Function.Injective (fun q : ℕ => ((q : K) - a) / ((q : K) - σ a)) := by
              intro q₁ q₂ h
              have h1 := sub_ne_zero.mpr (hne_q q₁).1
              have h2 := sub_ne_zero.mpr (hne_q q₂).1
              rw [div_eq_div_iff h1 h2] at h
              have h3 : ((q₁ : K) - (q₂ : K)) * (a - σ a) = 0 := by linear_combination h
              have h4 : (q₁ : K) = (q₂ : K) := sub_eq_zero.mp
                ((mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr ht.2.symm))
              exact Nat.cast_injective h4
            let rots : Set K := ⋃ m ∈ Finset.Icc 1 (rootBound l), {z : K | z ^ m = 1}
            have hfin_rots : rots.Finite := by
              apply Set.Finite.biUnion (Finset.finite_toSet _)
              intro m hm
              have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp hm).1
              have hne : (Polynomial.X ^ m - 1 : Polynomial K) ≠ 0 := by
                intro h0
                have hc := congrArg (fun p => p.coeff m) h0
                simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one, show m ≠ 0 by omega] at hc
              apply Set.Finite.subset (Polynomial.finite_setOf_isRoot hne)
              intro z hz
              simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, Polynomial.eval_sub,
                Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hz ⊢
              rw [hz, sub_self]
            have hnot_sub : ¬ Set.range (fun q : ℕ => ((q : K) - a) / ((q : K) - σ a)) ⊆ rots := by
              intro hsub
              exact (Set.infinite_range_of_injective hinjQ) (hfin_rots.subset hsub)
            rw [Set.not_subset] at hnot_sub
            obtain ⟨_, ⟨q, rfl⟩, hq_not⟩ := hnot_sub
            refine ⟨q, ?_⟩
            dsimp only [testQ]; rw [isNotRootOfUnity_iff hv, hval_cand q]
            refine ⟨div_ne_zero (sub_ne_zero.mpr (hne_q q).2) (sub_ne_zero.mpr (hne_q q).1), fun m hm hpow => ?_⟩
            obtain ⟨hn_pos, hn_le, hn_pow⟩ := root_of_unity_order_le
              (div_ne_zero (sub_ne_zero.mpr (hne_q q).2) (sub_ne_zero.mpr (hne_q q).1)) m hm hpow
            have hdeg : Module.finrank ℚ K ≤ l.length := (exists_bounded_unit_family (K := K) hv).2.1
            have hle : orderOf (((q : K) - a) / ((q : K) - σ a)) ≤ rootBound l :=
              hn_le.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hdeg 2))
            exact hq_not (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hn_pos, hle⟩) hn_pow)
          obtain ⟨q, hq_mem, hq_ok⟩ := hfindQ (l, t) hexQ
          have hnot_rot := (isNotRootOfUnity_iff hv _).mp hq_ok
          have hc_norm : val a (normCand l t q) * σ (val a (normCand l t q)) = 1 := by
            rw [hval_cand q, map_div₀, map_sub, map_sub, map_natCast, hσ2]
            have h1 := sub_ne_zero.mpr (hne_q q).1
            have h2 := sub_ne_zero.mpr (hne_q q).2
            field_simp [h1, h2]
          refine ⟨((none : Option B), ([1] : A), normCand l t q),
            Part.mem_bind_iff.mpr ⟨true, hok_mem, by simp only [hb_eq]; exact Part.mem_map _ hq_mem⟩,
            fun w hw => by simp at hw, fun _ => ?_⟩
          have h1 : val a [1] = (1 : K) := by simp [val, pol]
          refine ⟨⟨by rw [h1]; exact one_ne_zero, fun _ => by simp [h1], fun p hp => by
              rw [hconst_ev p hp _ (by rw [h1]; exact one_ne_zero)]; exact hallO p hp⟩,
            injective_orbit_of_not_root (by rw [h1]; exact one_ne_zero) hnot_rot.1 hnot_rot.2,
            fun n => ⟨mul_ne_zero (by rw [h1]; exact one_ne_zero) (pow_ne_zero n hnot_rot.1), fun _ => by
              rw [h1, one_mul, map_pow, ← mul_pow, hc_norm, one_pow]⟩,
            fun p hp => ⟨[(val a (coeffZ p 0), 1)], by simp [(Osub a s).one_mem], fun n => by
              rw [hconst_ev p hp _ (mul_ne_zero (by rw [h1]; exact one_ne_zero) (pow_ne_zero n hnot_rot.1))]
              simp⟩⟩
    | true =>
      -- `hasPos = false`, `hasNeg = true`!
      simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hPosSw : hasPos l (swapF F) = true := by rw [hasPos_swapF hv.1, hNeg]
      have hNegSw : hasNeg l (swapF F) = false := by rw [hasNeg_swapF hv.1, hPos]
      cases hbS : b.isSome with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨r, hr_mem, hr_spec⟩ := hc3Prog K a l hv s (swapF F) b σ hσ2 hb
          (Or.inr ⟨hbS, hPosSw, hNegSw⟩)
        exact ⟨invertRes invA l r, Part.mem_map _ hr_mem,
          by simpa [hbS] using invertRes_spec hv hinvA' hr_spec⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨r, hr_mem, hr_spec⟩ := hcase1_ok (swapF F) hNegSw
        have hr_spec' :
          (let Ys := {x : K | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧
            ∀ p ∈ swapF F, evL a (x, x⁻¹) p ∈ Osub a s}
          (∀ w ∈ r.1, ∀ x : K, (x ∈ w.map (val a) ↔ x ∈ Ys)) ∧
          (r.1 = none → let y := val a r.2.1; let c := val a r.2.2;
            y ∈ Ys ∧ Function.Injective (fun n : ℕ => y * c ^ n) ∧
            (∀ n : ℕ, y * c ^ n ≠ 0 ∧ (b.isSome = true → (y * c ^ n) * σ (y * c ^ n) = 1)) ∧
            ∀ p ∈ swapF F, ∃ U : List (K × K),
              (∀ t ∈ U, t.2 ∈ Osub a s ∧ t.1 * (t.2 - 1) ∈ Osub a s) ∧
              ∀ n : ℕ, evL a (y * c ^ n, (y * c ^ n)⁻¹) p = (U.map (fun t => t.1 * t.2 ^ n)).sum)) := by
          simpa [hbS] using hr_spec
        exact ⟨invertRes invA l r, Part.mem_map _ hr_mem,
          by simpa [hbS] using invertRes_spec hv hinvA' hr_spec'⟩
  | true =>
    cases hNeg : hasNeg l F with
    | true =>
      -- Case 3A: `hasPos = true ∧ hasNeg = true`
      simp only [Bool.not_true, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      exact hc3Prog K a l hv s F b σ hσ2 hb (Or.inl ⟨hPos, hNeg⟩)
    | false =>
      -- `hasPos = true ∧ hasNeg = false`
      simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      cases hbS : b.isSome with
      | true =>
        simp only [↓reduceIte]
        simpa [hbS] using hc3Prog K a l hv s F b σ hσ2 hb (Or.inr ⟨hbS, hPos, hNeg⟩)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨r, hr_mem, hr_spec⟩ := hcase1_ok F hNeg
        exact ⟨r, hr_mem, by simpa [hbS] using hr_spec⟩

end LaurentOrbitMain

theorem Conjectures.CenterManuscripts.LaurentOrbitSearch : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let orbit := fun {K : Type} [Field K] (R : Subalgebra ℤ K) (U : List (K × K)) (n : ℕ) => (U.map (fun t => t.1 * t.2^n)).sum; let ok := fun {K : Type} [Field K] (R : Subalgebra ℤ K) (U : List (K × K)) => ∀ t ∈ U, t.2 ∈ R ∧ t.1 * (t.2 - 1) ∈ R; ∃ f : A × B × List P × Option A →. (Option B × A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (F : List P) (b : Option A) (σ : K ≃ₐ[ℚ] K), (∀ y : K, σ (σ y) = y) → (∀ t ∈ b, val a t = σ a ∧ σ a ≠ a) → ∃ r ∈ f (l,s,F,b), let Y := {x | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧ ∀ p ∈ F, ev a (x,x⁻¹) p ∈ O a s}; (∀ w ∈ r.1, ∀ x : K, (x ∈ w.map (val a) ↔ x ∈ Y)) ∧ (r.1 = none → let y := val a r.2.1; let c := val a r.2.2; y ∈ Y ∧ Function.Injective (fun n : ℕ => y*c^n) ∧ (∀ n : ℕ, y*c^n ≠ 0 ∧ (b.isSome = true → (y*c^n) * σ (y*c^n) = 1)) ∧ ∀ p ∈ F, ∃ U : List (K × K), ok (O a s) U ∧ ∀ n : ℕ, ev a (y*c^n,(y*c^n)⁻¹) p = orbit (O a s) U n)) := by
  classical
  intro A P pol valid val Z B T S R O ev orbit ok
  exact LaurentOrbitMain.solve
