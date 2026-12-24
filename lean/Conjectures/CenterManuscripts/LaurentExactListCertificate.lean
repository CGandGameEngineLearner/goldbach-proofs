import Mathlib
import Conjectures.CenterManuscripts.LaurentOrbitSearch
import Conjectures.CenterManuscripts.LaurentOrbitDifferences

private lemma lelc_partrec_to_evaln {α β : Type} [Primcodable α] [Primcodable β]
    {f : α →. β} (hf : Partrec f) :
    ∃ step : α × ℕ → Option β, Computable step ∧
      ∀ x y, y ∈ f x ↔ ∃ n, step (x, n) = some y := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  let step : α × ℕ → Option β := fun p =>
    Option.casesOn (Nat.Partrec.Code.evaln p.2 c (Encodable.encode p.1)) none
      (Encodable.decode (α := β))
  have hstep : Computable step := by
    have hev : Computable (fun p : α × ℕ =>
        Nat.Partrec.Code.evaln p.2 c (Encodable.encode p.1)) :=
      Nat.Partrec.Code.primrec_evaln.to_comp.comp
        ((Computable.snd.pair (Computable.const c)).pair (Computable.encode.comp Computable.fst))
    exact Computable.option_casesOn hev (Computable.const none)
      (Computable.decode.comp Computable.snd).to₂
  refine ⟨step, hstep, fun x y => ?_⟩
  have heval : c.eval (Encodable.encode x) = (f x).map Encodable.encode := by
    rw [hc]
    simp [Encodable.encodek]
  constructor
  · intro hy
    have hmem : Encodable.encode y ∈ c.eval (Encodable.encode x) := by
      rw [heval]
      exact Part.mem_map Encodable.encode hy
    obtain ⟨n, hn⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    refine ⟨n, ?_⟩
    dsimp only [step]
    rw [Option.mem_def.mp hn]
    exact Encodable.encodek y
  · rintro ⟨n, hn⟩
    dsimp only [step] at hn
    cases hev : Nat.Partrec.Code.evaln n c (Encodable.encode x) with
    | none => simp [hev] at hn
    | some m =>
      simp only [hev] at hn
      have hm_eval : m ∈ c.eval (Encodable.encode x) :=
        Nat.Partrec.Code.evaln_sound hev
      rw [heval, Part.mem_map_iff] at hm_eval
      obtain ⟨y', hy', rfl⟩ := hm_eval
      rw [Encodable.encodek] at hn
      cases hn
      exact hy'

theorem Conjectures.CenterManuscripts.LaurentExactListCertificate : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; ∃ check : (A × B × List P × Option A) × B × ℕ → Bool, Computable check ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (F : List P) (b : Option A) (σ : K ≃ₐ[ℚ] K), (∀ y : K, σ (σ y) = y) → (∀ t ∈ b, val a t = σ a ∧ σ a ≠ a) → let Y := {x | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧ ∀ p ∈ F, ev a (x,x⁻¹) p ∈ O a s}; ∀ w : B, ((∃ n : ℕ, check ((l,s,F,b),w,n) = true) ↔ ∀ x : K, (x ∈ w.map (val a) ↔ x ∈ Y))) := by
  classical
  dsimp only
  obtain ⟨f, hf_rec, hf_spec⟩ := Conjectures.CenterManuscripts.LaurentOrbitSearch
  obtain ⟨step, hstepC, hstep_iff⟩ := lelc_partrec_to_evaln hf_rec
  let sameList : List ℚ → List (List ℚ) → List (List ℚ) → Bool := fun l w w₀ =>
    w.all (fun u => w₀.any (fun v => FieldSysCommon.eqA l u v)) &&
    w₀.all (fun v => w.any (fun u => FieldSysCommon.eqA l u v))
  have hsameC : Computable (fun t : List ℚ × List (List ℚ) × List (List ℚ) =>
      sameList t.1 t.2.1 t.2.2) := by
    have h1a : Computable₂ (fun (p : (List ℚ × List (List ℚ) × List (List ℚ)) × List ℚ) (v : List ℚ) =>
        FieldSysCommon.eqA p.1.1 p.2 v) :=
      (FieldSysCommon.eqAC.comp
        ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          ((Computable.snd.comp Computable.fst).pair Computable.snd))).to₂
    have h1b : Computable₂ (fun (t : List ℚ × List (List ℚ) × List (List ℚ)) (u : List ℚ) =>
        t.2.2.any (fun v => FieldSysCommon.eqA t.1 u v)) :=
      (FieldSysCommon.anyC (Computable.snd.comp (Computable.snd.comp Computable.fst)) h1a).to₂
    have h1 : Computable (fun t : List ℚ × List (List ℚ) × List (List ℚ) =>
        t.2.1.all (fun u => t.2.2.any (fun v => FieldSysCommon.eqA t.1 u v))) :=
      FieldSysCommon.allC (Computable.fst.comp Computable.snd) h1b
    have h2a : Computable₂ (fun (p : (List ℚ × List (List ℚ) × List (List ℚ)) × List ℚ) (u : List ℚ) =>
        FieldSysCommon.eqA p.1.1 u p.2) :=
      (FieldSysCommon.eqAC.comp
        ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          (Computable.snd.pair (Computable.snd.comp Computable.fst)))).to₂
    have h2b : Computable₂ (fun (t : List ℚ × List (List ℚ) × List (List ℚ)) (v : List ℚ) =>
        t.2.1.any (fun u => FieldSysCommon.eqA t.1 u v)) :=
      (FieldSysCommon.anyC (Computable.fst.comp (Computable.snd.comp Computable.fst)) h2a).to₂
    have h2 : Computable (fun t : List ℚ × List (List ℚ) × List (List ℚ) =>
        t.2.2.all (fun v => t.2.1.any (fun u => FieldSysCommon.eqA t.1 u v))) :=
      FieldSysCommon.allC (Computable.snd.comp Computable.snd) h2b
    exact (Primrec.and.to_comp.comp h1 h2).of_eq fun _ => rfl
  let gOut : (List ℚ × List (List ℚ)) × (Option (List (List ℚ)) × List ℚ × List ℚ) → Bool :=
    fun p => Option.casesOn p.2.1 false fun w₀ => sameList p.1.1 p.1.2 w₀
  have hgOut : Computable gOut :=
    Computable.option_casesOn (Computable.fst.comp Computable.snd) (Computable.const false)
      (hsameC.comp
        ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd))).to₂
  let check : (List ℚ × List (List ℚ) × List (List (List ℚ × ℕ × ℕ)) × Option (List ℚ)) ×
      List (List ℚ) × ℕ → Bool := fun z =>
    Option.casesOn (step (z.1, z.2.2)) false fun r => gOut ((z.1.1, z.2.1), r)
  have hcheckC : Computable check :=
    Computable.option_casesOn
      (hstepC.comp (Computable.fst.pair (Computable.snd.comp Computable.snd)))
      (Computable.const false)
      (hgOut.comp
        (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          (Computable.fst.comp (Computable.snd.comp Computable.fst))).pair
          Computable.snd)).to₂
  refine ⟨check, hcheckC, ?_⟩
  intro K _ _ a l hval s F b σ hσ hb w
  obtain ⟨r, hr_mem, hfin, hinf⟩ := hf_spec K a l hval s F b σ hσ hb
  have hsame_iff : ∀ w₀ : List (List ℚ), sameList l w w₀ = true ↔
      ∀ x : K, (x ∈ w.map (FieldSysCommon.val a) ↔ x ∈ w₀.map (FieldSysCommon.val a)) := by
    intro w₀
    simp only [sameList, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      FieldSysCommon.eqA_iff a hval.1]
    constructor
    · rintro ⟨h1, h2⟩ x
      simp only [List.mem_map]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨v, hv, huv⟩ := h1 u hu
        exact ⟨v, hv, huv.symm⟩
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨u, hu, huv⟩ := h2 v hv
        exact ⟨u, hu, huv⟩
    · intro hx
      refine ⟨fun u hu => ?_, fun v hv => ?_⟩
      · have hmem : FieldSysCommon.val a u ∈ w₀.map (FieldSysCommon.val a) :=
          (hx (FieldSysCommon.val a u)).mp (List.mem_map.mpr ⟨u, hu, rfl⟩)
        obtain ⟨v, hv, huv⟩ := List.mem_map.mp hmem
        exact ⟨v, hv, huv.symm⟩
      · have hmem : FieldSysCommon.val a v ∈ w.map (FieldSysCommon.val a) :=
          (hx (FieldSysCommon.val a v)).mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)
        obtain ⟨u, hu, huv⟩ := List.mem_map.mp hmem
        exact ⟨u, hu, huv⟩
  constructor
  · rintro ⟨n, hn⟩
    dsimp only [check, gOut] at hn
    cases hst : step ((l, s, F, b), n) with
    | none => simp [hst] at hn
    | some r' =>
      simp only [hst] at hn
      have hr'_mem : r' ∈ f (l, s, F, b) := (hstep_iff (l, s, F, b) r').mpr ⟨n, hst⟩
      have hr'_eq : r' = r := Part.mem_unique hr'_mem hr_mem
      subst hr'_eq
      cases hr1 : r'.1 with
      | none => simp [hr1] at hn
      | some w₀ =>
        simp only [hr1] at hn
        intro x
        exact ((hsame_iff w₀).mp hn x).trans (hfin w₀ hr1 x)
  · intro hw
    cases hr1 : r.1 with
    | none =>
      exfalso
      obtain ⟨hyY, hinj, hnz, horb⟩ := hinf hr1
      dsimp only at hyY hinj hnz horb
      let O' : Subalgebra ℤ K :=
        Algebra.adjoin ℤ ((↑(s.map (FieldSysCommon.val a)).toFinset : Set K) ∪ {x : K | IsIntegral ℤ x})
      let Y' : Set K :=
        {x : K | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧
          ∀ p ∈ F, (p.map (fun t => FieldSysCommon.val a t.1 * x ^ t.2.1 * x⁻¹ ^ t.2.2)).sum ∈ O'}
      have hmem : ∀ n : ℕ, FieldSysCommon.val a r.2.1 * (FieldSysCommon.val a r.2.2) ^ n ∈ Y' := by
        intro n
        refine ⟨(hnz n).1, (hnz n).2, fun p hp => ?_⟩
        obtain ⟨U, hok, heq⟩ := horb p hp
        have h0eq : (p.map (fun t => FieldSysCommon.val a t.1 *
            (FieldSysCommon.val a r.2.1) ^ t.2.1 * (FieldSysCommon.val a r.2.1)⁻¹ ^ t.2.2)).sum =
            (U.map (fun t => t.1 * t.2 ^ 0)).sum := by
          have h0' := heq 0
          dsimp only [FieldSysCommon.val, FieldSysCommon.pol]
          simpa only [pow_zero, mul_one] using h0'
        have h0 : (U.map (fun t => t.1 * t.2 ^ 0)).sum ∈ O' :=
          h0eq ▸ hyY.2.2 p hp
        have hdiff : (U.map (fun t => t.1 * t.2 ^ n)).sum ∈ O' :=
          Conjectures.CenterManuscripts.LaurentOrbitDifferences K O' U hok h0 n
        have hne : (p.map (fun t => FieldSysCommon.val a t.1 *
            (FieldSysCommon.val a r.2.1 * (FieldSysCommon.val a r.2.2) ^ n) ^ t.2.1 *
            (FieldSysCommon.val a r.2.1 * (FieldSysCommon.val a r.2.2) ^ n)⁻¹ ^ t.2.2)).sum =
            (U.map (fun t => t.1 * t.2 ^ n)).sum := heq n
        exact hne ▸ hdiff
      have hinfY : Y'.Infinite := Set.infinite_of_injective_forall_mem hinj hmem
      have hfinY : Y'.Finite :=
        ((w.map (FieldSysCommon.val a)).toFinset.finite_toSet).subset
          (fun x hx => List.mem_toFinset.mpr ((hw x).mpr hx))
      exact hinfY hfinY
    | some w₀ =>
      have hsame : sameList l w w₀ = true :=
        (hsame_iff w₀).mpr (fun x => (hw x).trans (hfin w₀ hr1 x).symm)
      obtain ⟨n, hn⟩ := (hstep_iff (l, s, F, b) r).mp hr_mem
      refine ⟨n, ?_⟩
      dsimp only [check, gOut]
      rw [hn]
      simp [hr1, hsame]
