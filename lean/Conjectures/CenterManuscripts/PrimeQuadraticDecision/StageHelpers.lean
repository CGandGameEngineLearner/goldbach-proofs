import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.CertLift

/-!
# StageHelpers

Computable checkers and soundness/completeness lemmas used in the stage construction
and the non-split quadratic decision algorithm:
1. `quadEvalHomInt`, `decodeVecMod`, `existsModSol`, `padicValComp`, `allPrimeFactorsIn`, `checkSolInList`.
2. `certValidBool`, `certMatQList`, `certGradList`, `oddCertCheck`.
3. `checkPowList`, `evenCond`.
-/

namespace PrimeQuadraticDecision

section PrimrecListHelpers

lemma comp_fst {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : γ → α × β} (hf : Computable f) : Computable (fun x => (f x).1) :=
  Computable.fst.comp hf

lemma comp_snd {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : γ → α × β} (hf : Computable f) : Computable (fun x => (f x).2) :=
  Computable.snd.comp hf

lemma comp_nat_add {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x + g x) :=
  Primrec.nat_add.to_comp.comp hf hg

lemma comp_nat_sub {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x - g x) :=
  Primrec.nat_sub.to_comp.comp hf hg

lemma comp_nat_mul {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x * g x) :=
  Primrec.nat_mul.to_comp.comp hf hg

lemma comp_nat_div {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x / g x) :=
  Primrec.nat_div.to_comp.comp hf hg

lemma comp_nat_mod {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => HMod.hMod (f x) (g x)) :=
  Primrec.nat_mod.to_comp.comp hf hg

lemma comp_nat_lt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => decide (f x < g x)) :=
  Primrec.nat_lt.decide.to_comp.comp hf hg

lemma comp_nat_le {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => decide (f x ≤ g x)) :=
  Primrec.nat_le.decide.to_comp.comp hf hg

lemma comp_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x && g x) :=
  Primrec.and.to_comp.comp hf hg

lemma comp_or {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x || g x) :=
  Primrec.or.to_comp.comp hf hg

lemma comp_not {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Computable f) : Computable (fun x => !(f x)) :=
  Primrec.not.to_comp.comp hf

lemma comp_eq_nat {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => decide (f x = g x)) :=
  Primrec.eq.decide.to_comp.comp hf hg

lemma comp_ne_nat {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => decide (f x ≠ g x)) := by
  refine (comp_not (comp_eq_nat hf hg)).of_eq ?_
  intro x; by_cases h : f x = g x <;> simp [h]

lemma comp_eq_int {α : Type*} [Primcodable α] {f g : α → ℤ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => decide (f x = g x)) :=
  Primrec.eq.decide.to_comp.comp hf hg

lemma comp_ne_int {α : Type*} [Primcodable α] {f g : α → ℤ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => decide (f x ≠ g x)) := by
  refine (comp_not (comp_eq_int hf hg)).of_eq ?_
  intro x; by_cases h : f x = g x <;> simp [h]

lemma computable_list_getElem?_nat {α : Type*} [Primcodable α] :
    Computable (fun p : List α × ℕ => p.1[p.2]?) :=
  Primrec.list_getElem?.to_comp

lemma computable_option_getD {α : Type*} [Primcodable α] (d : α) :
    Computable (fun o : Option α => o.getD d) := by
  refine (Computable.option_casesOn Computable.id (Computable.const d) Computable.snd.to₂).of_eq ?_
  intro o; cases o <;> rfl

lemma computable_list_getD_int :
    Computable (fun p : List ℤ × ℕ => p.1[p.2]?.getD 0) :=
  (computable_option_getD (0 : ℤ)).comp computable_list_getElem?_nat

lemma computable_list_getD_nat :
    Computable (fun p : List ℕ × ℕ => p.1[p.2]?.getD 0) :=
  (computable_option_getD (0 : ℕ)).comp computable_list_getElem?_nat

lemma computable_list_contains_nat :
    Computable₂ (fun (L : List ℕ) (x : ℕ) => L.contains x) := by
  have hpred : Computable₂ (fun (p : List ℕ × ℕ) (i : ℕ) => decide (p.1[i]?.getD 0 = p.2)) :=
    (comp_eq_nat
      (computable_list_getD_nat.comp (Computable.pair (comp_fst (comp_fst Computable.id)) (comp_snd Computable.id)))
      (comp_snd (comp_fst Computable.id))).to₂
  have h1 : Computable₂ (fun (L : List ℕ) (x : ℕ) => existsBelow (fun i => decide (L[i]?.getD 0 = x)) L.length) :=
    ((computable_existsBelow hpred).comp Computable.id (Primrec.list_length.to_comp.comp (comp_fst Computable.id))).to₂
  refine h1.of_eq ?_
  rintro ⟨L, x⟩
  apply Bool.eq_iff_iff.mpr
  rw [existsBelow_eq_true_iff, List.contains_iff_mem, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hEq⟩
    simp only [decide_eq_true_eq, List.getElem?_eq_getElem hi, Option.getD_some] at hEq
    exact ⟨i, hi, hEq⟩
  · rintro ⟨i, hi, hEq⟩
    refine ⟨i, hi, ?_⟩
    simp [List.getElem?_eq_getElem hi, hEq]

lemma computable_sumRangeInt {α : Type*} [Primcodable α] {f : α → ℕ → ℤ}
    (hf : Computable₂ f) : Computable₂ (fun a n => ((List.range n).map (f a)).sum) := by
  let g : α → ℕ → ℤ := fun a n => Nat.rec (0 : ℤ) (fun k acc => acc + f a k) n
  have hg : Computable₂ g := by
    refine (Computable.nat_rec Computable.snd (Computable.const (0 : ℤ))
      (computable_int_add.comp
        (comp_snd (comp_snd Computable.id))
        (hf.comp (comp_fst (comp_fst Computable.id)) (comp_fst (comp_snd Computable.id)))).to₂).of_eq ?_
    rintro ⟨a, n⟩
    induction n with
    | zero => rfl
    | succ k ih => dsimp [g] at ih ⊢
  refine hg.of_eq ?_
  rintro ⟨a, n⟩
  dsimp only
  induction n with
  | zero => simp [g]
  | succ k ih =>
    dsimp only [g] at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← ih]

lemma comp_sumRangeInt {α : Type*} [Primcodable α] {f : α → ℕ → ℤ} {n : α → ℕ}
    (hf : Computable₂ f) (hn : Computable n) :
    Computable (fun a => ((List.range (n a)).map (f a)).sum) :=
  (computable_sumRangeInt hf).comp Computable.id hn

def intDvdNatBool (z : ℤ) (m : ℕ) : Bool :=
  decide (HMod.hMod z.natAbs m = 0)

lemma intDvdNatBool_iff (z : ℤ) (m : ℕ) : intDvdNatBool z m = true ↔ (m : ℤ) ∣ z := by
  unfold intDvdNatBool
  rw [decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero, Int.natCast_dvd]

lemma computable_intDvdNatBool : Computable₂ intDvdNatBool :=
  (comp_eq_nat (comp_nat_mod (computable_int_natAbs.comp (comp_fst Computable.id)) (comp_snd Computable.id))
    (Computable.const 0)).to₂

end PrimrecListHelpers

section QuadEvalHom

def evalYInt (n : ℕ) (d : ℤ) (z : List ℤ) (i : ℕ) : ℤ :=
  if i = 0 then d else if i - 1 < n then z[i - 1]?.getD 0 else 0

def quadEvalHomInt (p : QuadInput) (d : ℤ) (z : List ℤ) : ℤ :=
  (p.2.map (fun t => t.1 * evalYInt p.1 d z t.2.1 * evalYInt p.1 d z t.2.2)).sum

lemma quadEvalHomInt_one_eq (p : QuadInput) (z : List ℤ) :
    quadEvalHomInt p 1 z = quadEvalInt p (fun i => z[i.1]?.getD 0) := by
  apply Int.cast_injective (α := ℚ)
  rw [quadEvalInt_cast]
  unfold quadEvalHomInt quadEval
  push_cast
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  have hy : ∀ k : ℕ, (evalYInt p.1 1 z k : ℚ) = evalY p.1 1 (fun i => (z[i.1]?.getD 0 : ℚ)) k := by
    intro k; unfold evalYInt evalY
    by_cases hk : k = 0
    · simp [hk]
    · by_cases hlt : k - 1 < p.1 <;> simp [hk, hlt]
  simp [hy]

lemma quadEvalHomInt_eq_quadEval (p : QuadInput) (d : ℤ) (hd : d ≠ 0) (z : List ℤ) :
    (quadEvalHomInt p d z : ℚ) =
      (d : ℚ) ^ 2 * quadEval p 1 (fun i => (z[i.1]?.getD 0 : ℚ) / (d : ℚ)) := by
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  unfold quadEvalHomInt quadEval
  rw [Int.cast_list_sum, List.map_map]
  have hmul : ∀ L : List ℚ, (d : ℚ) ^ 2 * L.sum = (L.map (fun x => (d : ℚ) ^ 2 * x)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a l ih => simp [mul_add, ih]
  rw [hmul, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  have hy : ∀ k : ℕ, (evalYInt p.1 d z k : ℚ) =
      (d : ℚ) * evalY p.1 1 (fun i => (z[i.1]?.getD 0 : ℚ) / (d : ℚ)) k := by
    intro k; unfold evalYInt evalY
    by_cases hk : k = 0
    · simp [hk]
    · by_cases hlt : k - 1 < p.1
      · simp [hk, hlt]; field_simp [hdQ]
      · simp [hk, hlt]
  simp only [Function.comp_def, Int.cast_mul, hy]
  ring

lemma computable_evalYInt :
    Computable (fun q : (ℕ × ℤ × List ℤ) × ℕ => evalYInt q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let Ctx := (ℕ × ℤ × List ℤ) × ℕ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hn := comp_fst (comp_fst hid)
  have hd := comp_fst (comp_snd (comp_fst hid))
  have hz := comp_snd (comp_snd (comp_fst hid))
  have hi := comp_snd hid
  have hsub := comp_nat_sub hi (Computable.const 1)
  have hget := computable_list_getD_int.comp (Computable.pair hz hsub)
  have hinner := Computable.cond (comp_nat_lt hsub hn) hget (Computable.const (0 : ℤ))
  have houter := Computable.cond (comp_eq_nat hi (Computable.const 0)) hd hinner
  refine houter.of_eq ?_
  rintro ⟨⟨n, d, z⟩, i⟩
  unfold evalYInt
  by_cases hi0 : i = 0
  · simp [hi0]
  · by_cases hlt : i - 1 < n <;> simp [hi0, hlt]

lemma computable_quadEvalHomInt :
    Computable (fun q : QuadInput × ℤ × List ℤ => quadEvalHomInt q.1 q.2.1 q.2.2) := by
  let Ctx := QuadInput × ℤ × List ℤ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hlen : Computable (fun q : Ctx => q.1.2.length) :=
    Primrec.list_length.to_comp.comp (comp_snd (comp_fst hid))
  have hterm : Computable₂ (fun (q : Ctx) (idx : ℕ) =>
      let t := q.1.2[idx]?.getD (0, 0, 0)
      t.1 * evalYInt q.1.1 q.2.1 q.2.2 t.2.1 * evalYInt q.1.1 q.2.1 q.2.2 t.2.2) := by
    let Inp := Ctx × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have ht := (computable_option_getD ((0 : ℤ), (0 : ℕ), (0 : ℕ))).comp
      (Primrec.list_getElem?.to_comp.comp (comp_snd (comp_fst (comp_fst hx))) (comp_snd hx))
    have hctx : Computable (fun x : Inp => (x.1.1.1, x.1.2.1, x.1.2.2)) :=
      Computable.pair (comp_fst (comp_fst (comp_fst hx))) (comp_snd (comp_fst hx))
    have hy1 := computable_evalYInt.comp (Computable.pair hctx (comp_fst (comp_snd ht)))
    have hy2 := computable_evalYInt.comp (Computable.pair hctx (comp_snd (comp_snd ht)))
    exact (computable_int_mul.comp (computable_int_mul.comp (comp_fst ht) hy1) hy2).to₂
  refine (comp_sumRangeInt hterm hlen).of_eq ?_
  rintro ⟨⟨n, l⟩, d, z⟩
  dsimp only [quadEvalHomInt]
  have hmap : ∀ L : List (ℤ × ℕ × ℕ),
      ((List.range L.length).map fun idx =>
        let t := L[idx]?.getD (0, 0, 0)
        t.1 * evalYInt n d z t.2.1 * evalYInt n d z t.2.2) =
      L.map fun t => t.1 * evalYInt n d z t.2.1 * evalYInt n d z t.2.2 := by
    intro L
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range] at h1 h2 ⊢
      simp [List.getElem?_eq_getElem h2]
  rw [hmap]

def decodeVecMod (n M c : ℕ) : List ℤ :=
  (List.range n).map (fun i => (HMod.hMod (c / M ^ i) M : ℤ))

lemma computable_decodeVecMod :
    Computable (fun q : ℕ × ℕ × ℕ => decodeVecMod q.1 q.2.1 q.2.2) := by
  let build : (ℕ × ℕ) → ℕ → List ℤ := fun mc n =>
    Nat.rec ([] : List ℤ) (fun k acc => acc ++ [(HMod.hMod (mc.2 / mc.1 ^ k) mc.1 : ℤ)]) n
  have hbuild : Computable₂ build := by
    have hstep : Computable₂ (fun (q : (ℕ × ℕ) × ℕ) (p : ℕ × List ℤ) =>
        p.2 ++ [(HMod.hMod (q.1.2 / q.1.1 ^ p.1) q.1.1 : ℤ)]) := by
      let Inp := ((ℕ × ℕ) × ℕ) × (ℕ × List ℤ)
      have hx : Computable (fun x : Inp => x) := Computable.id
      have hM := comp_fst (comp_fst (comp_fst hx))
      have hc := comp_snd (comp_fst (comp_fst hx))
      have hk := comp_fst (comp_snd hx)
      have hacc := comp_snd (comp_snd hx)
      have hpow := computable_nat_pow.comp hM hk
      have hmod := comp_nat_mod (comp_nat_div hc hpow) hM
      have hint := primrec_int_ofNat.to_comp.comp hmod
      have hsing := Primrec.list_cons.to_comp.comp hint (Computable.const ([] : List ℤ))
      exact (Primrec.list_append.to_comp.comp hacc hsing).to₂
    refine (Computable.nat_rec Computable.snd (Computable.const ([] : List ℤ)) hstep).of_eq ?_
    rintro ⟨mc, n⟩
    induction n with
    | zero => rfl
    | succ k ih => dsimp [build] at ih ⊢
  refine (hbuild.comp (comp_snd Computable.id) (comp_fst Computable.id)).of_eq ?_
  rintro ⟨n, M, c⟩
  dsimp only [decodeVecMod]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← ih]
    rfl

def existsModSol (p : QuadInput) (M : ℕ) : Bool :=
  existsBelow (fun c => intDvdNatBool (quadEvalHomInt p 1 (decodeVecMod p.1 M c)) M) (M ^ p.1)

lemma computable_existsModSol : Computable₂ existsModSol := by
  have hpred : Computable₂ (fun (q : QuadInput × ℕ) (c : ℕ) =>
      intDvdNatBool (quadEvalHomInt q.1 1 (decodeVecMod q.1.1 q.2 c)) q.2) := by
    let Inp := (QuadInput × ℕ) × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hp := comp_fst (comp_fst hx)
    have hM := comp_snd (comp_fst hx)
    have hc := comp_snd hx
    have hvec := computable_decodeVecMod.comp (Computable.pair (comp_fst hp) (Computable.pair hM hc))
    have hev := computable_quadEvalHomInt.comp (Computable.pair hp (Computable.pair (Computable.const (1 : ℤ)) hvec))
    exact (computable_intDvdNatBool.comp hev hM).to₂
  have hbound : Computable (fun q : QuadInput × ℕ => q.2 ^ q.1.1) :=
    computable_nat_pow.comp (comp_snd Computable.id) (comp_fst (comp_fst Computable.id))
  exact ((computable_existsBelow hpred).comp Computable.id hbound).to₂

lemma quadEvalInt_mod_congr (p : QuadInput) (M : ℕ) (z₁ z₂ : Fin p.1 → ℤ)
    (hz : ∀ i : Fin p.1, (M : ℤ) ∣ (z₁ i - z₂ i)) :
    (M : ℤ) ∣ (quadEvalInt p z₁ - quadEvalInt p z₂) := by
  have hmod : ∀ i : Fin p.1, (z₁ i : ZMod M) = (z₂ i : ZMod M) := fun i => by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hz i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  let fY : (Fin p.1 → ℤ) → ℕ → ℤ := fun z k =>
    if k = 0 then 1 else if h : k - 1 < p.1 then z ⟨k - 1, h⟩ else 0
  have hy : ∀ k : ℕ, (fY z₁ k : ZMod M) = (fY z₂ k : ZMod M) := fun k => by
    dsimp [fY]; split_ifs with h1 h2
    · rfl
    · exact hmod ⟨k - 1, h2⟩
    · rfl
  have hcast : ∀ z : Fin p.1 → ℤ, (quadEvalInt p z : ZMod M) =
      (p.2.map fun t => (t.1 : ZMod M) * (fY z t.2.1 : ZMod M) * (fY z t.2.2 : ZMod M)).sum := by
    intro z
    have hq : quadEvalInt p z = (p.2.map fun t => t.1 * fY z t.2.1 * fY z t.2.2).sum := by
      apply Int.cast_injective (α := ℚ)
      rw [quadEvalInt_cast]; unfold quadEval evalY
      rw [Int.cast_list_sum, List.map_map]
      congr 1; apply List.map_congr_left; intro t _
      have hfY : ∀ k, (fY z k : ℚ) = if k = 0 then 1 else if h : k - 1 < p.1 then (z ⟨k - 1, h⟩ : ℚ) else 0 := by
        intro k; dsimp [fY]; split_ifs <;> simp
      simp [Function.comp_def, hfY]
    rw [hq, Int.cast_list_sum, List.map_map]
    congr 1; apply List.map_congr_left; intro t _; simp
  rw [hcast z₁, hcast z₂]
  congr 1; apply List.map_congr_left; intro t _; rw [hy t.2.1, hy t.2.2]

lemma existsModSol_iff (p : QuadInput) (M : ℕ) (hM : 0 < M) :
    existsModSol p M = true ↔ ∃ z : Fin p.1 → ℤ, (M : ℤ) ∣ quadEvalInt p z := by
  unfold existsModSol
  rw [existsBelow_eq_true_iff]
  constructor
  · rintro ⟨c, _, hc⟩
    rw [intDvdNatBool_iff, quadEvalHomInt_one_eq] at hc
    exact ⟨fun i => (decodeVecMod p.1 M c)[i.1]?.getD 0, hc⟩
  · rintro ⟨z, hz⟩
    have hdigits : ∀ n : ℕ, ∀ f : Fin n → ℕ, (∀ i, f i < M) →
        ∃ c < M ^ n, ∀ i : Fin n, HMod.hMod (c / M ^ i.1) M = f i := by
      intro n
      induction n with
      | zero => intro f _; exact ⟨0, by simp, fun i => i.elim0⟩
      | succ n ih =>
        intro f hf
        obtain ⟨c₀, hc₀_lt, hc₀_eq⟩ := ih (fun i : Fin n => f i.succ) (fun i => hf i.succ)
        refine ⟨f 0 + M * c₀, ?_, ?_⟩
        · have h1 : f 0 + M * c₀ < M + M * c₀ := Nat.add_lt_add_right (hf 0) _
          have h2 : M + M * c₀ = M * (c₀ + 1) := by ring
          have h3 : M * (c₀ + 1) ≤ M * M ^ n := Nat.mul_le_mul_left M hc₀_lt
          rw [pow_succ']; omega
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.val_zero, pow_zero, Nat.div_one]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
          · simp only [Fin.val_succ, pow_succ']
            rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (hf 0), zero_add]
            exact hc₀_eq j
    have : NeZero M := ⟨hM.ne'⟩
    let f : Fin p.1 → ℕ := fun i => (z i : ZMod M).val
    have hf : ∀ i, f i < M := fun i => ZMod.val_lt _
    obtain ⟨c, hc_lt, hc_eq⟩ := hdigits p.1 f hf
    refine ⟨c, hc_lt, ?_⟩
    rw [intDvdNatBool_iff, quadEvalHomInt_one_eq]
    have hcongr : (M : ℤ) ∣ (quadEvalInt p (fun i => (decodeVecMod p.1 M c)[i.1]?.getD 0) - quadEvalInt p z) := by
      apply quadEvalInt_mod_congr
      intro i
      have hget : (decodeVecMod p.1 M c)[i.1]?.getD 0 = (f i : ℤ) := by
        unfold decodeVecMod
        rw [List.getElem?_eq_getElem (by simp [i.2]), Option.getD_some, List.getElem_map, List.getElem_range]
        exact congrArg Int.ofNat (hc_eq i)
      rw [hget, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
    have := dvd_add hcongr hz
    simpa using this

end QuadEvalHom

section PadicAndDenom

def padicValComp (q n : ℕ) : ℕ :=
  (findBelow (fun k => decide (HMod.hMod n (q ^ (k + 1)) ≠ 0)) (n + 1)).getD 0

lemma computable_padicValComp : Computable₂ padicValComp := by
  have hpred : Computable₂ (fun (qn : ℕ × ℕ) (k : ℕ) => decide (HMod.hMod qn.2 (qn.1 ^ (k + 1)) ≠ 0)) := by
    let Inp := (ℕ × ℕ) × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hk1 := comp_nat_add (comp_snd hx) (Computable.const 1)
    have hpow := computable_nat_pow.comp (comp_fst (comp_fst hx)) hk1
    have hmod := comp_nat_mod (comp_snd (comp_fst hx)) hpow
    exact (comp_ne_nat hmod (Computable.const 0)).to₂
  have hbound : Computable (fun qn : ℕ × ℕ => qn.2 + 1) :=
    comp_nat_add (comp_snd Computable.id) (Computable.const 1)
  have hfind := (computable_findBelow hpred).comp Computable.id hbound
  exact ((computable_option_getD 0).comp hfind).to₂

lemma padicValComp_eq (q n : ℕ) (hq : q.Prime) (hn : n ≠ 0) :
    padicValComp q n = multiplicity q n := by
  have : Fact q.Prime := ⟨hq⟩
  have hlt : multiplicity q n < n + 1 := by
    have hpow : q ^ multiplicity q n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (pow_multiplicity_dvd q n)
    have h2 : multiplicity q n < 2 ^ multiplicity q n := Nat.lt_two_pow_self
    have hq2 : 2 ^ multiplicity q n ≤ q ^ multiplicity q n := Nat.pow_le_pow_left hq.two_le _
    omega
  have hleast : ∀ (g : ℕ → Bool) (k idx : ℕ), findBelow g k = some idx → ∀ r < idx, g r = false := by
    intro g k; induction k with
    | zero => intro idx h; simp [findBelow] at h
    | succ k ih =>
      intro idx h; unfold findBelow at h
      cases hprev : findBelow g k with
      | some j => rw [hprev] at h; cases h; exact ih idx hprev
      | none =>
        rw [hprev] at h; split_ifs at h with hgk
        · cases h; exact (findBelow_eq_none_iff g k).mp hprev
  have hnd : ¬ q ^ (multiplicity q n + 1) ∣ n := by
    intro hd
    have hle := (multiplicity_dvd_iff_le hn).mp hd
    omega
  have htrue : decide (HMod.hMod n (q ^ (multiplicity q n + 1)) ≠ 0) = true := by
    simp only [decide_eq_true_eq, ne_eq, ← Nat.dvd_iff_mod_eq_zero]; exact hnd
  unfold padicValComp
  cases hf : findBelow (fun k => decide (HMod.hMod n (q ^ (k + 1)) ≠ 0)) (n + 1) with
  | none =>
    have := (findBelow_eq_none_iff _ _).mp hf (multiplicity q n) hlt
    rw [htrue] at this; cases this
  | some k =>
    simp only [Option.getD_some]
    have hspec := findBelow_eq_some_iff _ _ _ hf
    have hk_nd : ¬ q ^ (k + 1) ∣ n := by
      have := hspec.2; simp only [decide_eq_true_eq, ne_eq, ← Nat.dvd_iff_mod_eq_zero] at this; exact this
    have hle1 : multiplicity q n ≤ k := by
      by_contra hlt'; push Not at hlt'
      exact hk_nd (dvd_trans (pow_dvd_pow q hlt') (pow_multiplicity_dvd q n))
    have hle2 : k ≤ multiplicity q n := by
      by_contra hlt'; push Not at hlt'
      have hfalse := hleast _ _ _ hf (multiplicity q n) hlt'
      rw [htrue] at hfalse; cases hfalse
    omega

def allPrimeFactorsIn (L : List ℕ) (d : ℕ) : Bool :=
  decide (0 < d) && forallBelow (fun r => !isPrimeBool r || decide (HMod.hMod d r ≠ 0) || L.contains r) (d + 1)

lemma computable_allPrimeFactorsIn : Computable₂ allPrimeFactorsIn := by
  have h1 := comp_nat_lt (Computable.const 0) (comp_snd (Computable.id : Computable (fun q : List ℕ × ℕ => q)))
  have hpred : Computable₂ (fun (q : List ℕ × ℕ) (r : ℕ) =>
      !isPrimeBool r || decide (HMod.hMod q.2 r ≠ 0) || q.1.contains r) := by
    let Inp := (List ℕ × ℕ) × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hp := comp_not (computable_isPrimeBool.comp (comp_snd hx))
    have hm := comp_ne_nat (comp_nat_mod (comp_snd (comp_fst hx)) (comp_snd hx)) (Computable.const 0)
    have hc := computable_list_contains_nat.comp (comp_fst (comp_fst hx)) (comp_snd hx)
    exact (comp_or (comp_or hp hm) hc).to₂
  have h2 := (computable_forallBelow hpred).comp Computable.id
    (comp_nat_add (comp_snd Computable.id) (Computable.const 1))
  exact (comp_and h1 h2).to₂

lemma allPrimeFactorsIn_iff (L : List ℕ) (d : ℕ) :
    allPrimeFactorsIn L d = true ↔ 0 < d ∧ ∀ r, r.Prime → r ∣ d → r ∈ L := by
  unfold allPrimeFactorsIn
  rw [Bool.and_eq_true, decide_eq_true_eq, forallBelow_eq_true_iff]
  constructor
  · rintro ⟨hd, hall⟩
    refine ⟨hd, fun r hr hdiv => ?_⟩
    have hle : r < d + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd hd hdiv)
    have h := hall r hle
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq,
      List.contains_iff_mem] at h
    rcases h with (hnp | hnd) | hmem
    · exact absurd ((isPrimeBool_iff r).mpr hr) hnp
    · exact absurd (Nat.mod_eq_zero_of_dvd hdiv) hnd
    · exact hmem
  · rintro ⟨hd, hall⟩
    refine ⟨hd, fun r _ => ?_⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq,
      List.contains_iff_mem]
    by_cases hr : r.Prime
    · by_cases hdiv : r ∣ d
      · exact Or.inr (hall r hr hdiv)
      · exact Or.inl (Or.inr (fun hm => hdiv (Nat.dvd_of_mod_eq_zero hm)))
    · exact Or.inl (Or.inl fun ht => hr ((isPrimeBool_iff r).mp ht))

lemma mem_adjoin_inv_den_primes {T : Set ℕ} (hT : ∀ r ∈ T, r.Prime) {x : ℚ}
    (hx : x ∈ Algebra.adjoin ℤ ((fun r : ℕ => (r : ℚ)⁻¹) '' T)) :
    ∀ p : ℕ, p.Prime → p ∣ x.den → p ∈ T := by
  let P : ℚ → Prop := fun y => ∀ p : ℕ, p.Prime → p ∣ y.den → p ∈ T
  change P x
  refine Algebra.adjoin_induction (p := fun y _ => P y) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨r, hr, rfl⟩ p hp hdvd
    have hden_dvd : ((r : ℚ)⁻¹).den ∣ r := by
      have hmul : ((r : ℚ)⁻¹) * (r : ℚ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hT r hr).ne_zero)
      have hq := Rat.mul_den_eq_num ((r : ℚ)⁻¹)
      have hnum : (((r : ℚ)⁻¹).num : ℚ) * (r : ℚ) = (((r : ℚ)⁻¹).den : ℚ) := by
        calc (((r : ℚ)⁻¹).num : ℚ) * (r : ℚ) = ((r : ℚ)⁻¹ * (((r : ℚ)⁻¹).den : ℚ)) * (r : ℚ) := by rw [hq]
          _ = (((r : ℚ)⁻¹) * (r : ℚ)) * (((r : ℚ)⁻¹).den : ℚ) := by ring
          _ = (((r : ℚ)⁻¹).den : ℚ) := by rw [hmul, one_mul]
      have hint : ((r : ℚ)⁻¹).num * (r : ℤ) = (((r : ℚ)⁻¹).den : ℤ) := by exact_mod_cast hnum
      have hd1 : ((r : ℚ)⁻¹).den ∣ ((r : ℚ)⁻¹).num.natAbs * r := by
        have := congrArg Int.natAbs hint
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
        exact ⟨1, by omega⟩
      exact ((r : ℚ)⁻¹).reduced.symm.dvd_of_dvd_mul_left hd1
    have hp_dvd_r : p ∣ r := dvd_trans hdvd hden_dvd
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hT r hr)).mp hp_dvd_r]
  · intro z p hp hdvd
    have h1 : ((algebraMap ℤ ℚ) z).den = 1 := by
      change (z : ℚ).den = 1; exact Rat.den_intCast z
    rw [h1] at hdvd
    exact absurd hdvd hp.not_dvd_one
  · intro a b _ _ ha hb p hp hdvd
    have h1 : (a + b).den ∣ a.den * b.den := Rat.add_den_dvd a b
    rcases hp.dvd_mul.mp (dvd_trans hdvd h1) with h | h
    · exact ha p hp h
    · exact hb p hp h
  · intro a b _ _ ha hb p hp hdvd
    have h1 : (a * b).den ∣ a.den * b.den := Rat.mul_den_dvd a b
    rcases hp.dvd_mul.mp (dvd_trans hdvd h1) with h | h
    · exact ha p hp h
    · exact hb p hp h

def checkSolInList (L : List ℕ) (p : QuadInput) (solCode : ℕ) : Bool :=
  match Encodable.decode (α := ℕ × List ℤ) solCode with
  | none => false
  | some (d, num) =>
    allPrimeFactorsIn L d && decide (num.length = p.1) && decide (quadEvalHomInt p (d : ℤ) num = 0)

lemma computable_checkSolInList :
    Computable (fun q : List ℕ × QuadInput × ℕ => checkSolInList q.1 q.2.1 q.2.2) := by
  let Ctx := List ℕ × QuadInput × ℕ
  have hdec : Computable (fun q : Ctx => Encodable.decode (α := ℕ × List ℤ) q.2.2) :=
    Primrec.decode.to_comp.comp (comp_snd (comp_snd Computable.id))
  have hsome : Computable₂ (fun (q : Ctx) (dn : ℕ × List ℤ) =>
      allPrimeFactorsIn q.1 dn.1 && decide (dn.2.length = q.2.1.1) &&
      decide (quadEvalHomInt q.2.1 (dn.1 : ℤ) dn.2 = 0)) := by
    let Inp := Ctx × (ℕ × List ℤ)
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hL := comp_fst (comp_fst hx)
    have hp := comp_fst (comp_snd (comp_fst hx))
    have hd := comp_fst (comp_snd hx)
    have hnum := comp_snd (comp_snd hx)
    have h1 := computable_allPrimeFactorsIn.comp hL hd
    have h2 := comp_eq_nat (Primrec.list_length.to_comp.comp hnum) (comp_fst hp)
    have hev := computable_quadEvalHomInt.comp (Computable.pair hp (Computable.pair (primrec_int_ofNat.to_comp.comp hd) hnum))
    have h3 := comp_eq_int hev (Computable.const (0 : ℤ))
    exact (comp_and (comp_and h1 h2) h3).to₂
  refine (Computable.option_casesOn hdec (Computable.const false) hsome).of_eq ?_
  rintro ⟨L, p, code⟩
  unfold checkSolInList
  cases Encodable.decode (α := ℕ × List ℤ) code <;> rfl

lemma exists_checkSolInList_iff (L : List ℕ) (hL : ∀ r ∈ L, r.Prime) (p : QuadInput) :
    (∃ code : ℕ, checkSolInList L p code = true) ↔
    quadSol (Algebra.adjoin ℤ ((fun r : ℕ => (r : ℚ)⁻¹) '' (L.toFinset : Set ℕ))) p := by
  let R := Algebra.adjoin ℤ ((fun r : ℕ => (r : ℚ)⁻¹) '' (L.toFinset : Set ℕ))
  constructor
  · rintro ⟨code, hcode⟩
    unfold checkSolInList at hcode
    cases hd : Encodable.decode (α := ℕ × List ℤ) code with
    | none => rw [hd] at hcode; cases hcode
    | some dn =>
      rw [hd] at hcode
      rcases dn with ⟨d, num⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, allPrimeFactorsIn_iff] at hcode
      rcases hcode with ⟨⟨⟨hd_pos, hd_pr⟩, _⟩, hev⟩
      have hd_inv : (d : ℚ)⁻¹ ∈ R := inv_nat_mem_adjoin rfl hd_pos (fun r hr hdiv => by
        simpa using hd_pr r hr hdiv)
      refine ⟨fun i => (num[i.1]?.getD 0 : ℚ) / (d : ℚ), fun i => ?_, ?_⟩
      · dsimp only; rw [div_eq_mul_inv]; exact R.mul_mem (R.intCast_mem _) hd_inv
      · have hq := quadEvalHomInt_eq_quadEval p (d : ℤ) (Int.natCast_ne_zero.mpr hd_pos.ne') num
        rw [hev, Int.cast_zero] at hq
        exact (mul_eq_zero.mp hq.symm).resolve_left (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd_pos.ne'))
  · rintro ⟨x, hxR, hxq⟩
    let d : ℕ := ∏ i : Fin p.1, (x i).den
    have hd_pos : 0 < d := Finset.prod_pos fun i _ => (x i).den_pos
    have hd_pr : ∀ r : ℕ, r.Prime → r ∣ d → r ∈ L := by
      intro r hr hdiv
      obtain ⟨i, _, hi⟩ := Prime.exists_mem_finset_dvd hr.prime hdiv
      have := mem_adjoin_inv_den_primes (T := (L.toFinset : Set ℕ)) (fun q hq => hL q (by simpa using hq)) (hxR i) r hr hi
      simpa using this
    let num : List ℤ := (List.range p.1).map (fun i =>
      if h : i < p.1 then (x ⟨i, h⟩).num * ((d / (x ⟨i, h⟩).den : ℕ) : ℤ) else 0)
    have hnum_len : num.length = p.1 := by simp [num]
    have hnum_eq : ∀ i : Fin p.1, (num[i.1]?.getD 0 : ℚ) / ((d : ℤ) : ℚ) = x i := by
      intro i
      have hget : num[i.1]?.getD 0 = (x i).num * ((d / (x i).den : ℕ) : ℤ) := by
        rw [List.getElem?_eq_getElem (by rw [hnum_len]; exact i.2), Option.getD_some]
        simp [num, i.2]
      rw [hget]
      have hdvd : (x i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hmul : (x i).den * (d / (x i).den) = d := Nat.mul_div_cancel' hdvd
      have hdQ : (d : ℚ) = ((x i).den : ℚ) * ((d / (x i).den : ℕ) : ℚ) := by exact_mod_cast hmul.symm
      have hden0 : ((x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x i).den_pos.ne'
      have hq0 : ((d / (x i).den : ℕ) : ℚ) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hdQ; exact (Nat.cast_ne_zero.mpr hd_pos.ne') hdQ
      have hx_rat : x i = ((x i).num : ℚ) / ((x i).den : ℚ) := (Rat.num_div_den (x i)).symm
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hdQ]
      conv_rhs => rw [hx_rat]
      field_simp [hden0, hq0]
    have hev : quadEvalHomInt p (d : ℤ) num = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_zero, quadEvalHomInt_eq_quadEval p (d : ℤ) (Int.natCast_ne_zero.mpr hd_pos.ne') num]
      have hx_fun : (fun i : Fin p.1 => (num[i.1]?.getD 0 : ℚ) / ((d : ℤ) : ℚ)) = x := funext hnum_eq
      rw [hx_fun, hxq, mul_zero]
    refine ⟨Encodable.encode (d, num), ?_⟩
    unfold checkSolInList
    rw [Encodable.encodek]
    simp only [Bool.and_eq_true, allPrimeFactorsIn_iff, decide_eq_true_eq]
    exact ⟨⟨⟨hd_pos, hd_pr⟩, hnum_len⟩, hev⟩

end PadicAndDenom

section CertCheckers

def listNoDupBool (L : List ℕ) : Bool :=
  forallBelow (fun a => forallBelow (fun b => decide (a = b) || decide (L[a]?.getD 0 ≠ L[b]?.getD 0)) L.length) L.length

lemma listNoDupBool_iff (L : List ℕ) : listNoDupBool L = true ↔ L.Nodup := by
  unfold listNoDupBool
  simp only [forallBelow_eq_true_iff, Bool.or_eq_true, decide_eq_true_eq]
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h a b hab
    rcases h a.1 a.2 b.1 b.2 with heq | hne
    · exact Fin.ext heq
    · simp only [List.getElem?_eq_getElem a.2, List.getElem?_eq_getElem b.2, Option.getD_some] at hne
      exact absurd hab hne
  · intro hinj a ha b hb
    by_cases hab : a = b
    · exact Or.inl hab
    · right
      simp only [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some]
      intro hEq
      exact hab (congrArg Fin.val (hinj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hEq))

lemma computable_listNoDupBool : Computable listNoDupBool := by
  have hinner : Computable₂ (fun (p : List ℕ × ℕ) (b : ℕ) =>
      decide (p.2 = b) || decide (p.1[p.2]?.getD 0 ≠ p.1[b]?.getD 0)) := by
    let Inp := (List ℕ × ℕ) × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have h1 := comp_eq_nat (comp_snd (comp_fst hx)) (comp_snd hx)
    have ha := computable_list_getD_nat.comp (comp_fst hx)
    have hb := computable_list_getD_nat.comp (Computable.pair (comp_fst (comp_fst hx)) (comp_snd hx))
    exact (comp_or h1 (comp_ne_nat ha hb)).to₂
  have houter : Computable₂ (fun (L : List ℕ) (a : ℕ) =>
      forallBelow (fun b => decide (a = b) || decide (L[a]?.getD 0 ≠ L[b]?.getD 0)) L.length) :=
    ((computable_forallBelow hinner).comp Computable.id (Primrec.list_length.to_comp.comp (comp_fst Computable.id))).to₂
  exact (computable_forallBelow houter).comp Computable.id Primrec.list_length.to_comp

lemma computable_certAdjEntry :
    Computable (fun q : List (List ℤ) × ℕ × ℕ => certAdjEntry q.1 q.2.1 q.2.2) := by
  let Ctx := List (List ℤ) × ℕ × ℕ
  have hx : Computable (fun x : Ctx => x) := Computable.id
  have hrow : Computable (fun q : Ctx => q.1[q.2.1]?.getD []) :=
    (computable_option_getD ([] : List ℤ)).comp
      (computable_list_getElem?_nat.comp (Computable.pair (comp_fst hx) (comp_fst (comp_snd hx))))
  refine (computable_list_getD_int.comp (Computable.pair hrow (comp_snd (comp_snd hx)))).of_eq ?_
  rintro ⟨adj, a, b⟩
  unfold certAdjEntry
  cases adj[a]? <;> simp

lemma computable_certIdxOf :
    Computable₂ (fun (I_list : List ℕ) (x : ℕ) => certIdxOf I_list x) := by
  have hpred : Computable₂ (fun (p : List ℕ × ℕ) (a : ℕ) => decide (p.1[a]?.getD 0 = p.2)) :=
    (comp_eq_nat
      (computable_list_getD_nat.comp (Computable.pair (comp_fst (comp_fst Computable.id)) (comp_snd Computable.id)))
      (comp_snd (comp_fst Computable.id))).to₂
  have hfind := (computable_findBelow hpred).comp Computable.id (Primrec.list_length.to_comp.comp (comp_fst Computable.id))
  refine hfind.to₂.of_eq ?_
  rintro ⟨I_list, x⟩
  have hleast : ∀ (g : ℕ → Bool) (k idx : ℕ), findBelow g k = some idx → ∀ r < idx, g r = false := by
    intro g k; induction k with
    | zero => intro idx h; simp [findBelow] at h
    | succ k ih =>
      intro idx h; unfold findBelow at h
      cases hprev : findBelow g k with
      | some j => rw [hprev] at h; cases h; exact ih idx hprev
      | none =>
        rw [hprev] at h; split_ifs at h with hgk
        · cases h; exact (findBelow_eq_none_iff g k).mp hprev
  dsimp only [id]
  cases hf : findBelow (fun a => decide (I_list[a]?.getD 0 = x)) I_list.length with
  | none =>
    symm; change List.findIdx? (fun y => decide (y = x)) I_list = none
    rw [List.findIdx?_eq_none_iff]
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hy
    have hfa := (findBelow_eq_none_iff _ _).mp hf a ha
    simpa [List.getElem?_eq_getElem ha] using hfa
  | some a =>
    symm; change List.findIdx? (fun y => decide (y = x)) I_list = some a
    rw [List.findIdx?_eq_some_iff_getElem]
    have hspec := findBelow_eq_some_iff _ _ _ hf
    refine ⟨hspec.1, ?_, fun c hc => ?_⟩
    · simpa [List.getElem?_eq_getElem hspec.1] using hspec.2
    · have hfc := hleast _ _ _ hf c hc
      simpa [List.getElem?_eq_getElem (lt_trans hc hspec.1)] using hfc

lemma computable_certKerVec :
    Computable (fun q : (QuadInput × List ℕ × ℤ × List (List ℤ)) × (ℕ × ℕ) =>
      certKerVec q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2) := by
  let Ctx := (QuadInput × List ℕ × ℤ × List (List ℤ)) × (ℕ × ℕ)
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hp := comp_fst (comp_fst hid)
  have hI := comp_fst (comp_snd (comp_fst hid))
  have hΔ := comp_fst (comp_snd (comp_snd (comp_fst hid)))
  have hadj := comp_snd (comp_snd (comp_snd (comp_fst hid)))
  have hk := comp_fst (comp_snd hid)
  have hj := comp_snd (comp_snd hid)
  have hsum : Computable₂ (fun (q : Ctx) (a : ℕ) =>
      -((List.range q.1.2.1.length).map (fun b =>
        certAdjEntry q.1.2.2.2 a b * quadMatNat q.1.1 (q.1.2.1[b]?.getD 0) q.2.1)).sum) := by
    have hterm : Computable₂ (fun (qa : Ctx × ℕ) (b : ℕ) =>
        certAdjEntry qa.1.1.2.2.2 qa.2 b * quadMatNat qa.1.1.1 (qa.1.1.2.1[b]?.getD 0) qa.1.2.1) := by
      let Inp := (Ctx × ℕ) × ℕ
      have hx : Computable (fun x : Inp => x) := Computable.id
      have hq := comp_fst (comp_fst hx)
      have ha := comp_snd (comp_fst hx)
      have hb := comp_snd hx
      have ha1 := computable_certAdjEntry.comp (Computable.pair (hadj.comp hq) (Computable.pair ha hb))
      have hIb := computable_list_getD_nat.comp (Computable.pair (hI.comp hq) hb)
      have hm1 := computable_quadMatNat.comp (Computable.pair (hp.comp hq) (Computable.pair hIb (hk.comp hq)))
      exact (computable_int_mul.comp ha1 hm1).to₂
    have hs := comp_sumRangeInt hterm (Primrec.list_length.to_comp.comp (hI.comp (comp_fst Computable.id)))
    exact (computable_int_neg.comp hs).to₂
  have hidx := computable_certIdxOf.comp hI hj
  have hopt := Computable.option_casesOn hidx (Computable.const (0 : ℤ)) hsum
  have hjk := Computable.cond (comp_eq_nat hj hk) hΔ hopt
  have hkin := Computable.cond (computable_list_contains_nat.comp hI hk) (Computable.const (0 : ℤ)) hjk
  refine hkin.of_eq ?_
  rintro ⟨⟨p, I_list, Δ, adj⟩, k, j⟩
  unfold certKerVec
  dsimp only
  by_cases h1 : I_list.contains k = true
  · have hm : k ∈ I_list := List.contains_iff_mem.mp h1
    simp [h1, hm]
  · have h1f : I_list.contains k = false := Bool.eq_false_iff.mpr h1
    have hnm : k ∉ I_list := fun hm => h1 (List.contains_iff_mem.mpr hm)
    by_cases h2 : j = k
    · simp [h1f, hnm, h2]
    · simp only [h1f, hnm, h2, ↓reduceIte, decide_false, Bool.cond_false]
      cases certIdxOf I_list j <;> rfl

lemma computable_certCenterVec :
    Computable (fun q : (QuadInput × List ℕ × List (List ℤ)) × ℕ =>
      certCenterVec q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let Ctx := (QuadInput × List ℕ × List (List ℤ)) × ℕ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hp := comp_fst (comp_fst hid)
  have hI := comp_fst (comp_snd (comp_fst hid))
  have hadj := comp_snd (comp_snd (comp_fst hid))
  have hj := comp_snd hid
  have hsum : Computable₂ (fun (q : Ctx) (a : ℕ) =>
      -((List.range q.1.2.1.length).map (fun b =>
        certAdjEntry q.1.2.2 a b * quadLinNat q.1.1 (q.1.2.1[b]?.getD 0))).sum) := by
    have hterm : Computable₂ (fun (qa : Ctx × ℕ) (b : ℕ) =>
        certAdjEntry qa.1.1.2.2 qa.2 b * quadLinNat qa.1.1.1 (qa.1.1.2.1[b]?.getD 0)) := by
      let Inp := (Ctx × ℕ) × ℕ
      have hx : Computable (fun x : Inp => x) := Computable.id
      have hq := comp_fst (comp_fst hx)
      have ha := comp_snd (comp_fst hx)
      have hb := comp_snd hx
      have ha1 := computable_certAdjEntry.comp (Computable.pair (hadj.comp hq) (Computable.pair ha hb))
      have hIb := computable_list_getD_nat.comp (Computable.pair (hI.comp hq) hb)
      have hl1 := computable_quadLinNat.comp (hp.comp hq) hIb
      exact (computable_int_mul.comp ha1 hl1).to₂
    have hs := comp_sumRangeInt hterm (Primrec.list_length.to_comp.comp (hI.comp (comp_fst Computable.id)))
    exact (computable_int_neg.comp hs).to₂
  have hidx := computable_certIdxOf.comp hI hj
  refine (Computable.option_casesOn hidx (Computable.const (0 : ℤ)) hsum).of_eq ?_
  rintro ⟨⟨p, I_list, adj⟩, j⟩
  unfold certCenterVec
  cases certIdxOf I_list j <;> rfl

lemma computable_certN :
    Computable (fun q : QuadInput × List ℕ × ℤ × List (List ℤ) =>
      certN q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let Ctx := QuadInput × List ℕ × ℤ × List (List ℤ)
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hp := comp_fst hid
  have hI := comp_fst (comp_snd hid)
  have hΔ := comp_fst (comp_snd (comp_snd hid))
  have hadj := comp_snd (comp_snd (comp_snd hid))
  have hinner : Computable₂ (fun (qi : Ctx × ℕ) (j : ℕ) =>
      quadMatNat qi.1.1 qi.2 j * certCenterVec qi.1.1 qi.1.2.1 qi.1.2.2.2 qi.2 *
      certCenterVec qi.1.1 qi.1.2.1 qi.1.2.2.2 j) := by
    let Inp := (Ctx × ℕ) × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hq := comp_fst (comp_fst hx)
    have hi := comp_snd (comp_fst hx)
    have hj := comp_snd hx
    have hm := computable_quadMatNat.comp (Computable.pair (hp.comp hq) (Computable.pair hi hj))
    have hctx := Computable.pair (hp.comp hq) (Computable.pair (hI.comp hq) (hadj.comp hq))
    have hc1 := computable_certCenterVec.comp (Computable.pair hctx hi)
    have hc2 := computable_certCenterVec.comp (Computable.pair hctx hj)
    exact (computable_int_mul.comp (computable_int_mul.comp hm hc1) hc2).to₂
  have houter : Computable₂ (fun (q : Ctx) (i : ℕ) =>
      ((List.range q.1.1).map (fun j =>
        quadMatNat q.1 i j * certCenterVec q.1 q.2.1 q.2.2.2 i *
        certCenterVec q.1 q.2.1 q.2.2.2 j)).sum) :=
    ((computable_sumRangeInt hinner).comp Computable.id (comp_fst (hp.comp (comp_fst Computable.id)))).to₂
  have hQ := (computable_sumRangeInt houter).comp hid (comp_fst hp)
  have h2 := computable_int_mul.comp
    (computable_int_mul.comp (Computable.const (2 : ℤ)) (computable_int_mul.comp hΔ hΔ))
    (computable_quadConstNat.comp hp)
  refine (computable_int_sub.comp hQ h2).of_eq ?_
  rintro ⟨p, I_list, Δ, adj⟩
  unfold certN; ring

def certValidBool (p : QuadInput) (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ)) : Bool :=
  listNoDupBool I_list &&
  forallBelow (fun a => decide (I_list[a]?.getD 0 < p.1)) I_list.length &&
  decide (2 ≤ I_list.length) &&
  decide (Δ ≠ 0) &&
  forallBelow (fun a => forallBelow (fun b =>
    decide (((List.range I_list.length).map (fun c =>
      quadMatNat p (I_list[a]?.getD 0) (I_list[c]?.getD 0) * certAdjEntry adj c b)).sum =
      if a = b then Δ else 0)) I_list.length) I_list.length &&
  forallBelow (fun k => forallBelow (fun i =>
    decide (((List.range p.1).map (fun j =>
      quadMatNat p i j * certKerVec p I_list Δ adj k j)).sum = 0)) p.1) p.1 &&
  forallBelow (fun k =>
    decide (((List.range p.1).map (fun j =>
      quadLinNat p j * certKerVec p I_list Δ adj k j)).sum = 0)) p.1

lemma certValidBool_iff (p : QuadInput) (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ)) :
    certValidBool p I_list Δ adj = true ↔
      I_list.Nodup ∧ (∀ x ∈ I_list, x < p.1) ∧ 2 ≤ I_list.length ∧ Δ ≠ 0 ∧
      (∀ a < I_list.length, ∀ b < I_list.length,
        ((List.range I_list.length).map (fun c =>
          quadMatNat p (I_list[a]?.getD 0) (I_list[c]?.getD 0) * certAdjEntry adj c b)).sum =
        if a = b then Δ else 0) ∧
      (∀ k < p.1, ∀ i < p.1,
        ((List.range p.1).map (fun j => quadMatNat p i j * certKerVec p I_list Δ adj k j)).sum = 0) ∧
      (∀ k < p.1,
        ((List.range p.1).map (fun j => quadLinNat p j * certKerVec p I_list Δ adj k j)).sum = 0) := by
  unfold certValidBool
  simp only [Bool.and_eq_true, listNoDupBool_iff, forallBelow_eq_true_iff, decide_eq_true_eq]
  have hlt_iff : (∀ a < I_list.length, I_list[a]?.getD 0 < p.1) ↔ (∀ x ∈ I_list, x < p.1) := by
    constructor
    · intro h x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hx
      simpa [List.getElem?_eq_getElem ha] using h a ha
    · intro h a ha
      simpa [List.getElem?_eq_getElem ha] using h _ (List.getElem_mem ha)
  rw [hlt_iff]
  tauto

lemma computable_certValidBool :
    Computable (fun q : QuadInput × List ℕ × ℤ × List (List ℤ) => certValidBool q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let Ctx := QuadInput × List ℕ × ℤ × List (List ℤ)
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hp := comp_fst hid
  have hI := comp_fst (comp_snd hid)
  have hΔ := comp_fst (comp_snd (comp_snd hid))
  have hadj := comp_snd (comp_snd (comp_snd hid))
  have hIlen := Primrec.list_length.to_comp.comp hI
  have hplen := comp_fst hp
  have c1 := computable_listNoDupBool.comp hI
  have c2 := (computable_forallBelow (comp_nat_lt
    (computable_list_getD_nat.comp (Computable.pair (hI.comp (comp_fst Computable.id)) (comp_snd Computable.id)))
    (hplen.comp (comp_fst Computable.id))).to₂).comp hid hIlen
  have c3 := comp_nat_le (Computable.const 2) hIlen
  have c4 := comp_ne_int hΔ (Computable.const (0 : ℤ))
  have c5 : Computable (fun q : Ctx => forallBelow (fun a => forallBelow (fun b =>
      decide (((List.range q.2.1.length).map (fun c =>
        quadMatNat q.1 (q.2.1[a]?.getD 0) (q.2.1[c]?.getD 0) * certAdjEntry q.2.2.2 c b)).sum =
        if a = b then q.2.2.1 else 0)) q.2.1.length) q.2.1.length) := by
    have hterm : Computable₂ (fun (qab : (Ctx × ℕ) × ℕ) (c : ℕ) =>
        quadMatNat qab.1.1.1 (qab.1.1.2.1[qab.1.2]?.getD 0) (qab.1.1.2.1[c]?.getD 0) *
        certAdjEntry qab.1.1.2.2.2 c qab.2) := by
      let Inp := ((Ctx × ℕ) × ℕ) × ℕ
      have hx : Computable (fun x : Inp => x) := Computable.id
      have hq := comp_fst (comp_fst (comp_fst hx))
      have ha := comp_snd (comp_fst (comp_fst hx))
      have hb := comp_snd (comp_fst hx)
      have hc := comp_snd hx
      have hIa := computable_list_getD_nat.comp (Computable.pair (hI.comp hq) ha)
      have hIc := computable_list_getD_nat.comp (Computable.pair (hI.comp hq) hc)
      have hm := computable_quadMatNat.comp (Computable.pair (hp.comp hq) (Computable.pair hIa hIc))
      have hae := computable_certAdjEntry.comp (Computable.pair (hadj.comp hq) (Computable.pair hc hb))
      exact (computable_int_mul.comp hm hae).to₂
    let Inp2 := (Ctx × ℕ) × ℕ
    have hx2 : Computable (fun x : Inp2 => x) := Computable.id
    have hs := comp_sumRangeInt hterm (hIlen.comp (comp_fst (comp_fst hx2)))
    have hrhs := Computable.cond (comp_eq_nat (comp_snd (comp_fst hx2)) (comp_snd hx2))
      (hΔ.comp (comp_fst (comp_fst hx2))) (Computable.const (0 : ℤ))
    have hinner : Computable₂ (fun (qa : Ctx × ℕ) (b : ℕ) =>
        decide (((List.range qa.1.2.1.length).map (fun c =>
          quadMatNat qa.1.1 (qa.1.2.1[qa.2]?.getD 0) (qa.1.2.1[c]?.getD 0) * certAdjEntry qa.1.2.2.2 c b)).sum =
          if qa.2 = b then qa.1.2.2.1 else 0)) := by
      refine (comp_eq_int hs hrhs).to₂.of_eq ?_
      rintro ⟨⟨q, a⟩, b⟩; dsimp only; by_cases hab : a = b <;> simp [hab]
    have hmid := ((computable_forallBelow hinner).comp Computable.id (hIlen.comp (comp_fst Computable.id))).to₂
    exact (computable_forallBelow hmid).comp hid hIlen
  have c6 : Computable (fun q : Ctx => forallBelow (fun k => forallBelow (fun i =>
      decide (((List.range q.1.1).map (fun j =>
        quadMatNat q.1 i j * certKerVec q.1 q.2.1 q.2.2.1 q.2.2.2 k j)).sum = 0)) q.1.1) q.1.1) := by
    have hterm : Computable₂ (fun (qki : (Ctx × ℕ) × ℕ) (j : ℕ) =>
        quadMatNat qki.1.1.1 qki.2 j * certKerVec qki.1.1.1 qki.1.1.2.1 qki.1.1.2.2.1 qki.1.1.2.2.2 qki.1.2 j) := by
      let Inp := ((Ctx × ℕ) × ℕ) × ℕ
      have hx : Computable (fun x : Inp => x) := Computable.id
      have hq := comp_fst (comp_fst (comp_fst hx))
      have hk := comp_snd (comp_fst (comp_fst hx))
      have hi := comp_snd (comp_fst hx)
      have hj := comp_snd hx
      have hm := computable_quadMatNat.comp (Computable.pair (hp.comp hq) (Computable.pair hi hj))
      have hkv := computable_certKerVec.comp (Computable.pair hq (Computable.pair hk hj))
      exact (computable_int_mul.comp hm hkv).to₂
    let Inp2 := (Ctx × ℕ) × ℕ
    have hx2 : Computable (fun x : Inp2 => x) := Computable.id
    have hs := (computable_sumRangeInt hterm).comp hx2 (hplen.comp (comp_fst (comp_fst hx2)))
    have hinner := (comp_eq_int hs (Computable.const (0 : ℤ))).to₂
    have hmid := ((computable_forallBelow hinner).comp Computable.id (hplen.comp (comp_fst Computable.id))).to₂
    exact (computable_forallBelow hmid).comp hid hplen
  have c7 : Computable (fun q : Ctx => forallBelow (fun k =>
      decide (((List.range q.1.1).map (fun j =>
        quadLinNat q.1 j * certKerVec q.1 q.2.1 q.2.2.1 q.2.2.2 k j)).sum = 0)) q.1.1) := by
    have hterm : Computable₂ (fun (qk : Ctx × ℕ) (j : ℕ) =>
        quadLinNat qk.1.1 j * certKerVec qk.1.1 qk.1.2.1 qk.1.2.2.1 qk.1.2.2.2 qk.2 j) := by
      let Inp := (Ctx × ℕ) × ℕ
      have hx : Computable (fun x : Inp => x) := Computable.id
      have hq := comp_fst (comp_fst hx)
      have hk := comp_snd (comp_fst hx)
      have hj := comp_snd hx
      have hl := computable_quadLinNat.comp (hp.comp hq) hj
      have hkv := computable_certKerVec.comp (Computable.pair hq (Computable.pair hk hj))
      exact (computable_int_mul.comp hl hkv).to₂
    have hs := (computable_sumRangeInt hterm).comp Computable.id (hplen.comp (comp_fst Computable.id))
    exact (computable_forallBelow (comp_eq_int hs (Computable.const (0 : ℤ))).to₂).comp hid hplen
  exact comp_and (comp_and (comp_and (comp_and (comp_and (comp_and c1 c2) c3) c4) c5) c6) c7

def certMatQList (p : QuadInput) (z : List ℤ) : ℤ :=
  ((List.range p.1).map (fun i =>
    ((List.range p.1).map (fun j => quadMatNat p i j * z[i]?.getD 0 * z[j]?.getD 0)).sum)).sum

def certGradList (p : QuadInput) (z : List ℤ) (j : ℕ) : ℤ :=
  ((List.range p.1).map (fun r => quadMatNat p j r * z[r]?.getD 0)).sum

lemma certMatQList_eq (p : QuadInput) (z : List ℤ) :
    certMatQList p z = matQ (quadMat p) (fun i => z[i.1]?.getD 0) := by
  unfold certMatQList matQ
  rw [list_range_map_sum_eq_fin_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [list_range_map_sum_eq_fin_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [quadMatNat_eq_quadMat' p i j]

lemma certGradList_eq (p : QuadInput) (z : List ℤ) (j : Fin p.1) :
    certGradList p z j.1 = ∑ r : Fin p.1, quadMat p j r * z[r.1]?.getD 0 := by
  unfold certGradList
  rw [list_range_map_sum_eq_fin_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [quadMatNat_eq_quadMat' p j r]

lemma computable_certMatQList : Computable₂ certMatQList := by
  have hinner : Computable₂ (fun (pzi : (QuadInput × List ℤ) × ℕ) (j : ℕ) =>
      quadMatNat pzi.1.1 pzi.2 j * pzi.1.2[pzi.2]?.getD 0 * pzi.1.2[j]?.getD 0) := by
    let Inp := ((QuadInput × List ℤ) × ℕ) × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hp := comp_fst (comp_fst (comp_fst hx))
    have hz := comp_snd (comp_fst (comp_fst hx))
    have hi := comp_snd (comp_fst hx)
    have hj := comp_snd hx
    have hm := computable_quadMatNat.comp (Computable.pair hp (Computable.pair hi hj))
    have hzi := computable_list_getD_int.comp (Computable.pair hz hi)
    have hzj := computable_list_getD_int.comp (Computable.pair hz hj)
    exact (computable_int_mul.comp (computable_int_mul.comp hm hzi) hzj).to₂
  have houter := ((computable_sumRangeInt hinner).comp Computable.id
    (comp_fst (comp_fst (comp_fst Computable.id)))).to₂
  exact ((computable_sumRangeInt houter).comp Computable.id (comp_fst (comp_fst Computable.id))).to₂

lemma computable_certGradList :
    Computable (fun q : QuadInput × List ℤ × ℕ => certGradList q.1 q.2.1 q.2.2) := by
  have hterm : Computable₂ (fun (q : QuadInput × List ℤ × ℕ) (r : ℕ) =>
      quadMatNat q.1 q.2.2 r * q.2.1[r]?.getD 0) := by
    let Inp := (QuadInput × List ℤ × ℕ) × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hp := comp_fst (comp_fst hx)
    have hz := comp_fst (comp_snd (comp_fst hx))
    have hj := comp_snd (comp_snd (comp_fst hx))
    have hr := comp_snd hx
    have hm := computable_quadMatNat.comp (Computable.pair hp (Computable.pair hj hr))
    have hzr := computable_list_getD_int.comp (Computable.pair hz hr)
    exact (computable_int_mul.comp hm hzr).to₂
  exact (computable_sumRangeInt hterm).comp Computable.id (comp_fst (comp_fst Computable.id))

def checkLocalA (SList : List ℕ) (p : QuadInput) (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ)) : Bool :=
  let Nc := certN p I_list Δ adj
  let M₀ := 2 * Δ.natAbs * Nc.natAbs
  forallBelow (fun q =>
    !isPrimeBool q || SList.contains q || decide (HMod.hMod M₀ q ≠ 0) ||
    existsModSol p (q ^ (2 * (2 * I_list.length * padicValComp q Δ.natAbs + padicValComp q Nc.natAbs) + 1))) (M₀ + 1)

def checkLocalB (SList : List ℕ) (p : QuadInput) (Δ : ℤ) (z_iso : List ℤ) (j_iso : ℕ) : Bool :=
  let g := certGradList p z_iso j_iso
  let M₀ := 2 * Δ.natAbs * g.natAbs
  forallBelow (fun q =>
    !isPrimeBool q || SList.contains q || decide (HMod.hMod M₀ q ≠ 0) ||
    existsModSol p (q ^ (4 * padicValComp q g.natAbs + 1))) (M₀ + 1)

lemma computable_checkLocalA :
    Computable (fun q : List ℕ × QuadInput × List ℕ × ℤ × List (List ℤ) =>
      checkLocalA q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  let Ctx := List ℕ × QuadInput × List ℕ × ℤ × List (List ℤ)
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hS := comp_fst hid
  have hC := comp_snd hid
  have hp := comp_fst hC
  have hI := comp_fst (comp_snd hC)
  have hΔ := comp_fst (comp_snd (comp_snd hC))
  have hNc := computable_certN.comp hC
  have hM0 := comp_nat_mul (comp_nat_mul (Computable.const 2) (computable_int_natAbs.comp hΔ))
    (computable_int_natAbs.comp hNc)
  have hpred : Computable₂ (fun (q : Ctx) (r : ℕ) =>
      !isPrimeBool r || q.1.contains r ||
      decide (HMod.hMod (2 * q.2.2.2.1.natAbs * (certN q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).natAbs) r ≠ 0) ||
      existsModSol q.2.1 (r ^ (2 * (2 * q.2.2.1.length * padicValComp r q.2.2.2.1.natAbs +
        padicValComp r (certN q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).natAbs) + 1))) := by
    let Inp := Ctx × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hq := comp_fst hx
    have hr := comp_snd hx
    have b1 := comp_not (computable_isPrimeBool.comp hr)
    have b2 := computable_list_contains_nat.comp (hS.comp hq) hr
    have b3 := comp_ne_nat (comp_nat_mod (hM0.comp hq) hr) (Computable.const 0)
    have hv1 := computable_padicValComp.comp hr (computable_int_natAbs.comp (hΔ.comp hq))
    have hv2 := computable_padicValComp.comp hr (computable_int_natAbs.comp (hNc.comp hq))
    have hlen := Primrec.list_length.to_comp.comp (hI.comp hq)
    have hexp := comp_nat_add (comp_nat_mul (Computable.const 2)
      (comp_nat_add (comp_nat_mul (comp_nat_mul (Computable.const 2) hlen) hv1) hv2)) (Computable.const 1)
    have b4 := computable_existsModSol.comp (hp.comp hq) (computable_nat_pow.comp hr hexp)
    exact (comp_or (comp_or (comp_or b1 b2) b3) b4).to₂
  exact (computable_forallBelow hpred).comp hid (comp_nat_add hM0 (Computable.const 1))

lemma computable_checkLocalB :
    Computable (fun q : List ℕ × QuadInput × ℤ × List ℤ × ℕ =>
      checkLocalB q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  let Ctx := List ℕ × QuadInput × ℤ × List ℤ × ℕ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hS := comp_fst hid
  have hp := comp_fst (comp_snd hid)
  have hΔ := comp_fst (comp_snd (comp_snd hid))
  have hz := comp_fst (comp_snd (comp_snd (comp_snd hid)))
  have hj := comp_snd (comp_snd (comp_snd (comp_snd hid)))
  have hg := computable_certGradList.comp (Computable.pair hp (Computable.pair hz hj))
  have hM0 := comp_nat_mul (comp_nat_mul (Computable.const 2) (computable_int_natAbs.comp hΔ))
    (computable_int_natAbs.comp hg)
  have hpred : Computable₂ (fun (q : Ctx) (r : ℕ) =>
      !isPrimeBool r || q.1.contains r ||
      decide (HMod.hMod (2 * q.2.2.1.natAbs * (certGradList q.2.1 q.2.2.2.1 q.2.2.2.2).natAbs) r ≠ 0) ||
      existsModSol q.2.1 (r ^ (4 * padicValComp r (certGradList q.2.1 q.2.2.2.1 q.2.2.2.2).natAbs + 1))) := by
    let Inp := Ctx × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hq := comp_fst hx
    have hr := comp_snd hx
    have b1 := comp_not (computable_isPrimeBool.comp hr)
    have b2 := computable_list_contains_nat.comp (hS.comp hq) hr
    have b3 := comp_ne_nat (comp_nat_mod (hM0.comp hq) hr) (Computable.const 0)
    have hv := computable_padicValComp.comp hr (computable_int_natAbs.comp (hg.comp hq))
    have hexp := comp_nat_add (comp_nat_mul (Computable.const 4) hv) (Computable.const 1)
    have b4 := computable_existsModSol.comp (hp.comp hq) (computable_nat_pow.comp hr hexp)
    exact (comp_or (comp_or (comp_or b1 b2) b3) b4).to₂
  exact (computable_forallBelow hpred).comp hid (comp_nat_add hM0 (Computable.const 1))

def oddCertCheck (SList : List ℕ) (p : QuadInput) (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ))
    (isCaseA : Bool) (d_w : ℕ) (num_w : List ℤ) (j_iso : ℕ) : Bool :=
  !(findSplitCode p).isSome && certValidBool p I_list Δ adj &&
  if isCaseA then
    decide (certN p I_list Δ adj ≠ 0) && decide (0 < d_w) &&
    decide (num_w.length = p.1) && decide (quadEvalHomInt p (d_w : ℤ) num_w = 0) &&
    checkLocalA SList p I_list Δ adj
  else
    decide (3 ≤ I_list.length) && decide (certN p I_list Δ adj = 0) &&
    decide (num_w.length = p.1) && decide (j_iso < p.1) &&
    decide (certMatQList p num_w = 0) && decide (certGradList p num_w j_iso ≠ 0) &&
    checkLocalB SList p Δ num_w j_iso

lemma computable_oddCertCheck :
    Computable (fun q : List ℕ × (QuadInput × List ℕ × ℤ × List (List ℤ)) × (Bool × ℕ × List ℤ × ℕ) =>
      oddCertCheck q.1 q.2.1.1 q.2.1.2.1 q.2.1.2.2.1 q.2.1.2.2.2 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) := by
  let Ctx := List ℕ × (QuadInput × List ℕ × ℤ × List (List ℤ)) × (Bool × ℕ × List ℤ × ℕ)
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hS := comp_fst hid
  have hC := comp_fst (comp_snd hid)
  have hp := comp_fst hC
  have hI := comp_fst (comp_snd hC)
  have hΔ := comp_fst (comp_snd (comp_snd hC))
  have hW := comp_snd (comp_snd hid)
  have hA := comp_fst hW
  have hd := comp_fst (comp_snd hW)
  have hnum := comp_fst (comp_snd (comp_snd hW))
  have hj := comp_snd (comp_snd (comp_snd hW))
  have hns := comp_not (Primrec.option_isSome.to_comp.comp (computable_findSplitCode.comp hp))
  have hcv := computable_certValidBool.comp hC
  have hNc := computable_certN.comp hC
  have hcaseA := comp_and
    (comp_and
      (comp_and
        (comp_and (comp_ne_int hNc (Computable.const (0 : ℤ))) (comp_nat_lt (Computable.const 0) hd))
        (comp_eq_nat (Primrec.list_length.to_comp.comp hnum) (comp_fst hp)))
      (comp_eq_int
        (computable_quadEvalHomInt.comp (Computable.pair hp (Computable.pair (primrec_int_ofNat.to_comp.comp hd) hnum)))
        (Computable.const (0 : ℤ))))
    (computable_checkLocalA.comp (Computable.pair hS hC))
  have hcaseB := comp_and
    (comp_and
      (comp_and
        (comp_and
          (comp_and
            (comp_and (comp_nat_le (Computable.const 3) (Primrec.list_length.to_comp.comp hI))
              (comp_eq_int hNc (Computable.const (0 : ℤ))))
            (comp_eq_nat (Primrec.list_length.to_comp.comp hnum) (comp_fst hp)))
          (comp_nat_lt hj (comp_fst hp)))
        (comp_eq_int (computable_certMatQList.comp hp hnum) (Computable.const (0 : ℤ))))
      (comp_ne_int (computable_certGradList.comp (Computable.pair hp (Computable.pair hnum hj))) (Computable.const (0 : ℤ))))
    (computable_checkLocalB.comp (Computable.pair hS (Computable.pair hp (Computable.pair hΔ (Computable.pair hnum hj)))))
  refine (comp_and (comp_and hns hcv) (Computable.cond hA hcaseA hcaseB)).of_eq ?_
  rintro ⟨SList, ⟨p, I_list, Δ, adj⟩, ⟨isCaseA, d_w, num_w, j_iso⟩⟩
  unfold oddCertCheck
  cases isCaseA <;> rfl

lemma oddCertCheck_sound (SList : List ℕ) (hSList : ∀ q ∈ SList, q.Prime ∧ Odd q)
    (F : List (ℕ × ℕ)) (hF : ∀ pr ∈ F, pr.1.Prime ∧ Odd pr.2 ∧ pr.1 ∉ SList)
    (p : QuadInput) (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ))
    (isCaseA : Bool) (d_w : ℕ) (num_w : List ℤ) (j_iso : ℕ)
    (hok : oddCertCheck SList p I_list Δ adj isCaseA d_w num_w j_iso = true) (N_bound : ℕ) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ N_bound < q ∧
      (∀ pr ∈ F, ∃ r : ZMod pr.1, r ^ pr.2 = (q : ZMod pr.1)) ∧
      quadSol (Algebra.adjoin ℤ ((fun r : ℕ => (r : ℚ)⁻¹) '' ({q} ∪ (SList.toFinset : Set ℕ)))) p := by
  unfold oddCertCheck at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', certValidBool_iff] at hok
  rcases hok with ⟨⟨hns, hnd, hlt, h2, hΔ, hinv, hker_c, hin_c⟩, hcase⟩
  have hnot_split : ¬ quadSplit p := by
    apply (findSplitCode_none_iff p).mp
    cases h : findSplitCode p with
    | none => rfl
    | some _ => rw [h] at hns; cases hns
  refine exists_prime_lift_cert p hnot_split I_list Δ adj hnd hlt h2 hΔ hinv hker_c hin_c SList hSList F hF ?_ N_bound
  cases isCaseA with
  | true =>
    left
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcase
    rcases hcase with ⟨⟨⟨⟨hNc, hd_pos⟩, _⟩, hev⟩, hloc⟩
    refine ⟨hNc, ?_, ?_⟩
    · refine ⟨fun i => (num_w[i.1]?.getD 0 : ℚ) / (d_w : ℚ), ?_⟩
      have hq := quadEvalHomInt_eq_quadEval p (d_w : ℤ) (Int.natCast_ne_zero.mpr hd_pos.ne') num_w
      rw [hev, Int.cast_zero] at hq
      exact (mul_eq_zero.mp hq.symm).resolve_left (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd_pos.ne'))
    · intro q hq hqS hqd
      unfold checkLocalA at hloc
      rw [forallBelow_eq_true_iff] at hloc
      have hM0_pos : 0 < 2 * Δ.natAbs * (certN p I_list Δ adj).natAbs :=
        Nat.mul_pos (Nat.mul_pos (by norm_num) (Int.natAbs_pos.mpr hΔ)) (Int.natAbs_pos.mpr hNc)
      have hq_lt : q < 2 * Δ.natAbs * (certN p I_list Δ adj).natAbs + 1 :=
        Nat.lt_succ_of_le (Nat.le_of_dvd hM0_pos hqd)
      have h := hloc q hq_lt
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
        List.contains_iff_mem, decide_eq_true_eq] at h
      rcases h with ((hnp | hmem) | hndiv) | hsol
      · exact absurd ((isPrimeBool_iff q).mpr hq) hnp
      · exact absurd hmem hqS
      · exact absurd (Nat.mod_eq_zero_of_dvd hqd) hndiv
      · rw [padicValComp_eq q Δ.natAbs hq (Int.natAbs_ne_zero.mpr hΔ),
          padicValComp_eq q (certN p I_list Δ adj).natAbs hq (Int.natAbs_ne_zero.mpr hNc)] at hsol
        have he_pos : 0 < q ^ (2 * (2 * I_list.length * multiplicity q Δ.natAbs +
            multiplicity q (certN p I_list Δ adj).natAbs) + 1) := pow_pos hq.pos _
        obtain ⟨z, hz⟩ := (existsModSol_iff p _ he_pos).mp hsol
        exact ⟨z, by simpa [Int.natCast_pow] using hz⟩
  | false =>
    right
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcase
    rcases hcase with ⟨⟨⟨⟨⟨⟨h3, hNc0⟩, _⟩, hj_lt⟩, hmat0⟩, hg_ne⟩, hloc⟩
    let j_fin : Fin p.1 := ⟨j_iso, hj_lt⟩
    refine ⟨h3, hNc0, fun i => num_w[i.1]?.getD 0, j_fin, ?_, ?_, ?_⟩
    · rw [← certMatQList_eq]; exact hmat0
    · rw [← certGradList_eq p num_w j_fin]; exact hg_ne
    · intro q hq hqS hqd
      rw [← certGradList_eq p num_w j_fin] at hqd ⊢
      unfold checkLocalB at hloc
      rw [forallBelow_eq_true_iff] at hloc
      have hM0_pos : 0 < 2 * Δ.natAbs * (certGradList p num_w j_iso).natAbs :=
        Nat.mul_pos (Nat.mul_pos (by norm_num) (Int.natAbs_pos.mpr hΔ)) (Int.natAbs_pos.mpr hg_ne)
      have hq_lt : q < 2 * Δ.natAbs * (certGradList p num_w j_iso).natAbs + 1 :=
        Nat.lt_succ_of_le (Nat.le_of_dvd hM0_pos hqd)
      have h := hloc q hq_lt
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
        List.contains_iff_mem, decide_eq_true_eq] at h
      rcases h with ((hnp | hmem) | hndiv) | hsol
      · exact absurd ((isPrimeBool_iff q).mpr hq) hnp
      · exact absurd hmem hqS
      · exact absurd (Nat.mod_eq_zero_of_dvd hqd) hndiv
      · rw [padicValComp_eq q (certGradList p num_w j_iso).natAbs hq (Int.natAbs_ne_zero.mpr hg_ne)] at hsol
        have he_pos : 0 < q ^ (4 * multiplicity q (certGradList p num_w j_iso).natAbs + 1) := pow_pos hq.pos _
        obtain ⟨z, hz⟩ := (existsModSol_iff p _ he_pos).mp hsol
        exact ⟨z, by simpa [Int.natCast_pow] using hz⟩

end CertCheckers

section PowCheckers

def checkPowList (F : List (ℕ × ℕ)) (q : ℕ) : Bool :=
  forallBelow (fun idx =>
    let pr := F[idx]?.getD (1, 1)
    existsBelow (fun r => decide (HMod.hMod (r ^ pr.2) pr.1 = HMod.hMod q pr.1)) pr.1) F.length

lemma computable_checkPowList : Computable₂ checkPowList := by
  let Ctx := (List (ℕ × ℕ) × ℕ) × ℕ
  have hpr : Computable (fun q : Ctx => q.1.1[q.2]?.getD (1, 1)) :=
    (computable_option_getD (1, 1)).comp
      (computable_list_getElem?_nat.comp (Computable.pair (comp_fst (comp_fst Computable.id)) (comp_snd Computable.id)))
  have hinner : Computable₂ (fun (qidx : Ctx) (r : ℕ) =>
      let pr := qidx.1.1[qidx.2]?.getD (1, 1)
      decide (HMod.hMod (r ^ pr.2) pr.1 = HMod.hMod qidx.1.2 pr.1)) := by
    let Inp := Ctx × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hq := comp_fst hx
    have hr := comp_snd hx
    have hpow := computable_nat_pow.comp hr (comp_snd (hpr.comp hq))
    have hlhs := comp_nat_mod hpow (comp_fst (hpr.comp hq))
    have hrhs := comp_nat_mod (comp_snd (comp_fst hq)) (comp_fst (hpr.comp hq))
    exact (comp_eq_nat hlhs hrhs).to₂
  have hmid := ((computable_existsBelow hinner).comp Computable.id (comp_fst hpr)).to₂
  exact ((computable_forallBelow hmid).comp Computable.id
    (Primrec.list_length.to_comp.comp (comp_fst Computable.id))).to₂

lemma checkPowList_iff (F : List (ℕ × ℕ)) (hF : ∀ pr ∈ F, 0 < pr.1) (q : ℕ) :
    checkPowList F q = true ↔ ∀ pr ∈ F, ∃ r : ZMod pr.1, r ^ pr.2 = (q : ZMod pr.1) := by
  unfold checkPowList
  simp only [forallBelow_eq_true_iff, existsBelow_eq_true_iff, decide_eq_true_eq]
  constructor
  · intro h pr hpr
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hpr
    obtain ⟨r, _, hr⟩ := h idx hidx
    simp only [List.getElem?_eq_getElem hidx, Option.getD_some] at hr
    refine ⟨(r : ZMod F[idx].1), ?_⟩
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
    exact hr
  · intro h idx hidx
    have hpos : 0 < F[idx].1 := hF _ (List.getElem_mem hidx)
    have : NeZero F[idx].1 := ⟨hpos.ne'⟩
    obtain ⟨r, hr⟩ := h _ (List.getElem_mem hidx)
    simp only [List.getElem?_eq_getElem hidx, Option.getD_some]
    refine ⟨r.val, ZMod.val_lt r, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, ZMod.natCast_zmod_val]
    exact hr

def evenCond (F : List (ℕ × ℕ)) (m : ℕ) (a : ℤ) : Bool :=
  decide (0 < m) && decide (Nat.gcd a.natAbs m = 1) &&
  forallBelow (fun idx =>
    let pr := F[idx]?.getD (1, 1)
    decide (HMod.hMod m pr.1 ≠ 0) ||
    existsBelow (fun r => intDvdNatBool ((r : ℤ) ^ pr.2 - a) pr.1) pr.1) F.length

lemma computable_evenCond :
    Computable (fun q : List (ℕ × ℕ) × ℕ × ℤ => evenCond q.1 q.2.1 q.2.2) := by
  let Ctx := List (ℕ × ℕ) × ℕ × ℤ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hF := comp_fst hid
  have hm := comp_fst (comp_snd hid)
  have ha := comp_snd (comp_snd hid)
  have c1 := comp_nat_lt (Computable.const 0) hm
  have c2 := comp_eq_nat (computable_nat_gcd.comp (computable_int_natAbs.comp ha) hm) (Computable.const 1)
  have hpr : Computable (fun q : Ctx × ℕ => q.1.1[q.2]?.getD (1, 1)) :=
    (computable_option_getD (1, 1)).comp
      (computable_list_getElem?_nat.comp (Computable.pair (hF.comp (comp_fst Computable.id)) (comp_snd Computable.id)))
  have hinner : Computable₂ (fun (qidx : Ctx × ℕ) (r : ℕ) =>
      let pr := qidx.1.1[qidx.2]?.getD (1, 1)
      intDvdNatBool ((r : ℤ) ^ pr.2 - qidx.1.2.2) pr.1) := by
    let Inp := (Ctx × ℕ) × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hq := comp_fst hx
    have hr := comp_snd hx
    have hpow := primrec_int_ofNat.to_comp.comp (computable_nat_pow.comp hr (comp_snd (hpr.comp hq)))
    have hsub := computable_int_sub.comp hpow (ha.comp (comp_fst hq))
    exact (computable_intDvdNatBool.comp hsub (comp_fst (hpr.comp hq))).to₂
  have hmid : Computable₂ (fun (q : Ctx) (idx : ℕ) =>
      let pr := q.1[idx]?.getD (1, 1)
      decide (HMod.hMod q.2.1 pr.1 ≠ 0) ||
      existsBelow (fun r => intDvdNatBool ((r : ℤ) ^ pr.2 - q.2.2) pr.1) pr.1) := by
    have b1 := comp_ne_nat (comp_nat_mod (hm.comp (comp_fst Computable.id)) (comp_fst hpr)) (Computable.const 0)
    have b2 := (computable_existsBelow hinner).comp Computable.id (comp_fst hpr)
    exact (comp_or b1 b2).to₂
  have c3 := (computable_forallBelow hmid).comp hid (Primrec.list_length.to_comp.comp hF)
  exact comp_and (comp_and c1 c2) c3

lemma evenCond_iff (F : List (ℕ × ℕ)) (hF : ∀ pr ∈ F, 0 < pr.1) (m : ℕ) (a : ℤ) :
    evenCond F m a = true ↔
      0 < m ∧ Int.gcd a m = 1 ∧
      ∀ pr ∈ F, pr.1 ∣ m → ∃ r : ZMod pr.1, r ^ pr.2 = (a : ZMod pr.1) := by
  unfold evenCond
  simp only [Bool.and_eq_true, decide_eq_true_eq, forallBelow_eq_true_iff, Bool.or_eq_true,
    existsBelow_eq_true_iff, intDvdNatBool_iff]
  rw [and_assoc]
  have hgcd : Nat.gcd a.natAbs m = 1 ↔ Int.gcd a m = 1 := Iff.rfl
  rw [hgcd]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h pr hpr hdvd
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hpr
    rcases h idx hidx with hnd | ⟨r, _, hr⟩
    · simp only [List.getElem?_eq_getElem hidx, Option.getD_some] at hnd
      exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hnd
    · simp only [List.getElem?_eq_getElem hidx, Option.getD_some] at hr
      refine ⟨(r : ZMod F[idx].1), ?_⟩
      rw [← sub_eq_zero]
      have hcast : ((r : ZMod F[idx].1) ^ F[idx].2 - (a : ZMod F[idx].1)) =
          (((r : ℤ) ^ F[idx].2 - a : ℤ) : ZMod F[idx].1) := by push_cast; rfl
      rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hr
  · intro h idx hidx
    simp only [List.getElem?_eq_getElem hidx, Option.getD_some]
    by_cases hdvd : F[idx].1 ∣ m
    · right
      have hpos : 0 < F[idx].1 := hF _ (List.getElem_mem hidx)
      have : NeZero F[idx].1 := ⟨hpos.ne'⟩
      obtain ⟨r, hr⟩ := h _ (List.getElem_mem hidx) hdvd
      refine ⟨r.val, ZMod.val_lt r, ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [ZMod.natCast_zmod_val, hr, sub_self]
    · exact Or.inl (fun hm => hdvd (Nat.dvd_of_mod_eq_zero hm))

end PowCheckers

end PrimeQuadraticDecision
