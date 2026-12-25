import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.StageBuild

/-!
# NonSplitAlg

Proves Clause A (`ComputablePred (fun p => ¬ quadSplit p ∧ quadSol L p)`) via
`computablePred_of_bool_witnesses` using:
- Positive witness checker `posCheck` (a solution `(d, num)` with all prime factors of `d` in `S`,
  plus `¬ quadSplit p`).
- 6-tag negative witness checker `negCheck` (tag 0: `quadSplit p`, tag 1: congruence obstruction
  mod `M` coprime to `S`, tag 2: rank 0 nonzero constant, tag 3: rank 1 failure via `rank1_sol_iff`,
  tag 4: rank ≥ 2 `N ≠ 0` no `ℚ`-solution via `rat_sol_iff_augMinor` + `rat_hom_zero_iff_small`,
  tag 5: rank ≥ 2 `N = 0` anisotropic `M_I` + congruence obstruction mod `nonSPart inS Δ.natAbs`).
-/

namespace PrimeQuadraticDecision

section SignedVecAndSmallZero

def decodeVecSigned (m B c : ℕ) : List ℤ :=
  (List.range m).map (fun i => (HMod.hMod (c / (2 * B + 1) ^ i) (2 * B + 1) : ℤ) - (B : ℤ))

lemma computable_decodeVecSigned :
    Computable (fun q : ℕ × ℕ × ℕ => decodeVecSigned q.1 q.2.1 q.2.2) := by
  let build : (ℕ × ℕ) → ℕ → List ℤ := fun bc n =>
    Nat.rec ([] : List ℤ) (fun k acc =>
      acc ++ [(HMod.hMod (bc.2 / (2 * bc.1 + 1) ^ k) (2 * bc.1 + 1) : ℤ) - (bc.1 : ℤ)]) n
  have hbuild : Computable₂ build := by
    have hstep : Computable₂ (fun (q : (ℕ × ℕ) × ℕ) (p : ℕ × List ℤ) =>
        p.2 ++ [(HMod.hMod (q.1.2 / (2 * q.1.1 + 1) ^ p.1) (2 * q.1.1 + 1) : ℤ) - (q.1.1 : ℤ)]) := by
      let Inp := ((ℕ × ℕ) × ℕ) × (ℕ × List ℤ)
      have hx : Computable (fun x : Inp => x) := Computable.id
      have hB := comp_fst (comp_fst (comp_fst hx))
      have hc := comp_snd (comp_fst (comp_fst hx))
      have hk := comp_fst (comp_snd hx)
      have hacc := comp_snd (comp_snd hx)
      have hbase := comp_nat_add (comp_nat_mul (Computable.const 2) hB) (Computable.const 1)
      have hpow := computable_nat_pow.comp hbase hk
      have hmod := comp_nat_mod (comp_nat_div hc hpow) hbase
      have hint := computable_int_sub.comp (primrec_int_ofNat.to_comp.comp hmod) (primrec_int_ofNat.to_comp.comp hB)
      have hsing := Primrec.list_cons.to_comp.comp hint (Computable.const ([] : List ℤ))
      exact (Primrec.list_append.to_comp.comp hacc hsing).to₂
    refine (Computable.nat_rec Computable.snd (Computable.const ([] : List ℤ)) hstep).of_eq ?_
    rintro ⟨bc, n⟩
    induction n with
    | zero => rfl
    | succ k ih => dsimp [build] at ih ⊢
  refine (hbuild.comp (comp_snd Computable.id) (comp_fst Computable.id)).of_eq ?_
  rintro ⟨m, B, c⟩
  dsimp only [decodeVecSigned]
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← ih]
    rfl

lemma exists_code_of_vecH_le (m B : ℕ) (y : Fin m → ℤ) (hy : vecH y ≤ (B : ℤ)) :
    ∃ c < (2 * B + 1) ^ m, ∀ i : Fin m, (decodeVecSigned m B c)[i.1]?.getD 0 = y i := by
  have hbase_pos : 0 < 2 * B + 1 := by omega
  have hdigits : ∀ n : ℕ, ∀ f : Fin n → ℕ, (∀ i, f i < 2 * B + 1) →
      ∃ c < (2 * B + 1) ^ n, ∀ i : Fin n, HMod.hMod (c / (2 * B + 1) ^ i.1) (2 * B + 1) = f i := by
    intro n; induction n with
    | zero => intro f _; exact ⟨0, by simp, fun i => i.elim0⟩
    | succ n ih =>
      intro f hf
      obtain ⟨c₀, hc₀_lt, hc₀_eq⟩ := ih (fun i : Fin n => f i.succ) (fun i => hf i.succ)
      refine ⟨f 0 + (2 * B + 1) * c₀, ?_, ?_⟩
      · have h1 : f 0 + (2 * B + 1) * c₀ < (2 * B + 1) + (2 * B + 1) * c₀ := Nat.add_lt_add_right (hf 0) _
        have h2 : (2 * B + 1) + (2 * B + 1) * c₀ = (2 * B + 1) * (c₀ + 1) := by ring
        have h3 : (2 * B + 1) * (c₀ + 1) ≤ (2 * B + 1) * (2 * B + 1) ^ n := Nat.mul_le_mul_left _ hc₀_lt
        rw [pow_succ']; omega
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.val_zero, pow_zero, Nat.div_one]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
        · simp only [Fin.val_succ, pow_succ']
          rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hbase_pos, Nat.div_eq_of_lt (hf 0), zero_add]
          exact hc₀_eq j
  have habs : ∀ i : Fin m, |y i| ≤ (B : ℤ) := fun i => by
    have hle_gen : ∀ s : Finset (Fin m), i ∈ s → |y i| ≤ s.fold max 0 (fun j => |y j|) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro h; simp at h
      | cons a s ha ih =>
        intro hmem
        rw [Finset.fold_cons]
        rcases Finset.mem_cons.mp hmem with rfl | hs
        · exact le_max_left _ _
        · exact le_trans (ih hs) (le_max_right _ _)
    exact le_trans (hle_gen Finset.univ (Finset.mem_univ i)) hy
  let f : Fin m → ℕ := fun i => (y i + (B : ℤ)).toNat
  have hf : ∀ i, f i < 2 * B + 1 := fun i => by
    have h1 := abs_le.mp (habs i)
    dsimp [f]; omega
  obtain ⟨c, hc_lt, hc_eq⟩ := hdigits m f hf
  refine ⟨c, hc_lt, fun i => ?_⟩
  unfold decodeVecSigned
  rw [List.getElem?_eq_getElem (by simp [i.2]), Option.getD_some, List.getElem_map, List.getElem_range, hc_eq i]
  have h1 := abs_le.mp (habs i)
  dsimp [f]; omega

lemma vecH_decodeVecSigned_le (m B c : ℕ) :
    vecH (fun a : Fin m => (decodeVecSigned m B c)[a.1]?.getD 0) ≤ (B : ℤ) := by
  unfold vecH
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty => exact Int.natCast_nonneg B
  | cons a s ha ih =>
    rw [Finset.fold_cons]
    refine max_le ?_ ih
    dsimp only; unfold decodeVecSigned
    rw [List.getElem?_eq_getElem (by simp [a.2]), Option.getD_some, List.getElem_map, List.getElem_range]
    have hlt_m : HMod.hMod (c / (2 * B + 1) ^ a.1) (2 * B + 1) < 2 * B + 1 := Nat.mod_lt _ (by omega)
    have hle_z : ((HMod.hMod (c / (2 * B + 1) ^ a.1) (2 * B + 1) : ℕ) : ℤ) ≤ 2 * (B : ℤ) := by
      exact_mod_cast Nat.lt_succ_iff.mp hlt_m
    have hnn_z : (0 : ℤ) ≤ ((HMod.hMod (c / (2 * B + 1) ^ a.1) (2 * B + 1) : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [abs_le]; constructor <;> linarith

def augEntry (p : QuadInput) (I_list : List ℕ) (Nc : ℤ) (a b : ℕ) : ℤ :=
  if a < I_list.length then
    if b < I_list.length then quadMatNat p (I_list[a]?.getD 0) (I_list[b]?.getD 0) else 0
  else if b < I_list.length then 0 else -Nc

lemma computable_augEntry :
    Computable (fun q : (QuadInput × List ℕ × ℤ) × (ℕ × ℕ) => augEntry q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) := by
  let Ctx := (QuadInput × List ℕ × ℤ) × (ℕ × ℕ)
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hp := comp_fst (comp_fst hid)
  have hI := comp_fst (comp_snd (comp_fst hid))
  have hNc := comp_snd (comp_snd (comp_fst hid))
  have ha := comp_fst (comp_snd hid)
  have hb := comp_snd (comp_snd hid)
  have hlen := Primrec.list_length.to_comp.comp hI
  have hIa := computable_list_getD_nat.comp (Computable.pair hI ha)
  have hIb := computable_list_getD_nat.comp (Computable.pair hI hb)
  have hm := computable_quadMatNat.comp (Computable.pair hp (Computable.pair hIa hIb))
  have hb_lt := comp_nat_lt hb hlen
  have h1 := Computable.cond hb_lt hm (Computable.const (0 : ℤ))
  have h2 := Computable.cond hb_lt (Computable.const (0 : ℤ)) (computable_int_neg.comp hNc)
  refine (Computable.cond (comp_nat_lt ha hlen) h1 h2).of_eq ?_
  rintro ⟨⟨p, I_list, Nc⟩, a, b⟩
  unfold augEntry; dsimp only
  by_cases ha' : a < I_list.length <;> by_cases hb' : b < I_list.length <;> simp [ha', hb']

def augMatS (p : QuadInput) (I_list : List ℕ) (Nc : ℤ) : ℕ :=
  (((List.range (I_list.length + 1)).map (fun a =>
    ((List.range (I_list.length + 1)).map (fun b => ((augEntry p I_list Nc a b).natAbs : ℤ))).sum)).sum).natAbs

def augMatQ (p : QuadInput) (I_list : List ℕ) (Nc : ℤ) (y : List ℤ) : ℤ :=
  ((List.range (I_list.length + 1)).map (fun a =>
    ((List.range (I_list.length + 1)).map (fun b => augEntry p I_list Nc a b * y[a]?.getD 0 * y[b]?.getD 0)).sum)).sum

def noSmallZeroAug (p : QuadInput) (I_list : List ℕ) (Nc : ℤ) : Bool :=
  let r1 := I_list.length + 1
  let B := (3 * augMatS p I_list Nc + 2) ^ r1
  forallBelow (fun c =>
    let y := decodeVecSigned r1 B c
    !existsBelow (fun i => decide (y[i]?.getD 0 ≠ 0)) r1 || decide (augMatQ p I_list Nc y ≠ 0)) ((2 * B + 1) ^ r1)

lemma computable_augMatS :
    Computable (fun q : QuadInput × List ℕ × ℤ => augMatS q.1 q.2.1 q.2.2) := by
  let Ctx := QuadInput × List ℕ × ℤ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hr1 := comp_nat_add (Primrec.list_length.to_comp.comp (comp_fst (comp_snd hid))) (Computable.const 1)
  have hinner : Computable₂ (fun (qa : Ctx × ℕ) (b : ℕ) => ((augEntry qa.1.1 qa.1.2.1 qa.1.2.2 qa.2 b).natAbs : ℤ)) := by
    let Inp := (Ctx × ℕ) × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have he := computable_augEntry.comp (Computable.pair (comp_fst (comp_fst hx))
      (Computable.pair (comp_snd (comp_fst hx)) (comp_snd hx)))
    exact (primrec_int_ofNat.to_comp.comp (computable_int_natAbs.comp he)).to₂
  have houter := (comp_sumRangeInt hinner (hr1.comp (comp_fst Computable.id))).to₂
  exact computable_int_natAbs.comp (comp_sumRangeInt houter hr1)

lemma computable_augMatQ :
    Computable (fun q : (QuadInput × List ℕ × ℤ) × List ℤ => augMatQ q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let Ctx := (QuadInput × List ℕ × ℤ) × List ℤ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hr1 := comp_nat_add (Primrec.list_length.to_comp.comp (comp_fst (comp_snd (comp_fst hid)))) (Computable.const 1)
  have hinner : Computable₂ (fun (qa : Ctx × ℕ) (b : ℕ) =>
      augEntry qa.1.1.1 qa.1.1.2.1 qa.1.1.2.2 qa.2 b * qa.1.2[qa.2]?.getD 0 * qa.1.2[b]?.getD 0) := by
    let Inp := (Ctx × ℕ) × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hq := comp_fst (comp_fst hx)
    have ha := comp_snd (comp_fst hx)
    have hb := comp_snd hx
    have he := computable_augEntry.comp (Computable.pair (comp_fst hq) (Computable.pair ha hb))
    have hya := computable_list_getD_int.comp (Computable.pair (comp_snd hq) ha)
    have hyb := computable_list_getD_int.comp (Computable.pair (comp_snd hq) hb)
    exact (computable_int_mul.comp (computable_int_mul.comp he hya) hyb).to₂
  have houter := (comp_sumRangeInt hinner (hr1.comp (comp_fst Computable.id))).to₂
  exact comp_sumRangeInt houter hr1

lemma computable_noSmallZeroAug :
    Computable (fun q : QuadInput × List ℕ × ℤ => noSmallZeroAug q.1 q.2.1 q.2.2) := by
  let Ctx := QuadInput × List ℕ × ℤ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hr1 := comp_nat_add (Primrec.list_length.to_comp.comp (comp_fst (comp_snd hid))) (Computable.const 1)
  have hB := computable_nat_pow.comp
    (comp_nat_add (comp_nat_mul (Computable.const 3) computable_augMatS) (Computable.const 2)) hr1
  have hbound := computable_nat_pow.comp
    (comp_nat_add (comp_nat_mul (Computable.const 2) hB) (Computable.const 1)) hr1
  have hpred : Computable₂ (fun (q : Ctx) (c : ℕ) =>
      let r1 := q.2.1.length + 1
      let B := (3 * augMatS q.1 q.2.1 q.2.2 + 2) ^ r1
      let y := decodeVecSigned r1 B c
      !existsBelow (fun i => decide (y[i]?.getD 0 ≠ 0)) r1 || decide (augMatQ q.1 q.2.1 q.2.2 y ≠ 0)) := by
    let Inp := Ctx × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hq := comp_fst hx
    have hc := comp_snd hx
    have hy := computable_decodeVecSigned.comp (Computable.pair (hr1.comp hq) (Computable.pair (hB.comp hq) hc))
    have hnz_pred : Computable₂ (fun (x : Inp) (i : ℕ) =>
        decide ((decodeVecSigned (x.1.2.1.length + 1) ((3 * augMatS x.1.1 x.1.2.1 x.1.2.2 + 2) ^ (x.1.2.1.length + 1)) x.2)[i]?.getD 0 ≠ 0)) :=
      (comp_ne_int (computable_list_getD_int.comp (Computable.pair (hy.comp (comp_fst Computable.id)) (comp_snd Computable.id)))
        (Computable.const (0 : ℤ))).to₂
    have b1 := comp_not ((computable_existsBelow hnz_pred).comp hx (hr1.comp hq))
    have b2 := comp_ne_int (computable_augMatQ.comp (Computable.pair hq hy)) (Computable.const (0 : ℤ))
    exact (comp_or b1 b2).to₂
  exact (computable_forallBelow hpred).comp hid hbound

def minorMatS (p : QuadInput) (I_list : List ℕ) : ℕ :=
  (((List.range I_list.length).map (fun a =>
    ((List.range I_list.length).map (fun b => ((quadMatNat p (I_list[a]?.getD 0) (I_list[b]?.getD 0)).natAbs : ℤ))).sum)).sum).natAbs

def minorMatQ (p : QuadInput) (I_list : List ℕ) (y : List ℤ) : ℤ :=
  ((List.range I_list.length).map (fun a =>
    ((List.range I_list.length).map (fun b =>
      quadMatNat p (I_list[a]?.getD 0) (I_list[b]?.getD 0) * y[a]?.getD 0 * y[b]?.getD 0)).sum)).sum

def noSmallZeroMinor (p : QuadInput) (I_list : List ℕ) : Bool :=
  let r := I_list.length
  let B := (3 * minorMatS p I_list + 2) ^ r
  forallBelow (fun c =>
    let y := decodeVecSigned r B c
    !existsBelow (fun i => decide (y[i]?.getD 0 ≠ 0)) r || decide (minorMatQ p I_list y ≠ 0)) ((2 * B + 1) ^ r)

lemma computable_minorMatS : Computable₂ minorMatS := by
  let Ctx := QuadInput × List ℕ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hr := Primrec.list_length.to_comp.comp (comp_snd hid)
  have hinner : Computable₂ (fun (qa : Ctx × ℕ) (b : ℕ) =>
      ((quadMatNat qa.1.1 (qa.1.2[qa.2]?.getD 0) (qa.1.2[b]?.getD 0)).natAbs : ℤ)) := by
    let Inp := (Ctx × ℕ) × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hq := comp_fst (comp_fst hx)
    have ha := comp_snd (comp_fst hx)
    have hb := comp_snd hx
    have hIa := computable_list_getD_nat.comp (Computable.pair (comp_snd hq) ha)
    have hIb := computable_list_getD_nat.comp (Computable.pair (comp_snd hq) hb)
    have hm := computable_quadMatNat.comp (Computable.pair (comp_fst hq) (Computable.pair hIa hIb))
    exact (primrec_int_ofNat.to_comp.comp (computable_int_natAbs.comp hm)).to₂
  have houter := (comp_sumRangeInt hinner (hr.comp (comp_fst Computable.id))).to₂
  exact (computable_int_natAbs.comp (comp_sumRangeInt houter hr)).to₂

lemma computable_minorMatQ :
    Computable (fun q : (QuadInput × List ℕ) × List ℤ => minorMatQ q.1.1 q.1.2 q.2) := by
  let Ctx := (QuadInput × List ℕ) × List ℤ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hr := Primrec.list_length.to_comp.comp (comp_snd (comp_fst hid))
  have hinner : Computable₂ (fun (qa : Ctx × ℕ) (b : ℕ) =>
      quadMatNat qa.1.1.1 (qa.1.1.2[qa.2]?.getD 0) (qa.1.1.2[b]?.getD 0) * qa.1.2[qa.2]?.getD 0 * qa.1.2[b]?.getD 0) := by
    let Inp := (Ctx × ℕ) × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hq := comp_fst (comp_fst hx)
    have ha := comp_snd (comp_fst hx)
    have hb := comp_snd hx
    have hIa := computable_list_getD_nat.comp (Computable.pair (comp_snd (comp_fst hq)) ha)
    have hIb := computable_list_getD_nat.comp (Computable.pair (comp_snd (comp_fst hq)) hb)
    have hm := computable_quadMatNat.comp (Computable.pair (comp_fst (comp_fst hq)) (Computable.pair hIa hIb))
    have hya := computable_list_getD_int.comp (Computable.pair (comp_snd hq) ha)
    have hyb := computable_list_getD_int.comp (Computable.pair (comp_snd hq) hb)
    exact (computable_int_mul.comp (computable_int_mul.comp hm hya) hyb).to₂
  have houter := (comp_sumRangeInt hinner (hr.comp (comp_fst Computable.id))).to₂
  exact comp_sumRangeInt houter hr

lemma computable_noSmallZeroMinor : Computable₂ noSmallZeroMinor := by
  let Ctx := QuadInput × List ℕ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hr := Primrec.list_length.to_comp.comp (comp_snd hid)
  have hB := computable_nat_pow.comp
    (comp_nat_add (comp_nat_mul (Computable.const 3) computable_minorMatS) (Computable.const 2)) hr
  have hbound := computable_nat_pow.comp
    (comp_nat_add (comp_nat_mul (Computable.const 2) hB) (Computable.const 1)) hr
  have hpred : Computable₂ (fun (q : Ctx) (c : ℕ) =>
      let r := q.2.length
      let B := (3 * minorMatS q.1 q.2 + 2) ^ r
      let y := decodeVecSigned r B c
      !existsBelow (fun i => decide (y[i]?.getD 0 ≠ 0)) r || decide (minorMatQ q.1 q.2 y ≠ 0)) := by
    let Inp := Ctx × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hq := comp_fst hx
    have hc := comp_snd hx
    have hy := computable_decodeVecSigned.comp (Computable.pair (hr.comp hq) (Computable.pair (hB.comp hq) hc))
    have hnz_pred : Computable₂ (fun (x : Inp) (i : ℕ) =>
        decide ((decodeVecSigned x.1.2.length ((3 * minorMatS x.1.1 x.1.2 + 2) ^ x.1.2.length) x.2)[i]?.getD 0 ≠ 0)) :=
      (comp_ne_int (computable_list_getD_int.comp (Computable.pair (hy.comp (comp_fst Computable.id)) (comp_snd Computable.id)))
        (Computable.const (0 : ℤ))).to₂
    have b1 := comp_not ((computable_existsBelow hnz_pred).comp hx (hr.comp hq))
    have b2 := comp_ne_int (computable_minorMatQ.comp (Computable.pair hq hy)) (Computable.const (0 : ℤ))
    exact (comp_or b1 b2).to₂
  exact ((computable_forallBelow hpred).comp hid hbound).to₂

end SignedVecAndSmallZero

section PosAndNegCheckers

def allPrimeFactorsInS (inS : ℕ → Bool) (d : ℕ) : Bool :=
  decide (0 < d) && forallBelow (fun r => !isPrimeBool r || decide (HMod.hMod d r ≠ 0) || inS r) (d + 1)

def allPrimeFactorsNotInS (inS : ℕ → Bool) (M : ℕ) : Bool :=
  decide (0 < M) && forallBelow (fun r => !isPrimeBool r || decide (HMod.hMod M r ≠ 0) || !(inS r)) (M + 1)

lemma computable_allPrimeFactorsInS {inS : ℕ → Bool} (hinS : Computable inS) :
    Computable (allPrimeFactorsInS inS) := by
  have h1 := comp_nat_lt (Computable.const 0) Computable.id
  have hpred : Computable₂ (fun (d : ℕ) (r : ℕ) => !isPrimeBool r || decide (HMod.hMod d r ≠ 0) || inS r) :=
    (comp_or (comp_or (comp_not (computable_isPrimeBool.comp (comp_snd Computable.id)))
      (comp_ne_nat (comp_nat_mod (comp_fst Computable.id) (comp_snd Computable.id)) (Computable.const 0)))
      (hinS.comp (comp_snd Computable.id))).to₂
  exact comp_and h1 ((computable_forallBelow hpred).comp Computable.id (comp_nat_add Computable.id (Computable.const 1)))

lemma computable_allPrimeFactorsNotInS {inS : ℕ → Bool} (hinS : Computable inS) :
    Computable (allPrimeFactorsNotInS inS) := by
  have h1 := comp_nat_lt (Computable.const 0) Computable.id
  have hpred : Computable₂ (fun (M : ℕ) (r : ℕ) => !isPrimeBool r || decide (HMod.hMod M r ≠ 0) || !(inS r)) :=
    (comp_or (comp_or (comp_not (computable_isPrimeBool.comp (comp_snd Computable.id)))
      (comp_ne_nat (comp_nat_mod (comp_fst Computable.id) (comp_snd Computable.id)) (Computable.const 0)))
      (comp_not (hinS.comp (comp_snd Computable.id)))).to₂
  exact comp_and h1 ((computable_forallBelow hpred).comp Computable.id (comp_nat_add Computable.id (Computable.const 1)))

lemma allPrimeFactorsInS_iff {S : Set ℕ} {inS : ℕ → Bool} (hinS : ∀ q, inS q = true ↔ q ∈ S) (d : ℕ) :
    allPrimeFactorsInS inS d = true ↔ 0 < d ∧ ∀ r, r.Prime → r ∣ d → r ∈ S := by
  unfold allPrimeFactorsInS
  rw [Bool.and_eq_true, decide_eq_true_eq, forallBelow_eq_true_iff]
  constructor
  · rintro ⟨hd, hall⟩
    refine ⟨hd, fun r hr hdiv => ?_⟩
    have h := hall r (Nat.lt_succ_of_le (Nat.le_of_dvd hd hdiv))
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq] at h
    rcases h with (hnp | hnd) | hmem
    · exact absurd ((isPrimeBool_iff r).mpr hr) hnp
    · exact absurd (Nat.mod_eq_zero_of_dvd hdiv) hnd
    · exact (hinS r).mp hmem
  · rintro ⟨hd, hall⟩
    refine ⟨hd, fun r _ => ?_⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq]
    by_cases hr : r.Prime
    · by_cases hdiv : r ∣ d
      · exact Or.inr ((hinS r).mpr (hall r hr hdiv))
      · exact Or.inl (Or.inr fun hm => hdiv (Nat.dvd_of_mod_eq_zero hm))
    · exact Or.inl (Or.inl fun ht => hr ((isPrimeBool_iff r).mp ht))

lemma allPrimeFactorsNotInS_iff {S : Set ℕ} {inS : ℕ → Bool} (hinS : ∀ q, inS q = true ↔ q ∈ S)
    (hSpr : ∀ q ∈ S, q.Prime) (M : ℕ) :
    allPrimeFactorsNotInS inS M = true ↔ 0 < M ∧ ∀ q ∈ S, Nat.Coprime M q := by
  unfold allPrimeFactorsNotInS
  rw [Bool.and_eq_true, decide_eq_true_eq, forallBelow_eq_true_iff]
  constructor
  · rintro ⟨hM, hall⟩
    refine ⟨hM, fun q hq => ?_⟩
    rw [Nat.coprime_comm]
    refine (hSpr q hq).coprime_iff_not_dvd.mpr fun hdiv => ?_
    have h := hall q (Nat.lt_succ_of_le (Nat.le_of_dvd hM hdiv))
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq] at h
    rcases h with (hnp | hnd) | hns
    · exact hnp ((isPrimeBool_iff q).mpr (hSpr q hq))
    · exact hnd (Nat.mod_eq_zero_of_dvd hdiv)
    · exact hns ((hinS q).mpr hq)
  · rintro ⟨hM, hcop⟩
    refine ⟨hM, fun r _ => ?_⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq]
    by_cases hr : r.Prime
    · by_cases hdiv : r ∣ M
      · right; intro ht
        have hrS : r ∈ S := (hinS r).mp ht
        have hc := (hcop r hrS).symm
        exact hr.not_dvd_one (hc.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hdiv 1))
      · exact Or.inl (Or.inr fun hm => hdiv (Nat.dvd_of_mod_eq_zero hm))
    · exact Or.inl (Or.inl fun ht => hr ((isPrimeBool_iff r).mp ht))

def posCheck (inS : ℕ → Bool) (p : QuadInput) (code : ℕ) : Bool :=
  !(findSplitCode p).isSome &&
  match Encodable.decode (α := ℕ × List ℤ) code with
  | none => false
  | some (d, num) =>
    allPrimeFactorsInS inS d && decide (num.length = p.1) && decide (quadEvalHomInt p (d : ℤ) num = 0)

lemma computable_posCheck {inS : ℕ → Bool} (hinS : Computable inS) :
    Computable₂ (posCheck inS) := by
  let Ctx := QuadInput × ℕ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hns := comp_not (Primrec.option_isSome.to_comp.comp (computable_findSplitCode.comp (comp_fst hid)))
  have hdec : Computable (fun q : Ctx => Encodable.decode (α := ℕ × List ℤ) q.2) :=
    Primrec.decode.to_comp.comp (comp_snd hid)
  have hsome : Computable₂ (fun (q : Ctx) (dn : ℕ × List ℤ) =>
      allPrimeFactorsInS inS dn.1 && decide (dn.2.length = q.1.1) &&
      decide (quadEvalHomInt q.1 (dn.1 : ℤ) dn.2 = 0)) := by
    let Inp := Ctx × (ℕ × List ℤ)
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hp := comp_fst (comp_fst hx)
    have hd := comp_fst (comp_snd hx)
    have hnum := comp_snd (comp_snd hx)
    have h1 := (computable_allPrimeFactorsInS hinS).comp hd
    have h2 := comp_eq_nat (Primrec.list_length.to_comp.comp hnum) (comp_fst hp)
    have h3 := comp_eq_int (computable_quadEvalHomInt.comp
      (Computable.pair hp (Computable.pair (primrec_int_ofNat.to_comp.comp hd) hnum))) (Computable.const (0 : ℤ))
    exact (comp_and (comp_and h1 h2) h3).to₂
  have hopt := Computable.option_casesOn hdec (Computable.const false) hsome
  refine (comp_and hns hopt).to₂.of_eq ?_
  rintro ⟨p, code⟩
  unfold posCheck; dsimp only
  cases Encodable.decode (α := ℕ × List ℤ) code <;> rfl

def existsRank1Congr (p : QuadInput) (i₀ : ℕ) (a u₀i₀ s : ℤ) (M₁ : ℕ) : Bool :=
  existsBelow (fun c =>
    let y := decodeVecMod p.1 M₁ c
    intDvdNatBool (a * u₀i₀ + s +
      ((List.range p.1).map (fun k => if k = i₀ then 0 else y[k]?.getD 0 * (a * (-(quadMatNat p i₀ k))))).sum) M₁) (M₁ ^ p.1)

lemma computable_existsRank1Congr :
    Computable (fun q : QuadInput × ℕ × ℤ × ℤ × ℤ × ℕ =>
      existsRank1Congr q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) := by
  let Ctx := QuadInput × ℕ × ℤ × ℤ × ℤ × ℕ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hp := comp_fst hid
  have hi0 := comp_fst (comp_snd hid)
  have ha := comp_fst (comp_snd (comp_snd hid))
  have hu0 := comp_fst (comp_snd (comp_snd (comp_snd hid)))
  have hs := comp_fst (comp_snd (comp_snd (comp_snd (comp_snd hid))))
  have hM1 := comp_snd (comp_snd (comp_snd (comp_snd (comp_snd hid))))
  have hbound := computable_nat_pow.comp hM1 (comp_fst hp)
  have hpred : Computable₂ (fun (q : Ctx) (c : ℕ) =>
      let y := decodeVecMod q.1.1 q.2.2.2.2.2 c
      intDvdNatBool (q.2.2.1 * q.2.2.2.1 + q.2.2.2.2.1 +
        ((List.range q.1.1).map (fun k => if k = q.2.1 then 0 else y[k]?.getD 0 * (q.2.2.1 * (-(quadMatNat q.1 q.2.1 k))))).sum)
        q.2.2.2.2.2) := by
    let Inp := Ctx × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hq := comp_fst hx
    have hc := comp_snd hx
    have hy := computable_decodeVecMod.comp (Computable.pair (comp_fst (hp.comp hq)) (Computable.pair (hM1.comp hq) hc))
    have hterm : Computable₂ (fun (x : Inp) (k : ℕ) =>
        if k = x.1.2.1 then 0 else
          (decodeVecMod x.1.1.1 x.1.2.2.2.2.2 x.2)[k]?.getD 0 * (x.1.2.2.1 * (-(quadMatNat x.1.1 x.1.2.1 k)))) := by
      let Inp2 := Inp × ℕ
      have hz : Computable (fun z : Inp2 => z) := Computable.id
      have hx2 := comp_fst hz
      have hk := comp_snd hz
      have hq2 := comp_fst hx2
      have hyk := computable_list_getD_int.comp (Computable.pair (hy.comp hx2) hk)
      have hm := computable_quadMatNat.comp (Computable.pair (hp.comp hq2) (Computable.pair (hi0.comp hq2) hk))
      have hval := computable_int_mul.comp hyk (computable_int_mul.comp (ha.comp hq2) (computable_int_neg.comp hm))
      exact (Computable.cond (comp_eq_nat hk (hi0.comp hq2)) (Computable.const (0 : ℤ)) hval).to₂.of_eq fun ⟨x, k⟩ => by
        dsimp only; by_cases h : k = x.1.2.1 <;> simp [h]
    have hsum := comp_sumRangeInt hterm (comp_fst (hp.comp hq))
    have htot := computable_int_add.comp (computable_int_add.comp (computable_int_mul.comp (ha.comp hq) (hu0.comp hq)) (hs.comp hq)) hsum
    exact (computable_intDvdNatBool.comp htot (hM1.comp hq)).to₂
  exact (computable_existsBelow hpred).comp hid hbound

def checkRank1NoSol (inS : ℕ → Bool) (p : QuadInput) (i₀ : ℕ) : Bool :=
  let a := quadMatNat p i₀ i₀
  let l0 := quadLinNat p i₀
  let u0 := -l0
  let N := a * u0 * u0 - 2 * (a * a) * quadConstNat p
  let D := a * N
  let s : ℤ := (Nat.sqrt D.natAbs : ℤ)
  let M₁ := nonSPart inS (a * a).natAbs
  decide (i₀ < p.1) && decide (a ≠ 0) &&
  forallBelow (fun k => forallBelow (fun i =>
    decide (a * quadMatNat p i k - quadMatNat p i i₀ * quadMatNat p i₀ k = 0)) p.1) p.1 &&
  forallBelow (fun k => decide (a * quadLinNat p k - l0 * quadMatNat p i₀ k = 0)) p.1 &&
  (decide (s * s ≠ D) || (!existsRank1Congr p i₀ a u0 s M₁ && !existsRank1Congr p i₀ a u0 (-s) M₁))

lemma computable_checkRank1NoSol {inS : ℕ → Bool} (hinS : Computable inS) :
    Computable₂ (checkRank1NoSol inS) := by
  let Ctx := QuadInput × ℕ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hp := comp_fst hid
  have hi0 := comp_snd hid
  have ha := computable_quadMatNat.comp (Computable.pair hp (Computable.pair hi0 hi0))
  have hl0 := computable_quadLinNat.comp hp hi0
  have hu0 := computable_int_neg.comp hl0
  have ha2 := computable_int_mul.comp ha ha
  have hN := computable_int_sub.comp (computable_int_mul.comp (computable_int_mul.comp ha hu0) hu0)
    (computable_int_mul.comp (computable_int_mul.comp (Computable.const (2 : ℤ)) ha2) (computable_quadConstNat.comp hp))
  have hD := computable_int_mul.comp ha hN
  have hs := primrec_int_ofNat.to_comp.comp (Primrec.nat_sqrt.to_comp.comp (computable_int_natAbs.comp hD))
  have hM1 := (computable_nonSPart hinS).comp (computable_int_natAbs.comp ha2)
  have c1 := comp_nat_lt hi0 (comp_fst hp)
  have c2 := comp_ne_int ha (Computable.const (0 : ℤ))
  have c3 : Computable (fun q : Ctx => forallBelow (fun k => forallBelow (fun i =>
      decide (quadMatNat q.1 q.2 q.2 * quadMatNat q.1 i k - quadMatNat q.1 i q.2 * quadMatNat q.1 q.2 k = 0)) q.1.1) q.1.1) := by
    have hinner : Computable₂ (fun (qk : Ctx × ℕ) (i : ℕ) =>
        decide (quadMatNat qk.1.1 qk.1.2 qk.1.2 * quadMatNat qk.1.1 i qk.2 -
          quadMatNat qk.1.1 i qk.1.2 * quadMatNat qk.1.1 qk.1.2 qk.2 = 0)) := by
      let Inp := (Ctx × ℕ) × ℕ
      have hx : Computable (fun x : Inp => x) := Computable.id
      have hq := comp_fst (comp_fst hx)
      have hk := comp_snd (comp_fst hx)
      have hi := comp_snd hx
      have mik := computable_quadMatNat.comp (Computable.pair (hp.comp hq) (Computable.pair hi hk))
      have mii0 := computable_quadMatNat.comp (Computable.pair (hp.comp hq) (Computable.pair hi (hi0.comp hq)))
      have mi0k := computable_quadMatNat.comp (Computable.pair (hp.comp hq) (Computable.pair (hi0.comp hq) hk))
      exact (comp_eq_int (computable_int_sub.comp (computable_int_mul.comp (ha.comp hq) mik)
        (computable_int_mul.comp mii0 mi0k)) (Computable.const (0 : ℤ))).to₂
    have hmid := ((computable_forallBelow hinner).comp Computable.id (comp_fst (hp.comp (comp_fst Computable.id)))).to₂
    exact (computable_forallBelow hmid).comp hid (comp_fst hp)
  have c4 : Computable (fun q : Ctx => forallBelow (fun k =>
      decide (quadMatNat q.1 q.2 q.2 * quadLinNat q.1 k - quadLinNat q.1 q.2 * quadMatNat q.1 q.2 k = 0)) q.1.1) := by
    have hpred : Computable₂ (fun (q : Ctx) (k : ℕ) =>
        decide (quadMatNat q.1 q.2 q.2 * quadLinNat q.1 k - quadLinNat q.1 q.2 * quadMatNat q.1 q.2 k = 0)) := by
      let Inp := Ctx × ℕ
      have hx : Computable (fun x : Inp => x) := Computable.id
      have hq := comp_fst hx
      have hk := comp_snd hx
      have hlk := computable_quadLinNat.comp (hp.comp hq) hk
      have mi0k := computable_quadMatNat.comp (Computable.pair (hp.comp hq) (Computable.pair (hi0.comp hq) hk))
      exact (comp_eq_int (computable_int_sub.comp (computable_int_mul.comp (ha.comp hq) hlk)
        (computable_int_mul.comp (hl0.comp hq) mi0k)) (Computable.const (0 : ℤ))).to₂
    exact (computable_forallBelow hpred).comp hid (comp_fst hp)
  have h1 := comp_ne_int (computable_int_mul.comp hs hs) hD
  have h2 := comp_not (computable_existsRank1Congr.comp
    (Computable.pair hp (Computable.pair hi0 (Computable.pair ha (Computable.pair hu0 (Computable.pair hs hM1))))))
  have h3 := comp_not (computable_existsRank1Congr.comp
    (Computable.pair hp (Computable.pair hi0 (Computable.pair ha (Computable.pair hu0 (Computable.pair (computable_int_neg.comp hs) hM1))))))
  exact (comp_and (comp_and (comp_and (comp_and c1 c2) c3) c4) (comp_or h1 (comp_and h2 h3))).to₂.of_eq fun _ => rfl

def existsAnisoCongr (p : QuadInput) (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ)) (MΔ : ℕ) : Bool :=
  existsBelow (fun c =>
    let y := decodeVecMod p.1 MΔ c
    forallBelow (fun a =>
      let ia := I_list[a]?.getD 0
      intDvdNatBool (certCenterVec p I_list adj ia +
        ((List.range p.1).map (fun k => if I_list.contains k then 0 else y[k]?.getD 0 * certKerVec p I_list Δ adj k ia)).sum)
        MΔ) I_list.length) (MΔ ^ p.1)

lemma computable_existsAnisoCongr :
    Computable (fun q : (QuadInput × List ℕ × ℤ × List (List ℤ)) × ℕ =>
      existsAnisoCongr q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) := by
  let Ctx := (QuadInput × List ℕ × ℤ × List (List ℤ)) × ℕ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hC := comp_fst hid
  have hp := comp_fst hC
  have hI := comp_fst (comp_snd hC)
  have hadj := comp_snd (comp_snd (comp_snd hC))
  have hM := comp_snd hid
  have hbound := computable_nat_pow.comp hM (comp_fst hp)
  have hpred : Computable₂ (fun (q : Ctx) (c : ℕ) =>
      let y := decodeVecMod q.1.1.1 q.2 c
      forallBelow (fun a =>
        let ia := q.1.2.1[a]?.getD 0
        intDvdNatBool (certCenterVec q.1.1 q.1.2.1 q.1.2.2.2 ia +
          ((List.range q.1.1.1).map (fun k => if q.1.2.1.contains k then 0 else y[k]?.getD 0 * certKerVec q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 k ia)).sum)
          q.2) q.1.2.1.length) := by
    let Inp := Ctx × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hq := comp_fst hx
    have hc := comp_snd hx
    have hy := computable_decodeVecMod.comp (Computable.pair (comp_fst (hp.comp hq)) (Computable.pair (hM.comp hq) hc))
    have hfor : Computable₂ (fun (x : Inp) (a : ℕ) =>
        let ia := x.1.1.2.1[a]?.getD 0
        intDvdNatBool (certCenterVec x.1.1.1 x.1.1.2.1 x.1.1.2.2.2 ia +
          ((List.range x.1.1.1.1).map (fun k => if x.1.1.2.1.contains k then 0 else
            (decodeVecMod x.1.1.1.1 x.1.2 x.2)[k]?.getD 0 * certKerVec x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2 k ia)).sum)
          x.1.2) := by
      let Inp2 := Inp × ℕ
      have hz : Computable (fun z : Inp2 => z) := Computable.id
      have hx2 := comp_fst hz
      have ha := comp_snd hz
      have hq2 := comp_fst hx2
      have hia := computable_list_getD_nat.comp (Computable.pair (hI.comp hq2) ha)
      have hu0 := computable_certCenterVec.comp
        (Computable.pair (Computable.pair (hp.comp hq2) (Computable.pair (hI.comp hq2) (hadj.comp hq2))) hia)
      have hterm : Computable₂ (fun (z : Inp2) (k : ℕ) =>
          if z.1.1.1.2.1.contains k then 0 else
            (decodeVecMod z.1.1.1.1.1 z.1.1.2 z.1.2)[k]?.getD 0 *
            certKerVec z.1.1.1.1 z.1.1.1.2.1 z.1.1.1.2.2.1 z.1.1.1.2.2.2 k (z.1.1.1.2.1[z.2]?.getD 0)) := by
        let Inp3 := Inp2 × ℕ
        have hw : Computable (fun w : Inp3 => w) := Computable.id
        have hz3 := comp_fst hw
        have hk := comp_snd hw
        have hx3 := comp_fst hz3
        have hq3 := comp_fst hx3
        have hyk := computable_list_getD_int.comp (Computable.pair (hy.comp hx3) hk)
        have hkv := computable_certKerVec.comp (Computable.pair (hC.comp hq3) (Computable.pair hk (hia.comp hz3)))
        have hval := computable_int_mul.comp hyk hkv
        exact (Computable.cond (computable_list_contains_nat.comp (hI.comp hq3) hk) (Computable.const (0 : ℤ)) hval).to₂.of_eq fun ⟨z, k⟩ => by
          dsimp only; cases z.1.1.1.2.1.contains k <;> rfl
      have hsum := comp_sumRangeInt hterm (comp_fst (hp.comp hq2))
      exact (computable_intDvdNatBool.comp (computable_int_add.comp hu0 hsum) (hM.comp hq2)).to₂
    exact ((computable_forallBelow hfor).comp hx (Primrec.list_length.to_comp.comp (hI.comp hq))).to₂
  exact (computable_existsBelow hpred).comp hid hbound

def negCheck (inS : ℕ → Bool) (p : QuadInput) (code : ℕ) : Bool :=
  let tag := code.unpair.1
  let payload := code.unpair.2
  if tag = 0 then (findSplitCode p).isSome
  else if tag = 1 then allPrimeFactorsNotInS inS payload && !(existsModSol p payload)
  else if tag = 2 then
    forallBelow (fun i => forallBelow (fun j => decide (quadMatNat p i j = 0)) p.1) p.1 &&
    forallBelow (fun i => decide (quadLinNat p i = 0)) p.1 &&
    decide (quadConstNat p ≠ 0)
  else if tag = 3 then checkRank1NoSol inS p payload
  else if tag = 4 then
    match Encodable.decode (α := List ℕ × ℤ × List (List ℤ)) payload with
    | none => false
    | some (I_list, Δ, adj) =>
      certValidBool p I_list Δ adj && decide (certN p I_list Δ adj ≠ 0) &&
      noSmallZeroAug p I_list (certN p I_list Δ adj)
  else
    match Encodable.decode (α := List ℕ × ℤ × List (List ℤ)) payload with
    | none => false
    | some (I_list, Δ, adj) =>
      certValidBool p I_list Δ adj && decide (certN p I_list Δ adj = 0) &&
      noSmallZeroMinor p I_list && !existsAnisoCongr p I_list Δ adj (nonSPart inS Δ.natAbs)

lemma computable_negCheck {inS : ℕ → Bool} (hinS : Computable inS) :
    Computable₂ (negCheck inS) := by
  let Ctx := QuadInput × ℕ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hp := comp_fst hid
  have hunp := Primrec.unpair.to_comp.comp (comp_snd hid)
  have htag := comp_fst hunp
  have hpay := comp_snd hunp
  have b0 := Primrec.option_isSome.to_comp.comp (computable_findSplitCode.comp hp)
  have b1 := comp_and ((computable_allPrimeFactorsNotInS hinS).comp hpay) (comp_not (computable_existsModSol.comp hp hpay))
  have b2 : Computable (fun q : Ctx =>
      forallBelow (fun i => forallBelow (fun j => decide (quadMatNat q.1 i j = 0)) q.1.1) q.1.1 &&
      forallBelow (fun i => decide (quadLinNat q.1 i = 0)) q.1.1 &&
      decide (quadConstNat q.1 ≠ 0)) := by
    have hm_in : Computable₂ (fun (qi : Ctx × ℕ) (j : ℕ) => decide (quadMatNat qi.1.1 qi.2 j = 0)) :=
      (comp_eq_int (computable_quadMatNat.comp (Computable.pair (hp.comp (comp_fst (comp_fst Computable.id)))
        (Computable.pair (comp_snd (comp_fst Computable.id)) (comp_snd Computable.id)))) (Computable.const (0 : ℤ))).to₂
    have hm_mid := ((computable_forallBelow hm_in).comp Computable.id (comp_fst (hp.comp (comp_fst Computable.id)))).to₂
    have hm := (computable_forallBelow hm_mid).comp hid (comp_fst hp)
    have hl_in : Computable₂ (fun (q : Ctx) (i : ℕ) => decide (quadLinNat q.1 i = 0)) :=
      (comp_eq_int (computable_quadLinNat.comp (hp.comp (comp_fst Computable.id)) (comp_snd Computable.id)) (Computable.const (0 : ℤ))).to₂
    have hl := (computable_forallBelow hl_in).comp hid (comp_fst hp)
    have hc := comp_ne_int (computable_quadConstNat.comp hp) (Computable.const (0 : ℤ))
    exact comp_and (comp_and hm hl) hc
  have b3 := (computable_checkRank1NoSol hinS).comp hp hpay
  have hdec : Computable (fun q : Ctx => Encodable.decode (α := List ℕ × ℤ × List (List ℤ)) q.2.unpair.2) :=
    Primrec.decode.to_comp.comp hpay
  have b4 : Computable (fun q : Ctx =>
      match Encodable.decode (α := List ℕ × ℤ × List (List ℤ)) q.2.unpair.2 with
      | none => false
      | some (I_list, Δ, adj) =>
        certValidBool q.1 I_list Δ adj && decide (certN q.1 I_list Δ adj ≠ 0) &&
        noSmallZeroAug q.1 I_list (certN q.1 I_list Δ adj)) := by
    have hsome : Computable₂ (fun (q : Ctx) (d : List ℕ × ℤ × List (List ℤ)) =>
        certValidBool q.1 d.1 d.2.1 d.2.2 && decide (certN q.1 d.1 d.2.1 d.2.2 ≠ 0) &&
        noSmallZeroAug q.1 d.1 (certN q.1 d.1 d.2.1 d.2.2)) := by
      let Inp := Ctx × (List ℕ × ℤ × List (List ℤ))
      have hx : Computable (fun x : Inp => x) := Computable.id
      have hC := Computable.pair (hp.comp (comp_fst hx)) (comp_snd hx)
      have hNc := computable_certN.comp hC
      have h1 := computable_certValidBool.comp hC
      have h2 := comp_ne_int hNc (Computable.const (0 : ℤ))
      have h3 := computable_noSmallZeroAug.comp (Computable.pair (hp.comp (comp_fst hx)) (Computable.pair (comp_fst (comp_snd hx)) hNc))
      exact (comp_and (comp_and h1 h2) h3).to₂
    refine (Computable.option_casesOn hdec (Computable.const false) hsome).of_eq ?_
    intro q; dsimp only; cases Encodable.decode (α := List ℕ × ℤ × List (List ℤ)) q.2.unpair.2 <;> rfl
  have b5 : Computable (fun q : Ctx =>
      match Encodable.decode (α := List ℕ × ℤ × List (List ℤ)) q.2.unpair.2 with
      | none => false
      | some (I_list, Δ, adj) =>
        certValidBool q.1 I_list Δ adj && decide (certN q.1 I_list Δ adj = 0) &&
        noSmallZeroMinor q.1 I_list && !existsAnisoCongr q.1 I_list Δ adj (nonSPart inS Δ.natAbs)) := by
    have hsome : Computable₂ (fun (q : Ctx) (d : List ℕ × ℤ × List (List ℤ)) =>
        certValidBool q.1 d.1 d.2.1 d.2.2 && decide (certN q.1 d.1 d.2.1 d.2.2 = 0) &&
        noSmallZeroMinor q.1 d.1 && !existsAnisoCongr q.1 d.1 d.2.1 d.2.2 (nonSPart inS d.2.1.natAbs)) := by
      let Inp := Ctx × (List ℕ × ℤ × List (List ℤ))
      have hx : Computable (fun x : Inp => x) := Computable.id
      have hC := Computable.pair (hp.comp (comp_fst hx)) (comp_snd hx)
      have hNc := computable_certN.comp hC
      have h1 := computable_certValidBool.comp hC
      have h2 := comp_eq_int hNc (Computable.const (0 : ℤ))
      have h3 := computable_noSmallZeroMinor.comp (hp.comp (comp_fst hx)) (comp_fst (comp_snd hx))
      have hMΔ := (computable_nonSPart hinS).comp (computable_int_natAbs.comp (comp_fst (comp_snd (comp_snd hx))))
      have h4 := comp_not (computable_existsAnisoCongr.comp (Computable.pair hC hMΔ))
      exact (comp_and (comp_and (comp_and h1 h2) h3) h4).to₂
    refine (Computable.option_casesOn hdec (Computable.const false) hsome).of_eq ?_
    intro q; dsimp only; cases Encodable.decode (α := List ℕ × ℤ × List (List ℤ)) q.2.unpair.2 <;> rfl
  have c4 := Computable.cond (comp_eq_nat htag (Computable.const 4)) b4 b5
  have c3 := Computable.cond (comp_eq_nat htag (Computable.const 3)) b3 c4
  have c2 := Computable.cond (comp_eq_nat htag (Computable.const 2)) b2 c3
  have c1 := Computable.cond (comp_eq_nat htag (Computable.const 1)) b1 c2
  have c0 := Computable.cond (comp_eq_nat htag (Computable.const 0)) b0 c1
  refine c0.to₂.of_eq ?_
  rintro ⟨p, code⟩
  unfold negCheck; dsimp only
  by_cases h0 : code.unpair.1 = 0
  · simp [h0]
  · by_cases h1 : code.unpair.1 = 1
    · simp [h0, h1]
    · by_cases h2 : code.unpair.1 = 2
      · simp [h0, h1, h2]
      · by_cases h3 : code.unpair.1 = 3
        · simp [h0, h1, h2, h3]
        · by_cases h4 : code.unpair.1 = 4 <;> simp [h0, h1, h2, h3, h4]

end PosAndNegCheckers

end PrimeQuadraticDecision
