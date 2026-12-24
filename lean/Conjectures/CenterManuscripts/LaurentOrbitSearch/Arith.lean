import Mathlib
import Conjectures.CenterManuscripts.FieldSystemVerification
import Conjectures.CenterManuscripts.FieldPowerInverse
import Conjectures.CenterManuscripts.FieldIntegralDecision
import Conjectures.CenterManuscripts.SubringNormalizationTest
import Conjectures.CenterManuscripts.IntegralAffineParameters

/-!
# Arithmetic, Laurent normalization, root-of-unity tests, and `O a s` membership
for `L-center-manuscripts-laurent-orbit-search`.
-/

namespace LaurentOrbit

open FieldSysCommon Computable
open scoped Classical

abbrev B := List A

def negA (v : A) : A := v.map (fun q => (-1 : ℚ) * q)
def subA (u v : A) : A := addA u (negA v)

lemma negAC : Computable negA :=
  scaleVecC.comp (const (-1 : ℚ)) Computable.id

lemma subAC : Computable₂ subA :=
  (addAC.comp fst (negAC.comp snd)).to₂

lemma val_negA {K : Type} [Field K] [NumberField K] (a : K) (v : A) :
    val a (negA v) = -val a v := by
  change Polynomial.aeval a (pol (v.map ((-1 : ℚ) * ·))) = -Polynomial.aeval a (pol v)
  rw [pol_scale, map_mul]; simp

lemma val_subA {K : Type} [Field K] [NumberField K] (a : K) (u v : A) :
    val a (subA u v) = val a u - val a v := by
  rw [subA, val_addA, val_negA, sub_eq_add_neg]

def numA (m : ℕ) : A := AffineParameter.num m

lemma numAC : Computable numA := AffineParameter.numC

lemma val_numA {K : Type} [Field K] [NumberField K] (a : K) (m : ℕ) :
    val a (numA m) = (m : K) := AffineParameter.vn a m

def sigmaEval (t x : A) : A :=
  x.foldr (fun q r => addA [q] (mulA t r)) []

lemma sigmaEvalC : Computable₂ sigmaEval := by
  refine foldC snd (const ([] : A)) (b := fun (tx : A × A) (qr : ℚ × A) =>
    addA [qr.1] (mulA tx.1 qr.2)) ?_
  have h1 : Computable (fun z : (A × A) × (ℚ × A) => [z.2.1]) :=
    list_cons.comp (fst.comp snd) (const [])
  have h2 : Computable (fun z : (A × A) × (ℚ × A) => mulA z.1.1 z.2.2) :=
    mulAC.comp (fst.comp fst) (snd.comp snd)
  exact (addAC.comp h1 h2).to₂

lemma val_sigmaEval {K : Type} [Field K] [NumberField K] (a : K) (σ : K ≃ₐ[ℚ] K) {t : A}
    (ht : val a t = σ a) (x : A) :
    val a (sigmaEval t x) = σ (val a x) := by
  induction x with
  | nil => simp [sigmaEval, val, pol]
  | cons q xs ih =>
    rw [sigmaEval, List.foldr_cons, val_addA, val_mulA, ht]
    change val a [q] + σ a * val a (sigmaEval t xs) = σ (val a (q :: xs))
    rw [ih, show val a [q] = algebraMap ℚ K q by simp [val, pol], val_cons, map_add, map_mul, AlgEquiv.commutes]
    ring

/-! ## Laurent polynomial grouping and evaluation -/

noncomputable def evL {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) : K :=
  (p.map (fun t => val a t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum

def coeffZ (p : P) (k : ℤ) : A :=
  p.foldr (fun t r => if (t.2.1 : ℤ) - (t.2.2 : ℤ) = k then addA t.1 r else r) []

lemma coeffZC : Computable₂ coeffZ := by
  let T := A × ℕ × ℕ
  have hdiff : Primrec (fun z : (P × ℤ) × (T × A) => (z.2.1.2.1 : ℤ) - (z.2.1.2.2 : ℤ)) :=
    primrec_int_add.comp (primrec_int_ofNat.comp (Primrec.fst.comp (Primrec.snd.comp
      (Primrec.fst.comp Primrec.snd))))
      (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.fst.comp Primrec.snd)))))
  have htest : PrimrecRel (fun (pk : P × ℤ) (b : T × A) =>
      (b.1.2.1 : ℤ) - (b.1.2.2 : ℤ) = pk.2) :=
    Primrec.eq.comp hdiff (Primrec.snd.comp Primrec.fst)
  refine foldC fst (const ([] : A)) (b := fun (pk : P × ℤ) (b : T × A) =>
    if (b.1.2.1 : ℤ) - (b.1.2.2 : ℤ) = pk.2 then addA b.1.1 b.2 else b.2) ?_
  apply (Computable.cond htest.decide.to_comp
    (addAC.comp (fst.comp (fst.comp snd)) (snd.comp snd)) (snd.comp snd)).of_eq
  rintro ⟨pk, b⟩
  by_cases h : (b.1.2.1 : ℤ) - (b.1.2.2 : ℤ) = pk.2 <;> simp [h]

def maxExp (p : P) : ℕ :=
  p.foldr (fun t m => max (max t.2.1 t.2.2) m) 0

lemma maxExpC : Computable maxExp :=
  foldC Computable.id (const 0)
    (b := fun (_ : P) (tm : (A × ℕ × ℕ) × ℕ) => max (max tm.1.2.1 tm.1.2.2) tm.2)
    (Primrec.nat_max.to_comp.comp
      (Primrec.nat_max.to_comp.comp (fst.comp (snd.comp (fst.comp snd)))
        (snd.comp (snd.comp (fst.comp snd))))
      (snd.comp snd)).to₂

def expList (m : ℕ) : List ℤ :=
  (List.range (2 * m + 1)).map (fun i : ℕ => (i : ℤ) - (m : ℤ))

lemma expListC : Computable expList := by
  have hr : Computable (fun m : ℕ => List.range (2 * m + 1)) :=
    Primrec.list_range.to_comp.comp
      (Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp (const 2) Computable.id))
  have hg : Computable₂ (fun (m : ℕ) (i : ℕ) => (i : ℤ) - (m : ℤ)) :=
    (primrec_int_add.comp (primrec_int_ofNat.comp Primrec.snd)
      (primrec_int_neg.comp (primrec_int_ofNat.comp Primrec.fst))).to_comp.to₂
  exact mapC hr hg

lemma expList_nodup (m : ℕ) : (expList m).Nodup := by
  unfold expList
  apply List.Nodup.map _ List.nodup_range
  intro i j h
  dsimp only at h
  omega

lemma mem_expList_of_le {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    (i : ℤ) - (j : ℤ) ∈ expList m := by
  unfold expList
  rw [List.mem_map]
  refine ⟨i + m - j, List.mem_range.mpr (by omega), ?_⟩
  omega

lemma le_maxExp {p : P} {t : A × ℕ × ℕ} (ht : t ∈ p) :
    t.2.1 ≤ maxExp p ∧ t.2.2 ≤ maxExp p := by
  induction p with
  | nil => simp at ht
  | cons u p ih =>
    change t.2.1 ≤ max (max u.2.1 u.2.2) (maxExp p) ∧
      t.2.2 ≤ max (max u.2.1 u.2.2) (maxExp p)
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
        le_trans (le_max_right _ _) (le_max_left _ _)⟩
    · exact ⟨le_trans (ih ht).1 (le_max_right _ _),
        le_trans (ih ht).2 (le_max_right _ _)⟩

def groupLaurent (l : A) (p : P) : List (ℤ × A) :=
  (expList (maxExp p)).foldr
    (fun k r => let c := coeffZ p k; if isZeroA l c then r else (k, c) :: r) []

lemma groupLaurentC : Computable₂ groupLaurent := by
  have hl : Computable (fun lp : A × P => expList (maxExp lp.2)) :=
    expListC.comp (maxExpC.comp snd)
  have hc : Computable (fun z : (A × P) × (ℤ × List (ℤ × A)) => coeffZ z.1.2 z.2.1) :=
    coeffZC.comp (snd.comp fst) (fst.comp snd)
  have hz : Computable (fun z : (A × P) × (ℤ × List (ℤ × A)) => isZeroA z.1.1 (coeffZ z.1.2 z.2.1)) :=
    isZeroAC.comp (fst.comp fst) hc
  have hcons : Computable (fun z : (A × P) × (ℤ × List (ℤ × A)) =>
      (z.2.1, coeffZ z.1.2 z.2.1) :: z.2.2) :=
    list_cons.comp ((fst.comp snd).pair hc) (snd.comp snd)
  refine foldC hl (const ([] : List (ℤ × A)))
    (b := fun (lp : A × P) (kr : ℤ × List (ℤ × A)) =>
      let c := coeffZ lp.2 kr.1; if isZeroA lp.1 c then kr.2 else (kr.1, c) :: kr.2) ?_
  apply (Computable.cond hz (snd.comp snd) hcons).of_eq
  rintro ⟨⟨l, p⟩, ⟨k, r⟩⟩
  cases h : isZeroA l (coeffZ p k) <;> simp [h]

lemma groupLaurent_mem {K : Type} [Field K] [NumberField K] {a : K} {l : A} (hmin : minpoly ℚ a = pol l)
    (p : P) (k : ℤ) (c : A) (h : (k, c) ∈ groupLaurent l p) :
    c = coeffZ p k ∧ val a c ≠ 0 ∧ k ∈ expList (maxExp p) := by
  have aux (L : List ℤ) :
      (k, c) ∈ L.foldr (fun k' r => if isZeroA l (coeffZ p k') then r else (k', coeffZ p k') :: r) [] →
      c = coeffZ p k ∧ val a c ≠ 0 ∧ k ∈ L := by
    induction L with
    | nil => simp
    | cons k' L ih =>
      simp only [List.foldr_cons]
      split_ifs with hz
      · intro hm
        obtain ⟨h1, h2, h3⟩ := ih hm
        exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          refine ⟨rfl, ?_, List.mem_cons_self ..⟩
          intro h0
          exact hz ((isZeroA_iff a hmin _).mpr h0)
        · obtain ⟨h1, h2, h3⟩ := ih hm
          exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
  exact aux (expList (maxExp p)) h

lemma mem_groupLaurent_iff {K : Type} [Field K] [NumberField K] {a : K} {l : A} (hmin : minpoly ℚ a = pol l)
    (p : P) (k : ℤ) (hk : k ∈ expList (maxExp p)) :
    (k, coeffZ p k) ∈ groupLaurent l p ↔ val a (coeffZ p k) ≠ 0 := by
  have aux (L : List ℤ) (hkL : k ∈ L) :
      (k, coeffZ p k) ∈ L.foldr (fun k' r => if isZeroA l (coeffZ p k') then r else (k', coeffZ p k') :: r) [] ↔
      val a (coeffZ p k) ≠ 0 := by
    induction L with
    | nil => simp at hkL
    | cons k' L ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hkL with rfl | hm
      · split_ifs with hz
        · constructor
          · intro hmem
            have haux : ∀ M : List ℤ, (k, coeffZ p k) ∈ M.foldr
                (fun k' r => if isZeroA l (coeffZ p k') then r else (k', coeffZ p k') :: r) [] →
                val a (coeffZ p k) ≠ 0 := by
              intro M
              induction M with
              | nil => simp
              | cons u M ihM =>
                simp only [List.foldr_cons]
                split_ifs with hu
                · exact ihM
                · intro hM
                  rcases List.mem_cons.mp hM with heq | hM
                  · obtain ⟨rfl, _⟩ := Prod.mk.inj heq
                    exact fun h0 => hu ((isZeroA_iff a hmin _).mpr h0)
                  · exact ihM hM
            exact haux L hmem
          · intro hnz
            exfalso
            exact hnz ((isZeroA_iff a hmin _).mp hz)
        · exact ⟨fun _ h0 => hz ((isZeroA_iff a hmin _).mpr h0),
            fun _ => List.mem_cons_self ..⟩
      · split_ifs with hz
        · exact ih hm
        · rw [List.mem_cons, ih hm]
          constructor
          · rintro (heq | h)
            · obtain ⟨rfl, _⟩ := Prod.mk.inj heq
              exact fun h0 => hz ((isZeroA_iff a hmin _).mpr h0)
            · exact h
          · exact Or.inr
  exact aux (expList (maxExp p)) hk

lemma evL_eq_sum_groupLaurent {K : Type} [Field K] [NumberField K] {a : K} {l : A} (hmin : minpoly ℚ a = pol l)
    (p : P) {x : K} (hx : x ≠ 0) :
    evL a (x, x⁻¹) p = ((groupLaurent l p).map (fun t => val a t.2 * x ^ t.1)).sum := by
  have h1 : ((groupLaurent l p).map (fun t => val a t.2 * x ^ t.1)).sum =
      ((expList (maxExp p)).map (fun k => val a (coeffZ p k) * x ^ k)).sum := by
    have aux (L : List ℤ) :
        ((L.foldr (fun k r => if isZeroA l (coeffZ p k) then r else (k, coeffZ p k) :: r) []).map
          (fun t => val a t.2 * x ^ t.1)).sum =
        (L.map (fun k => val a (coeffZ p k) * x ^ k)).sum := by
      induction L with
      | nil => simp
      | cons k L ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        split_ifs with hz
        · rw [ih, (isZeroA_iff a hmin _).mp hz, zero_mul, zero_add]
        · simp [ih]
    exact aux (expList (maxExp p))
  rw [h1]
  have h2 (L : List ℤ) (hnd : L.Nodup) (q : P)
      (hcov : ∀ t ∈ q, (t.2.1 : ℤ) - (t.2.2 : ℤ) ∈ L) :
      evL a (x, x⁻¹) q = (L.map (fun k => val a (coeffZ q k) * x ^ k)).sum := by
    induction q with
    | nil =>
      simp only [evL, List.map_nil, List.sum_nil]
      symm
      apply List.sum_eq_zero
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨k, _, rfl⟩ := hy
      simp [coeffZ, val, pol]
    | cons t q ih =>
      have hcov' : ∀ u ∈ q, (u.2.1 : ℤ) - (u.2.2 : ℤ) ∈ L :=
        fun u hu => hcov u (List.mem_cons_of_mem _ hu)
      have htL : (t.2.1 : ℤ) - (t.2.2 : ℤ) ∈ L := hcov t (List.mem_cons_self ..)
      have hterm : val a t.1 * x ^ t.2.1 * x⁻¹ ^ t.2.2 =
          val a t.1 * x ^ ((t.2.1 : ℤ) - (t.2.2 : ℤ)) := by
        rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv, mul_assoc]
      have hstep : ∀ k : ℤ, val a (coeffZ (t :: q) k) * x ^ k =
          (if (t.2.1 : ℤ) - (t.2.2 : ℤ) = k then val a t.1 * x ^ k else 0) +
          val a (coeffZ q k) * x ^ k := by
        intro k
        unfold coeffZ
        rw [List.foldr_cons]
        split_ifs with he
        · rw [val_addA, add_mul]
        · rw [zero_add]
      have hsplit : (L.map (fun k => val a (coeffZ (t :: q) k) * x ^ k)).sum =
          (L.map (fun k => if (t.2.1 : ℤ) - (t.2.2 : ℤ) = k then val a t.1 * x ^ k else 0)).sum +
          (L.map (fun k => val a (coeffZ q k) * x ^ k)).sum := by
        clear hcov hcov' htL ih hnd
        induction L with
        | nil => simp
        | cons k L ihL =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            hstep k, ihL]
          ring
      have hsingle : ∀ (M : List ℤ) (k₀ : ℤ) (v : K), M.Nodup → k₀ ∈ M →
          (M.map (fun k => if k₀ = k then v else 0)).sum = v := by
        intro M k₀ v
        induction M with
        | nil => intro _ hm; simp at hm
        | cons u M ihM =>
          intro hndM hmM
          rw [List.nodup_cons] at hndM
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmM with rfl | hmM'
          · rw [if_pos rfl]
            have h0 : (M.map (fun k => if k₀ = k then v else 0)).sum = 0 := by
              apply List.sum_eq_zero
              intro y hy
              rw [List.mem_map] at hy
              obtain ⟨k, hkM, rfl⟩ := hy
              rw [if_neg (fun he => hndM.1 (by rwa [he]))]
            rw [h0, add_zero]
          · rw [if_neg (fun he => hndM.1 (by rwa [← he])), zero_add]
            exact ihM hndM.2 hmM'
      have hsingle' : (L.map (fun k => if (t.2.1 : ℤ) - (t.2.2 : ℤ) = k then val a t.1 * x ^ k else 0)).sum =
          val a t.1 * x ^ ((t.2.1 : ℤ) - (t.2.2 : ℤ)) := by
        have hcongr : L.map (fun k => if (t.2.1 : ℤ) - (t.2.2 : ℤ) = k then val a t.1 * x ^ k else 0) =
            L.map (fun k => if (t.2.1 : ℤ) - (t.2.2 : ℤ) = k then val a t.1 * x ^ ((t.2.1 : ℤ) - (t.2.2 : ℤ)) else 0) := by
          apply List.map_congr_left
          intro k _
          split_ifs with he
          · rw [he]
          · rfl
        rw [hcongr]
        exact hsingle L _ _ hnd htL
      change val a t.1 * x ^ t.2.1 * x⁻¹ ^ t.2.2 + evL a (x, x⁻¹) q = _
      rw [hterm, ih hcov', hsplit, hsingle']
  exact h2 (expList (maxExp p)) (expList_nodup _) p
    (fun t ht => mem_expList_of_le (le_maxExp ht).1 (le_maxExp ht).2)

def hasPosP (l : A) (p : P) : Bool :=
  (groupLaurent l p).any (fun t => decide (0 < t.1))

def hasNegP (l : A) (p : P) : Bool :=
  (groupLaurent l p).any (fun t => decide (t.1 < 0))

def hasPos (l : A) (F : List P) : Bool := F.any (hasPosP l)
def hasNeg (l : A) (F : List P) : Bool := F.any (hasNegP l)

lemma hasPosC : Computable₂ hasPos := by
  have hgt : PrimrecRel (fun (_ : A × P) (t : ℤ × A) => (0 : ℤ) < t.1) := by
    have hneg : PrimrecPred (fun z : ℤ => Encodable.encode z % 2 = 1) := primrec_int_isNeg
    have hnz : PrimrecPred (fun z : ℤ => z ≠ 0) :=
      (Primrec.eq.comp Primrec.id (Primrec.const (0 : ℤ))).not
    have hpos : PrimrecPred (fun z : ℤ => (0 : ℤ) < z) := by
      refine (hneg.not.and hnz).of_eq ?_
      intro z
      cases z with
      | ofNat n =>
        change (¬ Encodable.encode (Int.ofNat n) % 2 = 1 ∧ (n : ℤ) ≠ 0) ↔ (0 : ℤ) < (n : ℤ)
        rw [int_encode_ofNat]
        omega
      | negSucc n =>
        change (¬ Encodable.encode (Int.negSucc n) % 2 = 1 ∧ Int.negSucc n ≠ 0) ↔ (0 : ℤ) < Int.negSucc n
        rw [int_encode_negSucc]
        omega
    exact hpos.comp (Primrec.fst.comp Primrec.snd)
  have hp : Computable₂ hasPosP := anyC groupLaurentC hgt.decide.to_comp
  exact anyC snd (hp.comp (fst.comp fst) snd).to₂

lemma hasNegC : Computable₂ hasNeg := by
  have hlt : PrimrecRel (fun (_ : A × P) (t : ℤ × A) => t.1 < (0 : ℤ)) := by
    have hneg : PrimrecPred (fun z : ℤ => z < (0 : ℤ)) := by
      refine primrec_int_isNeg.of_eq ?_
      intro z
      cases z with
      | ofNat n =>
        change Encodable.encode (Int.ofNat n) % 2 = 1 ↔ (n : ℤ) < 0
        rw [int_encode_ofNat]
        omega
      | negSucc n =>
        change Encodable.encode (Int.negSucc n) % 2 = 1 ↔ Int.negSucc n < 0
        rw [int_encode_negSucc]
        omega
    exact hneg.comp (Primrec.fst.comp Primrec.snd)
  have hp : Computable₂ hasNegP := anyC groupLaurentC hlt.decide.to_comp
  exact anyC snd (hp.comp (fst.comp fst) snd).to₂

def swapP (p : P) : P := p.map (fun t => (t.1, t.2.2, t.2.1))
def swapF (F : List P) : List P := F.map swapP

lemma swapPC : Computable swapP :=
  mapC Computable.id
    ((fst.comp snd).pair ((snd.comp (snd.comp snd)).pair (fst.comp (snd.comp snd)))).to₂

lemma swapFC : Computable swapF := mapC Computable.id (swapPC.comp snd).to₂

lemma evL_swapP {K : Type} [Field K] [NumberField K] (a : K) (x y : K) (p : P) :
    evL a (x, y) (swapP p) = evL a (y, x) p := by
  unfold evL swapP
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply]
  ring

lemma coeffZ_swapP (p : P) (k : ℤ) : coeffZ (swapP p) k = coeffZ p (-k) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    unfold swapP coeffZ
    simp only [List.map_cons, List.foldr_cons]
    have he : ((t.2.2 : ℤ) - (t.2.1 : ℤ) = k) ↔ ((t.2.1 : ℤ) - (t.2.2 : ℤ) = -k) := by omega
    by_cases h : (t.2.2 : ℤ) - (t.2.1 : ℤ) = k
    · rw [if_pos h, if_pos (he.mp h)]
      exact congrArg (addA t.1) ih
    · rw [if_neg h, if_neg (mt he.mpr h)]
      exact ih

lemma maxExp_swapP (p : P) : maxExp (swapP p) = maxExp p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    unfold swapP maxExp
    simp only [List.map_cons, List.foldr_cons]
    change max (max t.2.2 t.2.1) (maxExp (swapP p)) = max (max t.2.1 t.2.2) (maxExp p)
    rw [ih, max_comm t.2.2 t.2.1]

lemma hasPos_swapF {K : Type} [Field K] [NumberField K] {a : K} {l : A} (hmin : minpoly ℚ a = pol l) (F : List P) :
    hasPos l (swapF F) = hasNeg l F := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasPos, hasNeg, swapF, List.any_eq_true, List.mem_map, hasPosP, hasNegP, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, ⟨k, c⟩, hmem, hk⟩
    obtain ⟨rfl, hnz, hkE⟩ := groupLaurent_mem hmin (swapP p) k c hmem
    refine ⟨p, hp, (-k, coeffZ p (-k)), ?_, by omega⟩
    rw [mem_groupLaurent_iff hmin]
    · rwa [← coeffZ_swapP]
    · rw [maxExp_swapP] at hkE
      unfold expList at hkE ⊢
      rw [List.mem_map] at hkE ⊢
      obtain ⟨i, hi, hik⟩ := hkE
      rw [List.mem_range] at hi
      exact ⟨2 * maxExp p - i, List.mem_range.mpr (by omega), by omega⟩
  · rintro ⟨p, hp, ⟨k, c⟩, hmem, hk⟩
    obtain ⟨rfl, hnz, hkE⟩ := groupLaurent_mem hmin p k c hmem
    refine ⟨swapP p, ⟨p, hp, rfl⟩, (-k, coeffZ (swapP p) (-k)), ?_, by omega⟩
    rw [mem_groupLaurent_iff hmin]
    · rwa [coeffZ_swapP, neg_neg]
    · rw [maxExp_swapP]
      unfold expList at hkE ⊢
      rw [List.mem_map] at hkE ⊢
      obtain ⟨i, hi, hik⟩ := hkE
      rw [List.mem_range] at hi
      exact ⟨2 * maxExp p - i, List.mem_range.mpr (by omega), by omega⟩

lemma hasNeg_swapF {K : Type} [Field K] [NumberField K] {a : K} {l : A} (hmin : minpoly ℚ a = pol l) (F : List P) :
    hasNeg l (swapF F) = hasPos l F := by
  have hinv : swapF (swapF F) = F := by
    unfold swapF swapP
    rw [List.map_map]
    conv_rhs => rw [← List.map_id F]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, List.map_map, id_eq]
    conv_rhs => rw [← List.map_id p]
    apply List.map_congr_left
    rintro ⟨c, i, j⟩ _
    rfl
  rw [← hasPos_swapF hmin (swapF F), hinv]

/-! ## Root-of-unity decision and exact order -/

lemma odd_le_totient_sq : ∀ m : ℕ, Odd m → m ≤ (Nat.totient m) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hm1 : m ≤ 1
    · obtain ⟨k, hk⟩ := hm
      have : m = 1 := by omega
      subst this; decide
    have hgt1 : 1 < m := by omega
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hgt1.ne'
    have hpdvd : p ∣ m := Nat.minFac_dvd m
    have hp3 : 3 ≤ p := by
      have hp2 : 2 ≤ p := hp.two_le
      by_contra hlt
      have : p = 2 := by omega
      rw [this] at hpdvd
      obtain ⟨k, rfl⟩ := hm
      omega
    set k := m.factorization p
    have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpdvd
    have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
    set r := m / p ^ k
    have hm_eq : m = p ^ k * r := (Nat.mul_div_cancel' hpk_dvd).symm
    have hcop : (p ^ k).Coprime r := by
      rw [Nat.coprime_pow_left_iff hk_pos, hp.coprime_iff_not_dvd]
      exact Nat.not_dvd_ordCompl hp (by omega)
    have hr_odd : Odd r := by
      obtain ⟨t, ht⟩ := hm
      by_contra hev
      rw [Nat.not_odd_iff_even] at hev
      obtain ⟨u, hu⟩ := hev
      have : 2 ∣ m := by rw [hm_eq, hu]; exact ⟨p ^ k * u, by ring⟩
      omega
    have hr_lt : r < m := by
      have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      nlinarith
    have ihr : r ≤ (Nat.totient r) ^ 2 := ih r hr_lt hr_odd
    have hpk_le : p ^ k ≤ (Nat.totient (p ^ k)) ^ 2 := by
      rw [Nat.totient_prime_pow hp hk_pos]
      have hp_sq : p ≤ (p - 1) ^ 2 := by
        have : p - 1 ≥ 2 := by omega
        nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      have hpow_ge : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos
      have hk_eq : k = (k - 1) + 1 := by omega
      calc p ^ k = p ^ (k - 1) * p := by conv_lhs => rw [hk_eq, pow_succ]
        _ ≤ p ^ (k - 1) * (p ^ (k - 1) * (p - 1) ^ 2) := by
          apply Nat.mul_le_mul_left
          nlinarith
        _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by ring
    rw [hm_eq, Nat.totient_mul hcop, mul_pow]
    exact Nat.mul_le_mul hpk_le ihr

lemma le_two_mul_totient_sq (m : ℕ) (hm : 1 ≤ m) : m ≤ 2 * (Nat.totient m) ^ 2 := by
  set k := m.factorization 2
  have h2k_dvd : 2 ^ k ∣ m := Nat.ordProj_dvd m 2
  set r := m / 2 ^ k
  have hm_eq : m = 2 ^ k * r := (Nat.mul_div_cancel' h2k_dvd).symm
  have hcop : (2 ^ k).Coprime r := by
    cases k with
    | zero => simp
    | succ k' =>
      rw [Nat.coprime_pow_left_iff (Nat.succ_pos _), Nat.prime_two.coprime_iff_not_dvd]
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hr_odd : Odd r := by
    have hnd : ¬ 2 ∣ r := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    exact Nat.odd_iff.mpr (by omega)
  have hr_le : r ≤ (Nat.totient r) ^ 2 := odd_le_totient_sq r hr_odd
  have h2k_le : 2 ^ k ≤ 2 * (Nat.totient (2 ^ k)) ^ 2 := by
    cases k with
    | zero => decide
    | succ k' =>
      rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos _)]
      simp only [Nat.add_sub_cancel, Nat.reduceSub, mul_one]
      have : 2 ^ (k' + 1) ≤ 2 * 2 ^ (2 * k') := by
        rw [pow_succ, mul_comm (2 ^ k') 2]
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right two_pos (by omega)
      calc 2 ^ (k' + 1) ≤ 2 * 2 ^ (2 * k') := this
        _ = 2 * (2 ^ k') ^ 2 := by rw [mul_comm 2 k', pow_mul]
  rw [hm_eq, Nat.totient_mul hcop, mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul h2k_le hr_le

lemma root_of_unity_order_le {K : Type} [Field K] [NumberField K] {c : K}
    (hc : c ≠ 0) (m : ℕ) (hm : 1 ≤ m) (hpow : c ^ m = 1) :
    1 ≤ orderOf c ∧ orderOf c ≤ 2 * (Module.finrank ℚ K) ^ 2 ∧ c ^ orderOf c = 1 := by
  have hfin : IsOfFinOrder c := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpow⟩
  set n := orderOf c
  have hn_pos : 1 ≤ n := orderOf_pos_iff.mpr hfin
  have hprim : IsPrimitiveRoot c n := IsPrimitiveRoot.orderOf c
  have hmin_dvd : minpoly ℚ c ∣ Polynomial.cyclotomic n ℚ := by
    apply minpoly.dvd ℚ c
    have h1 : (Polynomial.cyclotomic n K).IsRoot c :=
      IsPrimitiveRoot.isRoot_cyclotomic hn_pos hprim
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact h1
  have hirr : Irreducible (Polynomial.cyclotomic n ℚ) := Polynomial.cyclotomic.irreducible_rat hn_pos
  have hmin_nu : ¬ IsUnit (minpoly ℚ c) := (minpoly.irreducible (IsIntegral.of_finite ℚ c)).not_isUnit
  have hassoc : Associated (minpoly ℚ c) (Polynomial.cyclotomic n ℚ) := by
    obtain ⟨q, hq⟩ := hmin_dvd
    rcases hirr.isUnit_or_isUnit hq with h | h
    · exact absurd h hmin_nu
    · exact ⟨h.unit, hq.symm⟩
  have hdeg_eq : (minpoly ℚ c).natDegree = Nat.totient n := by
    obtain ⟨u, hu⟩ := hassoc
    have h1 : (Polynomial.cyclotomic n ℚ).natDegree = (minpoly ℚ c).natDegree := by
      rw [← hu, Polynomial.natDegree_mul (minpoly.ne_zero (IsIntegral.of_finite ℚ c)) u.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
    rw [← h1, Polynomial.natDegree_cyclotomic]
  have htot_le : Nat.totient n ≤ Module.finrank ℚ K := by
    rw [← hdeg_eq]
    exact minpoly.natDegree_le c
  have hn_le : n ≤ 2 * (Module.finrank ℚ K) ^ 2 :=
    (le_two_mul_totient_sq n hn_pos).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left htot_le 2))
  exact ⟨hn_pos, hn_le, pow_orderOf_eq_one c⟩

def rootBound (l : A) : ℕ := 2 * l.length ^ 2

lemma rootBoundC : Computable rootBound := by
  have hlen : Computable (fun l : A => l.length) := Primrec.list_length.to_comp
  exact (Primrec.nat_mul.to_comp.comp (const 2)
    (Primrec.nat_mul.to_comp.comp hlen hlen)).of_eq (fun l => by simp [rootBound, sq])

def isNotRootOfUnity (l c : A) : Bool :=
  !isZeroA l c &&
    (List.range (rootBound l)).all (fun i => !eqA l (powA c (i + 1)) [1])

lemma isNotRootOfUnityC : Computable₂ isNotRootOfUnity := by
  have hr : Computable (fun lc : A × A => List.range (rootBound lc.1)) :=
    Primrec.list_range.to_comp.comp (rootBoundC.comp fst)
  have ht : Computable₂ (fun (lc : A × A) (i : ℕ) => !eqA lc.1 (powA lc.2 (i + 1)) [1]) :=
    (Primrec.not.to_comp.comp (eqAC.comp
      ((fst.comp fst).pair ((powAC.comp (snd.comp fst) (Primrec.succ.to_comp.comp snd)).pair
        (const [1]))))).to₂
  exact (Primrec.and.to_comp.comp (Primrec.not.to_comp.comp isZeroAC) (allC hr ht)).to₂

lemma isNotRootOfUnity_iff {K : Type} [Field K] [NumberField K] {a : K} {l : A}
    (hv : AffineParameter.valid a l) (c : A) :
    isNotRootOfUnity l c = true ↔ val a c ≠ 0 ∧ ∀ m : ℕ, 1 ≤ m → (val a c) ^ m ≠ 1 := by
  have hdeg : Module.finrank ℚ K ≤ l.length := by
    let pba := (Algebra.adjoin.powerBasis (IsIntegral.of_finite ℚ a)).map
      ((Subalgebra.equivOfEq _ _ hv.2).trans Subalgebra.topEquiv)
    rw [pba.finrank]
    have h1 : (minpoly ℚ a).natDegree < l.length ∨ l = [] := by
      by_cases hl : l = []
      · exact Or.inr hl
      · rw [hv.1]
        have hlt := pol_degree_lt l
        have hne : pol l ≠ 0 := hv.1 ▸ minpoly.ne_zero (IsIntegral.of_finite ℚ a)
        rw [Polynomial.degree_eq_natDegree hne] at hlt
        exact Or.inl (WithBot.coe_lt_coe.mp hlt)
    rcases h1 with h1 | rfl
    · simpa [pba, Algebra.adjoin.powerBasis] using h1.le
    · exfalso
      have hne : pol ([] : A) ≠ 0 := hv.1 ▸ minpoly.ne_zero (IsIntegral.of_finite ℚ a)
      exact hne (by simp [pol])
  unfold isNotRootOfUnity
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.all_eq_true, List.mem_range, isZeroA_iff a hv.1, eqA_iff a hv.1,
    val_powA, show val a [1] = 1 by simp [val, pol]]
  constructor
  · rintro ⟨hc, hall⟩
    refine ⟨hc, fun m hm hpow => ?_⟩
    obtain ⟨hn_pos, hn_le, hn_pow⟩ := root_of_unity_order_le hc m hm hpow
    have hle : orderOf (val a c) ≤ rootBound l :=
      hn_le.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hdeg 2))
    have hlt : orderOf (val a c) - 1 < rootBound l := by omega
    have := hall (orderOf (val a c) - 1) hlt
    rw [Nat.sub_add_cancel hn_pos] at this
    exact this hn_pow
  · rintro ⟨hc, hall⟩
    exact ⟨hc, fun i _ => hall (i + 1) (Nat.succ_pos i)⟩

def rootOrder (l c : A) : ℕ :=
  (List.range (rootBound l)).foldr
    (fun i r => bif eqA l (powA c (i + 1)) [1] then i + 1 else r) 1

lemma rootOrderC : Computable₂ rootOrder := by
  have hr : Computable (fun lc : A × A => List.range (rootBound lc.1)) :=
    Primrec.list_range.to_comp.comp (rootBoundC.comp fst)
  have h1 : Computable (fun z : (A × A) × (ℕ × ℕ) => z.1.1) := fst.comp fst
  have h2 : Computable (fun z : (A × A) × (ℕ × ℕ) => powA z.1.2 (z.2.1 + 1)) :=
    powAC.comp (snd.comp fst) (Primrec.succ.to_comp.comp (fst.comp snd))
  have harg : Computable (fun z : (A × A) × (ℕ × ℕ) => (z.1.1, powA z.1.2 (z.2.1 + 1), ([1] : A))) :=
    h1.pair (h2.pair (const ([1] : A)))
  have heq : Computable (fun z : (A × A) × (ℕ × ℕ) => eqA z.1.1 (powA z.1.2 (z.2.1 + 1)) [1]) :=
    (eqAC.comp harg).of_eq (fun _ => rfl)
  have hb : Computable₂ (fun (lc : A × A) (ir : ℕ × ℕ) =>
      bif eqA lc.1 (powA lc.2 (ir.1 + 1)) [1] then ir.1 + 1 else ir.2) :=
    (Computable.cond heq (Primrec.succ.to_comp.comp (fst.comp snd)) (snd.comp snd)).to₂
  exact foldC hr (const (1 : ℕ)) hb

lemma rootOrder_spec {K : Type} [Field K] [NumberField K] {a : K} {l : A}
    (hv : AffineParameter.valid a l) {c : A} (hc : val a c ≠ 0)
    (hrot : isNotRootOfUnity l c = false) :
    1 ≤ rootOrder l c ∧ (val a c) ^ (rootOrder l c) = 1 := by
  have hex : ∃ i ∈ List.range (rootBound l), eqA l (powA c (i + 1)) [1] = true := by
    by_contra hno
    push_neg at hno
    have htrue : isNotRootOfUnity l c = true := by
      unfold isNotRootOfUnity
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        List.all_eq_true, isZeroA_iff a hv.1]
      exact ⟨hc, fun i hi => by
        have := hno i hi
        cases h : eqA l (powA c (i + 1)) [1]
        · simp
        · exact absurd h this⟩
    rw [hrot] at htrue
    exact Bool.false_ne_true htrue
  have aux (L : List ℕ) (hL : ∃ i ∈ L, eqA l (powA c (i + 1)) [1] = true) :
      let m := L.foldr (fun i r => bif eqA l (powA c (i + 1)) [1] then i + 1 else r) 1
      1 ≤ m ∧ (val a c) ^ m = 1 := by
    induction L with
    | nil => simp at hL
    | cons i L ih =>
      simp only [List.foldr_cons]
      cases he : eqA l (powA c (i + 1)) [1] with
      | true =>
        simp only [cond_true]
        refine ⟨Nat.succ_pos i, ?_⟩
        have := (eqA_iff a hv.1 _ _).mp he
        simpa [val_powA, show val a [1] = 1 by simp [val, pol]] using this
      | false =>
        simp only [cond_false]
        obtain ⟨j, hj, hje⟩ := hL
        rcases List.mem_cons.mp hj with rfl | hj'
        · rw [he] at hje; exact absurd hje Bool.false_ne_true
        · exact ih ⟨j, hj', hje⟩
  exact aux (List.range (rootBound l)) hex

lemma injective_orbit_of_not_root {K : Type} [Field K] {y c : K}
    (hy : y ≠ 0) (hc : c ≠ 0) (hnot : ∀ m : ℕ, 1 ≤ m → c ^ m ≠ 1) :
    Function.Injective (fun n : ℕ => y * c ^ n) := by
  intro m n h
  have h1 : c ^ m = c ^ n := mul_left_cancel₀ hy h
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have h2 : c ^ (n - m) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero m hc)
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, h1]
    exact absurd h2 (hnot (n - m) (by omega))
  · rfl
  · have h2 : c ^ (m - n) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero n hc)
      rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, h1]
    exact absurd h2 (hnot (m - n) (by omega))

/-! ## Computable `O a s` membership and denominator clearing -/

noncomputable def Osub {K : Type} [Field K] [NumberField K] (a : K) (s : B) : Subalgebra ℤ K :=
  Algebra.adjoin ℤ ((↑(s.map (val a)).toFinset : Set K) ∪ {x : K | IsIntegral ℤ x})

lemma checkOProgram :
    ∃ f : A × B × A →. Bool, Partrec f ∧
      ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), AffineParameter.valid a l →
        ∀ (s : B) (x : A), ∃ b ∈ f (l, s, x), (b = true ↔ val a x ∈ Osub a s) := by
  obtain ⟨intTest, cint, hint⟩ := Conjectures.CenterManuscripts.FieldIntegralDecision
  obtain ⟨normTest, cnorm, hnorm⟩ := Conjectures.CenterManuscripts.SubringNormalizationTest
  let testDa : A → ℕ → Bool := fun l d =>
    decide (0 < d) && intTest (l, mulA (numA d) [0, 1])
  have ctestDa : Computable₂ testDa :=
    (Primrec.and.to_comp.comp
      ((Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).decide.to_comp)
      (cint.comp (fst.pair (mulAC.comp (numAC.comp snd) (const [0, 1]))))).to₂
  obtain ⟨findDa, cfindDa, hfindDa⟩ := FieldSysCommon.search ctestDa
  let run : A × B × A →. Bool := fun t =>
    (findDa t.1).bind (fun d => normTest (t.1, AffineParameter.enlarge t.2.1 d, t.2.2))
  refine ⟨run, ?_, ?_⟩
  · exact Partrec.bind (cfindDa.comp fst)
      (cnorm.comp ((fst.comp fst).pair
        ((AffineParameter.enlargeC.comp (fst.comp (snd.comp fst)) snd).pair
          (snd.comp (snd.comp fst)))))
  · intro K _ _ a l hv s x
    have hint' : ∀ u : A, intTest (l, u) = true ↔ IsIntegral ℤ (val a u) :=
      fun u => hint K a l hv u
    have hex : ∃ d : ℕ, testDa l d = true := by
      obtain ⟨d, hd, hda⟩ := AffineParameter.allInt ({a} : Finset K)
      refine ⟨d, ?_⟩
      simp only [testDa, Bool.and_eq_true, decide_eq_true_eq, hint',
        val_mulA, val_numA, show val a [0, 1] = a by simp [val, pol]]
      exact ⟨hd, hda a (by simp)⟩
    obtain ⟨d, hd_mem, hd_ok⟩ := hfindDa l hex
    simp only [testDa, Bool.and_eq_true, decide_eq_true_eq, hint',
      val_mulA, val_numA, show val a [0, 1] = a by simp [val, pol]] at hd_ok
    have htop : Algebra.adjoin ℚ (↑((AffineParameter.enlarge s d).map (val a)).toFinset : Set K) = ⊤ ∧
        Osub a (AffineParameter.enlarge s d) = Osub a s := by
      have hclear : AffineParameter.Clear a ([] : List P) d :=
        ⟨hd_ok.1, hd_ok.2, fun p hp => by simp at hp⟩
      exact AffineParameter.extRing a l hv s [] d hclear
    obtain ⟨b, hb_mem, hb_iff⟩ := hnorm K a l hv (AffineParameter.enlarge s d) htop.1 x
    refine ⟨b, Part.mem_bind_iff.mpr ⟨d, hd_mem, hb_mem⟩, ?_⟩
    change b = true ↔ val a x ∈ Osub a s
    rw [← htop.2]
    exact hb_iff

/-- Clearing data for `a`, `s`, and all nonzero Laurent coefficients (and their inverses) of `F`. -/
def ClearAll {K : Type} [Field K] [NumberField K] (a : K) (l : A) (s : B) (F : List P)
    (d_s d_F : ℕ) : Prop :=
  0 < d_s ∧ 0 < d_F ∧
  IsIntegral ℤ ((d_s : K) * a) ∧
  (∀ u ∈ s, IsIntegral ℤ ((d_s : K) * val a u)) ∧
  (∀ p ∈ F, ∀ t ∈ groupLaurent l p,
    IsIntegral ℤ ((d_F : K) * val a t.2) ∧ IsIntegral ℤ ((d_F : K) * (val a t.2)⁻¹))

lemma clearAllProgram :
    ∃ f : A × B × List P →. ℕ × ℕ, Partrec f ∧
      ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), AffineParameter.valid a l →
        ∀ (s : B) (F : List P), ∃ d ∈ f (l, s, F), ClearAll a l s F d.1 d.2 := by
  obtain ⟨intTest, cint, hint⟩ := Conjectures.CenterManuscripts.FieldIntegralDecision
  obtain ⟨invA, cinv, hinv⟩ := Conjectures.CenterManuscripts.FieldPowerInverse
  let testS : (A × B) → ℕ → Bool := fun ls d =>
    decide (0 < d) &&
    intTest (ls.1, mulA (numA d) [0, 1]) &&
    ls.2.all (fun u => intTest (ls.1, mulA (numA d) u))
  have ctestS : Computable₂ testS := by
    have h1 : Computable (fun z : (A × B) × ℕ => decide (0 < z.2)) :=
      (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).decide.to_comp
    have h2 : Computable (fun z : (A × B) × ℕ => intTest (z.1.1, mulA (numA z.2) [0, 1])) :=
      cint.comp ((fst.comp fst).pair (mulAC.comp (numAC.comp snd) (const [0, 1])))
    have h3 : Computable (fun z : (A × B) × ℕ => z.1.2.all (fun u => intTest (z.1.1, mulA (numA z.2) u))) :=
      allC (snd.comp fst)
        (cint.comp ((fst.comp (fst.comp fst)).pair (mulAC.comp (numAC.comp (snd.comp fst)) snd))).to₂
    exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h1 h2) h3).to₂
  let testF : (A × List P) → ℕ → Bool := fun lF d =>
    decide (0 < d) &&
    lF.2.all (fun p => (groupLaurent lF.1 p).all (fun t =>
      intTest (lF.1, mulA (numA d) t.2) && intTest (lF.1, mulA (numA d) (invA (lF.1, t.2)))))
  have ctestF : Computable₂ testF := by
    have h1 : Computable (fun z : (A × List P) × ℕ => decide (0 < z.2)) :=
      (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).decide.to_comp
    have hinner : Computable₂ (fun (zp : ((A × List P) × ℕ) × P) (t : ℤ × A) =>
        intTest (zp.1.1.1, mulA (numA zp.1.2) t.2) &&
        intTest (zp.1.1.1, mulA (numA zp.1.2) (invA (zp.1.1.1, t.2)))) := by
      have hl : Computable (fun w : (((A × List P) × ℕ) × P) × (ℤ × A) => w.1.1.1.1) :=
        fst.comp (fst.comp (fst.comp fst))
      have hd : Computable (fun w : (((A × List P) × ℕ) × P) × (ℤ × A) => numA w.1.1.2) :=
        numAC.comp (snd.comp (fst.comp fst))
      have hc : Computable (fun w : (((A × List P) × ℕ) × P) × (ℤ × A) => w.2.2) :=
        snd.comp snd
      exact (Primrec.and.to_comp.comp
        (cint.comp (hl.pair (mulAC.comp hd hc)))
        (cint.comp (hl.pair (mulAC.comp hd (cinv.comp (hl.pair hc)))))).to₂
    have hmid : Computable₂ (fun (z : (A × List P) × ℕ) (p : P) =>
        (groupLaurent z.1.1 p).all (fun t =>
          intTest (z.1.1, mulA (numA z.2) t.2) &&
          intTest (z.1.1, mulA (numA z.2) (invA (z.1.1, t.2))))) :=
      allC (groupLaurentC.comp (fst.comp (fst.comp fst)) snd) hinner
    have h2 : Computable (fun z : (A × List P) × ℕ =>
        z.1.2.all (fun p => (groupLaurent z.1.1 p).all (fun t =>
          intTest (z.1.1, mulA (numA z.2) t.2) &&
          intTest (z.1.1, mulA (numA z.2) (invA (z.1.1, t.2)))))) :=
      allC (snd.comp fst) hmid
    exact (Primrec.and.to_comp.comp h1 h2).to₂
  obtain ⟨findS, cfindS, hfindS⟩ := FieldSysCommon.search ctestS
  obtain ⟨findF, cfindF, hfindF⟩ := FieldSysCommon.search ctestF
  let run : A × B × List P →. ℕ × ℕ := fun t =>
    (findS (t.1, t.2.1)).bind (fun ds => (findF (t.1, t.2.2)).map (fun df => (ds, df)))
  refine ⟨run, ?_, ?_⟩
  · exact Partrec.bind (cfindS.comp (fst.pair (fst.comp snd)))
      ((cfindF.comp ((fst.comp fst).pair (snd.comp (snd.comp fst)))).map
        ((snd.comp fst).pair snd).to₂)
  · intro K _ _ a l hv s F
    have hint' : ∀ u : A, intTest (l, u) = true ↔ IsIntegral ℤ (val a u) :=
      fun u => hint K a l hv u
    have hinv' : ∀ u : A, val a u ≠ 0 → val a (invA (l, u)) = (val a u)⁻¹ :=
      fun u hu => eq_inv_of_mul_eq_one_right (hinv K a l hv u hu).1
    have hexS : ∃ d : ℕ, testS (l, s) d = true := by
      let Sfin : Finset K := insert a (s.map (val a)).toFinset
      obtain ⟨d, hd, hdi⟩ := AffineParameter.allInt Sfin
      refine ⟨d, ?_⟩
      simp only [testS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        hint', val_mulA, val_numA, show val a [0, 1] = a by simp [val, pol]]
      refine ⟨⟨hd, hdi a (Finset.mem_insert_self ..)⟩, fun u hu => ?_⟩
      exact hdi (val a u) (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map_of_mem hu)))
    have hexF : ∃ d : ℕ, testF (l, F) d = true := by
      let Clist : List K := F.flatMap (fun p =>
        (groupLaurent l p).flatMap (fun t => [val a t.2, (val a t.2)⁻¹]))
      obtain ⟨d, hd, hdi⟩ := AffineParameter.allInt Clist.toFinset
      refine ⟨d, ?_⟩
      simp only [testF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨hd, fun p hp t ht => ?_⟩
      have hnz : val a t.2 ≠ 0 := (groupLaurent_mem hv.1 p t.1 t.2 ht).2.1
      rw [hint', hint', val_mulA, val_mulA, val_numA, hinv' t.2 hnz]
      refine ⟨hdi (val a t.2) ?_, hdi (val a t.2)⁻¹ ?_⟩
      · rw [List.mem_toFinset, List.mem_flatMap]
        exact ⟨p, hp, List.mem_flatMap.mpr ⟨t, ht, by simp⟩⟩
      · rw [List.mem_toFinset, List.mem_flatMap]
        exact ⟨p, hp, List.mem_flatMap.mpr ⟨t, ht, by simp⟩⟩
    obtain ⟨ds, hds_mem, hds_ok⟩ := hfindS (l, s) hexS
    obtain ⟨df, hdf_mem, hdf_ok⟩ := hfindF (l, F) hexF
    refine ⟨(ds, df), Part.mem_bind_iff.mpr ⟨ds, hds_mem, Part.mem_map _ hdf_mem⟩, ?_⟩
    simp only [testS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      hint', val_mulA, val_numA, show val a [0, 1] = a by simp [val, pol]] at hds_ok
    simp only [testF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdf_ok
    refine ⟨hds_ok.1.1, hdf_ok.1, hds_ok.1.2, hds_ok.2, fun p hp t ht => ?_⟩
    have hnz : val a t.2 ≠ 0 := (groupLaurent_mem hv.1 p t.1 t.2 ht).2.1
    have ht_ok := hdf_ok.2 p hp t ht
    rw [hint', hint', val_mulA, val_mulA, val_numA, hinv' t.2 hnz] at ht_ok
    exact ht_ok

end LaurentOrbit
