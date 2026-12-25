import Mathlib
import Conjectures.CenterManuscripts.PrimeSparseSupply.RayClassPrimes
import Conjectures.CenterManuscripts.PrimeSparseSupply.KummerPrimes
import Conjectures.CenterManuscripts.PrimeSparseSupply.OrderEncoding
import Conjectures.CenterManuscripts.PrimeSparseSupply.OrderRealize

/-!
# PrimeSparseSupply

Constructs, for any r.e. set `W ⊆ ℕ` with infinite complement, a computable strictly
increasing sequence of primes `b : ℕ → ℕ` and an infinite decidable set of odd primes
`S : Set ℕ` satisfying all power-residue and prime-norm-in-order-residue-class
conditions of `Conjectures.CenterManuscripts.PrimeSparseSupply`.
-/

namespace PrimeSparseSupply

open Primrec

/-! ## Section 1: Computability Primitives -/

private lemma computable_nat_find {α : Type} [Primcodable α] {p : α → ℕ → Prop}
    [∀ a n, Decidable (p a n)]
    (hp : ComputablePred (fun x : α × ℕ => p x.1 x.2))
    (hex : ∀ a, ∃ n, p a n) :
    Computable (fun a => Nat.find (hex a)) := by
  have hpart : Partrec (fun a => Nat.rfind fun n => Part.some (decide (p a n))) :=
    Partrec.rfind hp.decide
  have heq : (fun a => Part.some (Nat.find (hex a))) =
      (fun a => Nat.rfind fun n => Part.some (decide (p a n))) := by
    funext a
    symm
    rw [Part.eq_some_iff]
    exact Nat.mem_rfind.mpr ⟨by simp [Nat.find_spec (hex a)], fun {m} hm => by simp [Nat.find_min (hex a) hm]⟩
  rw [← heq] at hpart
  exact hpart

private lemma primrecPred_to_comp {α : Type} [Primcodable α] {p : α → Prop}
    (h : PrimrecPred p) : ComputablePred p := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.to_comp⟩

private lemma computablePred_comp {α β : Type} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred (fun a => p (f a)) := by
  obtain ⟨c, hc⟩ := hp
  exact ⟨fun a => c (f a), hc.comp hf⟩

private lemma computablePred_and {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a => p a ∧ q a) := by
  obtain ⟨cp, hcp⟩ := hp
  obtain ⟨cq, hcq⟩ := hq
  refine ⟨fun a => @instDecidableAnd _ _ (cp a) (cq a), ?_⟩
  exact (Primrec.and.to_comp.comp hcp hcq).of_eq fun a => by
    by_cases hp' : p a <;> by_cases hq' : q a <;> simp [hp', hq']

private lemma computablePred_of_eq {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (h : ∀ a, p a ↔ q a) : ComputablePred q := by
  have heq : p = q := funext fun a => propext (h a)
  exact heq ▸ hp

private lemma computable_eq {α β : Type} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun a => f a = g a) :=
  computablePred_comp (primrecPred_to_comp Primrec.eq) (Computable.pair hf hg)

private lemma primrec_nat_bne_zero : Primrec (fun n : ℕ => n != 0) :=
  ((Primrec.eq.comp Primrec.id (const 0)).not.decide).of_eq fun n => by
    cases n <;> rfl

private lemma computable_ite {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : ComputablePred p) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if p a then f a else g a) := by
  have hcond : Primrec (fun t : Bool × β × β => if t.1 = true then t.2.1 else t.2.2) :=
    Primrec.ite (Primrec.eq.comp fst (const true)) (fst.comp snd) (snd.comp snd)
  exact (hcond.to_comp.comp (Computable.pair hp.decide (Computable.pair hf hg))).of_eq fun a => by
    by_cases h : p a <;> simp [h]

private lemma computable_list_map {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α × β → γ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => (f a).map (fun b => g (a, b))) := by
  have hget : Primrec₂ (fun (L : List β) (k : ℕ) => L[k]?) := Primrec.list_getElem?
  have hlen : Primrec (List.length : List β → ℕ) := Primrec.list_length
  have hstep : Computable₂ (fun (a : α) (p : ℕ × List γ) =>
      match (f a)[p.1]? with
      | none => p.2
      | some b => p.2 ++ [g (a, b)]) :=
    (Computable.option_casesOn
      (hget.to_comp.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
      (Primrec.list_append.to_comp.comp
        (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (Primrec.list_cons.to_comp.comp
          (hg.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
          (Computable.const []))).to₂).of_eq fun q => by
            cases h : (f q.1)[q.2.1]? <;> simp [h]
  have hrec := Computable.nat_rec (hlen.to_comp.comp hf) (Computable.const ([] : List γ)) hstep
  refine hrec.of_eq fun a => ?_
  clear hrec hstep
  have hgen : ∀ (n : ℕ), n ≤ (f a).length →
      Nat.rec ([] : List γ) (fun k acc =>
        match (f a)[k]? with
        | none => acc
        | some b => acc ++ [g (a, b)]) n = ((f a).take n).map (fun b => g (a, b)) := by
    intro n hn
    induction n with
    | zero => rfl
    | succ k ih =>
      have hk : k < (f a).length := Nat.lt_of_succ_le hn
      change (match (f a)[k]? with | none => _ | some b => _ ++ [g (a, b)]) = _
      rw [ih (Nat.le_of_lt hk), List.getElem?_eq_getElem hk, List.take_succ_eq_append_getElem hk,
        List.map_append, List.map_singleton]
  simpa using hgen (f a).length le_rfl

private lemma list_getLastD_eq_getD_nat (l : List ℕ) :
    l.getLastD 0 = l.getD (l.length - 1) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have h1 : (a :: b :: t').getLastD 0 = (b :: t').getLastD 0 := by simp [List.getLastD]
      rw [h1, ih]
      simp [List.getD_eq_getElem?_getD]

private lemma primrec_isPrime : PrimrecPred Nat.Prime := by
  have h1 : PrimrecPred (fun n : ℕ => 2 ≤ n ∧ (List.range n).all (fun d => decide (d < 2) || decide (HMod.hMod n d ≠ 0)) = true) := by
    have hge2 : PrimrecPred (fun n : ℕ => 2 ≤ n) := Primrec.nat_le.comp (const 2) Primrec.id
    have hbody : Primrec (fun p : ℕ × ℕ => decide (p.2 < 2) || decide (HMod.hMod p.1 p.2 ≠ 0)) :=
      Primrec.or.comp (Primrec.nat_lt.comp snd (const 2)).decide
        (Primrec.eq.comp (Primrec.nat_mod.comp fst snd) (const 0)).not.decide
    have hall : Primrec (fun n : ℕ => allRangeB n (fun d => decide (d < 2) || decide (HMod.hMod n d ≠ 0))) := by
      have hr : Primrec List.range := by
        have hstep : Primrec₂ (fun (_ : Unit) (p : ℕ × List ℕ) => p.2 ++ [p.1]) :=
          Primrec.list_append.comp (snd.comp snd) (Primrec.list_cons.comp (fst.comp snd) (const []))
        exact ((Primrec.nat_rec (const ([] : List ℕ)) hstep).comp (const ()) Primrec.id).of_eq fun n => by
          induction n with
          | zero => rfl
          | succ k ih => rw [List.range_succ, ← ih]; rfl
      have hallL : Primrec (fun l : List Bool => l.all id) := by
        have h := Primrec.list_foldr Primrec.id (const true)
          (Primrec.and.comp (fst.comp snd) (snd.comp snd)).to₂
        refine h.of_eq fun l => ?_
        clear h
        change List.foldr (· && ·) true l = l.all id
        induction l with
        | nil => rfl
        | cons a t ih => simp [List.foldr_cons, ih]
      exact (hallL.comp (Primrec.list_map hr hbody.to₂)).of_eq fun n => by simp [allRangeB, List.all_map]
    exact hge2.and (Primrec.eq.comp hall (const true))
  exact h1.of_eq fun n => by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hge, hndvd⟩
      rw [Nat.prime_def_lt]
      refine ⟨hge, fun d hd hdn => ?_⟩
      rcases hndvd d hd with hlt | hne
      · rcases Nat.eq_zero_or_pos d with rfl | _
        · have := zero_dvd_iff.mp hdn; omega
        · omega
      · exact absurd (Nat.mod_eq_zero_of_dvd hdn) hne
    · intro hp
      refine ⟨hp.two_le, fun d hd => ?_⟩
      by_cases hlt : d < 2
      · exact Or.inl hlt
      · right
        intro h0
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma primrec_odd : PrimrecPred (Odd : ℕ → Prop) := by
  have h : PrimrecPred (fun n : ℕ => HMod.hMod n 2 = 1) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (const 2)) (const 1)
  exact h.of_eq fun n => by
    rw [Nat.odd_iff]

private def isPrimeB (q : ℕ) : Bool := decide q.Prime

private lemma primrec_isPrimeB : Primrec isPrimeB := primrec_isPrime.decide

private def isOddPrimeB (q : ℕ) : Bool := decide (q.Prime ∧ Odd q)

private lemma primrec_isOddPrimeB : Primrec isOddPrimeB :=
  (primrec_isPrime.and primrec_odd).decide

private lemma exists_validReqB :
    ∃ f : Req → Bool, Primrec f ∧ ∀ r, f r = true ↔ validReq r := by
  obtain ⟨d, hd⟩ := validReq_primrec
  exact ⟨fun r => @decide (validReq r) (d r), hd, fun r => by
    cases h : d r <;> simp_all⟩

private lemma computable_nth_prime : Computable (fun i : ℕ => Nat.nth Nat.Prime i) := by
  have hex : ∀ m : ℕ, ∃ p : ℕ, m < p ∧ Nat.Prime p := fun m => by
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (m + 1)
    exact ⟨p, by omega, hp⟩
  let nextP : ℕ → ℕ := fun m => Nat.find (hex m)
  have hnextP : Computable nextP :=
    computable_nat_find
      (primrecPred_to_comp ((Primrec.nat_lt.comp fst snd).and (primrec_isPrime.comp snd))) hex
  have hrec := Computable.nat_rec (f := fun i : ℕ => i) (g := fun _ : ℕ => (2 : ℕ))
    (h := fun (_ : ℕ) (p : ℕ × ℕ) => nextP p.2)
    Computable.id (Computable.const 2) (hnextP.comp (Computable.snd.comp Computable.snd)).to₂
  refine hrec.of_eq fun i => ?_
  clear hrec
  change Nat.rec 2 (fun _ prev => nextP prev) i = Nat.nth Nat.Prime i
  induction i with
  | zero =>
    change 2 = Nat.nth Nat.Prime 0
    exact Nat.nth_prime_zero_eq_two.symm
  | succ k ih =>
    change nextP (Nat.rec 2 (fun _ prev => nextP prev) k) = Nat.nth Nat.Prime (k + 1)
    rw [ih]
    have hspec := Nat.find_spec (hex (Nat.nth Nat.Prime k))
    have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
      Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self k)
    have hp1 : Nat.Prime (Nat.nth Nat.Prime (k + 1)) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (k + 1)
    apply le_antisymm
    · exact Nat.find_min' (hex (Nat.nth Nat.Prime k)) ⟨hlt, hp1⟩
    · by_contra hnot
      have hlt2 : nextP (Nat.nth Nat.Prime k) < Nat.nth Nat.Prime (k + 1) := Nat.lt_of_not_ge hnot
      have hcnt : Nat.nth Nat.Prime (Nat.count Nat.Prime (nextP (Nat.nth Nat.Prime k))) =
          nextP (Nat.nth Nat.Prime k) := Nat.nth_count hspec.2
      have hk_lt : k < Nat.count Nat.Prime (nextP (Nat.nth Nat.Prime k)) := by
        rw [← Nat.nth_lt_nth Nat.infinite_setOf_prime, hcnt]
        exact hspec.1
      have hle_k1 : k + 1 ≤ Nat.count Nat.Prime (nextP (Nat.nth Nat.Prime k)) := hk_lt
      have hge : Nat.nth Nat.Prime (k + 1) ≤
          Nat.nth Nat.Prime (Nat.count Nat.Prime (nextP (Nat.nth Nat.Prime k))) :=
        (Nat.nth_le_nth Nat.infinite_setOf_prime).mpr hle_k1
      rw [hcnt] at hge
      omega

private def natPow (a n : ℕ) : ℕ := a ^ n

private lemma primrec_natPow : Primrec₂ natPow := by
  have h := Primrec.nat_rec (f := fun _ : ℕ => (1 : ℕ))
    (g := fun (a : ℕ) (p : ℕ × ℕ) => p.2 * a)
    (const 1) (Primrec.nat_mul.comp (snd.comp snd) fst).to₂
  refine h.of_eq fun a n => ?_
  clear h
  change Nat.rec 1 (fun _ ih => ih * a) n = a ^ n
  induction n with
  | zero => rfl
  | succ k ih => simp [pow_succ, ih]

/-- Decidable test: does there exist `x : ZMod p` with `x ^ l = (a : ZMod p)`? -/
private def isPowMod (p l a : ℕ) : Bool :=
  (List.range p).any fun x => decide (HMod.hMod (x ^ l) p = HMod.hMod a p)

private lemma isPowMod_iff {p l a : ℕ} (hp : 0 < p) :
    isPowMod p l a = true ↔ ∃ x : ZMod p, x ^ l = (a : ZMod p) := by
  haveI : NeZero p := ⟨hp.ne'⟩
  simp only [isPowMod, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨x, _, hx⟩
    refine ⟨(x : ZMod p), ?_⟩
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
    exact hx
  · rintro ⟨x, hx⟩
    refine ⟨x.val, ZMod.val_lt x, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, ZMod.natCast_zmod_val]
    exact hx

private def isPowModInt (p l : ℕ) (v : ℤ) : Bool :=
  isPowMod p l (Int.emod v (p : ℤ)).toNat

private lemma isPowModInt_iff {p l : ℕ} (hp : 0 < p) (v : ℤ) :
    isPowModInt p l v = true ↔ ∃ x : ZMod p, x ^ l = (v : ZMod p) := by
  haveI : NeZero p := ⟨hp.ne'⟩
  rw [isPowModInt, isPowMod_iff hp]
  have hnn : 0 ≤ Int.emod v (p : ℤ) := Int.emod_nonneg v (Int.natCast_ne_zero.mpr hp.ne')
  have hcast : (((Int.emod v (p : ℤ)).toNat : ℕ) : ZMod p) = (v : ZMod p) := by
    have h1 : (((Int.emod v (p : ℤ)).toNat : ℕ) : ℤ) = Int.emod v (p : ℤ) := Int.toNat_of_nonneg hnn
    rw [← Int.cast_natCast, h1]
    have hdiv : v = (p : ℤ) * (v / (p : ℤ)) + Int.emod v (p : ℤ) := (Int.mul_ediv_add_emod v (p : ℤ)).symm
    conv_rhs => rw [hdiv]
    simp
  rw [hcast]

private lemma primrec_isPowMod : Primrec (fun t : ℕ × ℕ × ℕ => isPowMod t.1 t.2.1 t.2.2) := by
  have hr : Primrec List.range := by
    have hstep : Primrec₂ (fun (_ : Unit) (p : ℕ × List ℕ) => p.2 ++ [p.1]) :=
      Primrec.list_append.comp (snd.comp snd) (Primrec.list_cons.comp (fst.comp snd) (const []))
    exact ((Primrec.nat_rec (const ([] : List ℕ)) hstep).comp (const ()) Primrec.id).of_eq fun n => by
      induction n with
      | zero => rfl
      | succ k ih => rw [List.range_succ, ← ih]; rfl
  have hany : Primrec (fun l : List Bool => l.any id) := by
    have h := Primrec.list_foldr Primrec.id (const false)
      (Primrec.or.comp (fst.comp snd) (snd.comp snd)).to₂
    refine h.of_eq fun l => ?_
    clear h
    change List.foldr (· || ·) false l = l.any id
    induction l with
    | nil => rfl
    | cons a t ih => simp [List.foldr_cons, ih]
  have hbody : Primrec (fun q : (ℕ × ℕ × ℕ) × ℕ => decide (HMod.hMod (natPow q.2 q.1.2.1) q.1.1 = HMod.hMod q.1.2.2 q.1.1)) :=
    (Primrec.eq.comp
      (Primrec.nat_mod.comp (primrec_natPow.comp snd (fst.comp (snd.comp fst))) (fst.comp fst))
      (Primrec.nat_mod.comp (snd.comp (snd.comp fst)) (fst.comp fst))).decide
  exact (hany.comp (Primrec.list_map (hr.comp fst) hbody.to₂)).of_eq fun t => by
    simp only [isPowMod, natPow, List.any_map, Function.comp_def, id_eq]
    rfl

private lemma primrec_int_emod_nat : Primrec₂ (fun (v : ℤ) (p : ℕ) => (Int.emod v (p : ℤ)).toNat) := by
  -- Express `(Int.emod v p).toNat` directly via `Encodable.encode v` (even = `2*n`, odd = `2*n+1`).
  have h : Primrec₂ (fun (v : ℤ) (p : ℕ) =>
      if HMod.hMod (Encodable.encode v) 2 = 0 then
        HMod.hMod (Encodable.encode v / 2) p
      else
        if p = 0 then 0
        else HMod.hMod (p - 1 - HMod.hMod (Encodable.encode v / 2) p) p) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp ((Primrec.encode (α := ℤ)).comp fst) (const 2)) (const 0))
      (Primrec.nat_mod.comp (Primrec.nat_div.comp ((Primrec.encode (α := ℤ)).comp fst) (const 2)) snd)
      (Primrec.ite (Primrec.eq.comp snd (const 0)) (const 0)
        (Primrec.nat_mod.comp
          (Primrec.nat_sub.comp (Primrec.nat_sub.comp snd (const 1))
            (Primrec.nat_mod.comp (Primrec.nat_div.comp ((Primrec.encode (α := ℤ)).comp fst) (const 2)) snd))
          snd))
  refine h.of_eq fun v p => ?_
  cases v with
  | ofNat n =>
    change (if HMod.hMod (2 * n) 2 = 0 then HMod.hMod ((2 * n) / 2) p else _) = (Int.emod (Int.ofNat n) (p : ℤ)).toNat
    rw [Nat.mul_mod_right, ite_eq_left rfl, Nat.mul_div_cancel_left _ (by decide)]
    have he : Int.emod (Int.ofNat n) (p : ℤ) = ((HMod.hMod n p : ℕ) : ℤ) := by
      change HMod.hMod (n : ℤ) (p : ℤ) = ((HMod.hMod n p : ℕ) : ℤ)
      exact (Int.natCast_emod n p).symm
    rw [he, Int.toNat_natCast]
  | negSucc n =>
    change (if HMod.hMod (2 * n + 1) 2 = 0 then _ else if p = 0 then 0 else HMod.hMod (p - 1 - HMod.hMod ((2 * n + 1) / 2) p) p) =
      (Int.emod (Int.negSucc n) (p : ℤ)).toNat
    have hmod : HMod.hMod (2 * n + 1) 2 ≠ 0 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [ite_eq_right (fun h => absurd h hmod), hdiv]
    by_cases hp0 : p = 0
    · subst hp0
      rfl
    · rw [ite_eq_right (fun h => absurd h hp0)]
      have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
      have hr : HMod.hMod n p < p := Nat.mod_lt n hp_pos
      have hsub_lt : p - 1 - HMod.hMod n p < p := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      have hneg : Int.emod (Int.negSucc n) (p : ℤ) = ((p - 1 - HMod.hMod n p : ℕ) : ℤ) := by
        have h1 : Int.negSucc n = -((n : ℤ) + 1) := rfl
        have h2 : (n : ℤ) = (p : ℤ) * ((n / p : ℕ) : ℤ) + ((HMod.hMod n p : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod n p).symm
        have hsubZ : ((p - 1 - HMod.hMod n p : ℕ) : ℤ) = (p : ℤ) - 1 - ((HMod.hMod n p : ℕ) : ℤ) := by omega
        have h3 : Int.negSucc n = (p : ℤ) * (-((n / p : ℕ) : ℤ) - 1) + ((p - 1 - HMod.hMod n p : ℕ) : ℤ) := by
          rw [h1, h2, hsubZ]; ring
        change HMod.hMod (Int.negSucc n) (p : ℤ) = _
        rw [h3, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hneg, Int.toNat_natCast]

private lemma primrec_isPowModInt : Primrec (fun t : (ℕ × ℕ) × ℤ => isPowModInt t.1.1 t.1.2 t.2) :=
  primrec_isPowMod.comp
    (Primrec.pair (fst.comp fst) (Primrec.pair (snd.comp fst) (primrec_int_emod_nat.comp snd (fst.comp fst))))

private lemma computable_isPowMod {α : Type} [Primcodable α] {fp fl fa : α → ℕ}
    (hp : Computable fp) (hl : Computable fl) (ha : Computable fa) :
    Computable (fun x => isPowMod (fp x) (fl x) (fa x)) :=
  Computable.comp primrec_isPowMod.to_comp (Computable.pair hp (Computable.pair hl ha))

private lemma computable_isPowModInt {α : Type} [Primcodable α] {fp fl : α → ℕ} {fv : α → ℤ}
    (hp : Computable fp) (hl : Computable fl) (hv : Computable fv) :
    Computable (fun x => isPowModInt (fp x) (fl x) (fv x)) :=
  Computable.comp primrec_isPowModInt.to_comp (Computable.pair (Computable.pair hp hl) hv)

private lemma computable_reqReady_all {l : ℕ → ℕ} (hl : Computable l)
    {activeIdx : ℕ → List ℕ} (hact : Primrec activeIdx) :
    Computable (fun t : (ℕ × List ℕ) × (ℕ × ℤ) =>
      (activeIdx t.1.1).all (fun i =>
        (HMod.hMod t.2.1 (t.1.2.getD i 0) != 0) ||
        isPowModInt (t.1.2.getD i 0) (l i) t.2.2)) := by
  have hallL : Primrec (fun L : List Bool => L.all id) := by
    have h := Primrec.list_foldr Primrec.id (const true)
      (Primrec.and.comp (fst.comp snd) (snd.comp snd)).to₂
    refine h.of_eq fun L => ?_
    clear h
    change List.foldr (· && ·) true L = L.all id
    induction L with
    | nil => rfl
    | cons a t ih => simp [List.foldr_cons, ih]
  have hgetD : Primrec₂ (fun (L : List ℕ) (i : ℕ) => L.getD i 0) :=
    (Primrec.option_casesOn Primrec.list_getElem? (const 0) snd.to₂).of_eq fun p => by
      cases h : p.1[p.2]? <;> simp [h]
  have hbi : Computable (fun q : ((ℕ × List ℕ) × (ℕ × ℤ)) × ℕ => q.1.1.2.getD q.2 0) :=
    hgetD.to_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd
  have hm : Computable (fun q : ((ℕ × List ℕ) × (ℕ × ℤ)) × ℕ => q.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hna : Computable (fun q : ((ℕ × List ℕ) × (ℕ × ℤ)) × ℕ => q.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hndvd : Computable (fun q : ((ℕ × List ℕ) × (ℕ × ℤ)) × ℕ => HMod.hMod q.1.2.1 (q.1.1.2.getD q.2 0) != 0) :=
    primrec_nat_bne_zero.to_comp.comp (Primrec.nat_mod.to_comp.comp hm hbi)
  have hpow : Computable (fun q : ((ℕ × List ℕ) × (ℕ × ℤ)) × ℕ => isPowModInt (q.1.1.2.getD q.2 0) (l q.2) q.1.2.2) :=
    computable_isPowModInt hbi (hl.comp Computable.snd) hna
  have hbody : Computable (fun q : ((ℕ × List ℕ) × (ℕ × ℤ)) × ℕ =>
      (HMod.hMod q.1.2.1 (q.1.1.2.getD q.2 0) != 0) ||
      isPowModInt (q.1.1.2.getD q.2 0) (l q.2) q.1.2.2) :=
    Primrec.or.to_comp.comp hndvd hpow
  have hmap := computable_list_map (hact.to_comp.comp (Computable.fst.comp Computable.fst)) hbody
  exact (hallL.to_comp.comp hmap).of_eq fun t => by simp [List.all_map]

/-! ## Section 2: Stage-Enumeration of `REPred W` -/

private lemma exists_stage_enum {W : ℕ → Prop} (hW : REPred W) :
    ∃ W_stage : ℕ → ℕ → Bool,
      Primrec₂ W_stage ∧
      (∀ i, W i ↔ ∃ s, W_stage s i = true) ∧
      (∀ s s' i, s ≤ s' → W_stage s i = true → W_stage s' i = true) := by
  have hpart : Nat.Partrec (fun n : ℕ => (Part.assert (W n) fun _ => Part.some ()).bind (fun _ => Part.some (0 : ℕ))) := by
    have h1 : Partrec (fun n : ℕ => (Part.assert (W n) fun _ => Part.some ()).bind (fun _ => Part.some (0 : ℕ))) :=
      Partrec.bind hW (Computable.const (0 : ℕ)).to₂
    exact Partrec.nat_iff.mp h1
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hpart
  refine ⟨fun s i => (c.evaln s i).isSome, ?_, ?_, ?_⟩
  · have heval : Primrec₂ (fun s i : ℕ => c.evaln s i) :=
      Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair (Primrec.pair fst (const c)) snd)
    have hisSome : Primrec (Option.isSome : Option ℕ → Bool) :=
      (Primrec.option_casesOn Primrec.id (const false) (const true).to₂).of_eq fun o => by
        cases o <;> rfl
    exact hisSome.comp heval
  · intro i
    constructor
    · intro hWi
      have hmem : (0 : ℕ) ∈ c.eval i := by
        rw [hc, Part.mem_bind_iff]
        exact ⟨(), by simp [hWi], by simp⟩
      obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
      rw [Option.mem_def] at hs
      exact ⟨s, by simp [hs]⟩
    · rintro ⟨s, hs⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      have hmem : v ∈ c.eval i := Nat.Partrec.Code.evaln_complete.mpr ⟨s, Option.mem_def.mpr hv⟩
      rw [hc, Part.mem_bind_iff] at hmem
      obtain ⟨_, hdom, _⟩ := hmem
      exact (Part.mem_assert_iff.mp hdom).1
  · intro s s' i hle hs
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    have hv' : v ∈ c.evaln s' i := Nat.Partrec.Code.evaln_mono hle (Option.mem_def.mpr hv)
    rw [Option.mem_def] at hv'
    simp [hv']

/-! ## Section 3: Fallback Prime Supply (`K = ℚ, O = ⊥, m = 1, a = 1`) -/

private lemma exists_fallback_prime (F : List (ℕ × ℕ)) (hF : ∀ p ∈ F, p.1.Prime) (N : ℕ) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ N < q ∧ ∀ p ∈ F, ∃ x : ZMod p.1, x ^ p.2 = q := by
  let O : Subalgebra ℤ ℚ := ⊥
  have hO_fin : Module.Finite ℤ O := by
    refine Module.Finite.of_fg_top ?_
    refine ⟨{(1 : O)}, top_unique fun x _ => ?_⟩
    obtain ⟨n, hn⟩ := Algebra.mem_bot.mp x.2
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨n, Subtype.ext (by simpa [zsmul_eq_mul] using hn)⟩
  have hO_full : ∀ x : ℚ, ∃ d : ℕ, 0 < d ∧ (d : ℚ) * x ∈ O := fun x => by
    refine ⟨x.den, x.pos, ?_⟩
    rw [Algebra.mem_bot]
    refine ⟨x.num, ?_⟩
    have hden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hnum : (x.num : ℚ) / (x.den : ℚ) = x := Rat.num_div_den x
    change (x.num : ℚ) = (x.den : ℚ) * x
    calc (x.num : ℚ) = (x.den : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) := (mul_div_cancel₀ _ hden).symm
      _ = (x.den : ℚ) * x := by rw [hnum]
  have hcond : ∀ p ∈ F, p.1 ∣ 1 → ∃ v : ℤ, Algebra.norm ℚ (1 : ℚ) = v ∧ ∃ x : ZMod p.1, x ^ p.2 = v :=
    fun p hp hdvd => absurd (Nat.dvd_one.mp hdvd) (hF p hp).ne_one
  obtain ⟨q, _, hq_prime, hq_odd, hq_gt, _, _, hq_pow⟩ :=
    exists_prime_norm_in_order (K := ℚ) O hO_fin hO_full 1 (by decide) 1 O.one_mem
      ⟨1, O.one_mem, 0, O.zero_mem, by ring⟩ F hF hcond N
  exact ⟨q, hq_prime, hq_odd, hq_gt, hq_pow⟩

/-! ## Section 3b: Hoisted Computability Lemmas for the Dovetailing Stages -/

private def okB_fn (l : ℕ → ℕ) (p : (ℕ × List ℕ) × ℕ) : Prop :=
  let s := p.1.1
  let SList := p.1.2
  let b := p.2
  b.Prime ∧ SList.getLastD 0 < b ∧ HMod.hMod b (l s) = 1 ∧
    isPowMod b (l s) 2 = false ∧ SList.all (fun q => isPowMod b (l s) q) = true

private lemma computablePred_okB {l : ℕ → ℕ} (hl_comp : Computable l) :
    ComputablePred (okB_fn l) := by
  have hs : Computable (fun p : (ℕ × List ℕ) × ℕ => p.1.1) := Computable.fst.comp Computable.fst
  have hSL : Computable (fun p : (ℕ × List ℕ) × ℕ => p.1.2) := Computable.snd.comp Computable.fst
  have hb : Computable (fun p : (ℕ × List ℕ) × ℕ => p.2) := Computable.snd
  have hls : Computable (fun p : (ℕ × List ℕ) × ℕ => l p.1.1) := hl_comp.comp hs
  have hgetLast : Primrec (fun L : List ℕ => L.getLastD 0) := by
    have h := Primrec.list_foldl Primrec.id (const 0) (snd.comp snd).to₂
    refine h.of_eq fun L => ?_
    clear h
    change List.foldl (fun _ b => b) 0 L = L.getLastD 0
    have hgen : ∀ (d : ℕ) (L : List ℕ), List.foldl (fun _ b => b) d L = L.getLastD d := by
      intro d L; induction L generalizing d with
      | nil => rfl
      | cons x xs ih2 => simp only [List.foldl_cons, List.getLastD_cons]; exact ih2 x
    exact hgen 0 L
  have hallP : Computable (fun p : (ℕ × List ℕ) × ℕ => p.1.2.all (fun q => isPowMod p.2 (l p.1.1) q)) := by
    have hallL : Primrec (fun L : List Bool => L.all id) := by
      have h := Primrec.list_foldr Primrec.id (const true)
        (Primrec.and.comp (fst.comp snd) (snd.comp snd)).to₂
      refine h.of_eq fun L => ?_
      clear h
      change List.foldr (· && ·) true L = L.all id
      induction L with
      | nil => rfl
      | cons a t ih => simp [List.foldr_cons, ih]
    have hmap : Computable (fun p : (ℕ × List ℕ) × ℕ => p.1.2.map (fun q => isPowMod p.2 (l p.1.1) q)) :=
      computable_list_map hSL
        (computable_isPowMod (hb.comp Computable.fst) (hls.comp Computable.fst) Computable.snd)
    exact (hallL.to_comp.comp hmap).of_eq fun p => by simp [List.all_map]
  exact computablePred_and (computablePred_comp (primrecPred_to_comp primrec_isPrime) hb)
    (computablePred_and (computablePred_comp (primrecPred_to_comp Primrec.nat_lt) (Computable.pair (hgetLast.to_comp.comp hSL) hb))
      (computablePred_and (computable_eq (Primrec.nat_mod.to_comp.comp hb hls) (Computable.const 1))
        (computablePred_and (computable_eq (computable_isPowMod hb hls (Computable.const 2))
          (Computable.const false))
        (computable_eq hallP (Computable.const true)))))

private def okB_total_fn (l : ℕ → ℕ) (p : (ℕ × List ℕ) × ℕ) : Prop :=
  if p.1.2.all isOddPrimeB = true then okB_fn l p else p.2 = 0

private lemma computablePred_okB_total {l : ℕ → ℕ} (hl_comp : Computable l) :
    ComputablePred (okB_total_fn l) := by
  classical
  have hokB_comp := computablePred_okB hl_comp
  have hallL : Primrec (fun L : List Bool => L.all id) := by
    have h := Primrec.list_foldr Primrec.id (const true)
      (Primrec.and.comp (fst.comp snd) (snd.comp snd)).to₂
    refine h.of_eq fun L => ?_
    clear h
    change List.foldr (· && ·) true L = L.all id
    induction L with
    | nil => rfl
    | cons a t ih => simp [List.foldr_cons, ih]
  have hchk_prim : Primrec (fun L : List ℕ => L.all isOddPrimeB) :=
    (hallL.comp (Primrec.list_map Primrec.id (primrec_isOddPrimeB.comp snd).to₂)).of_eq fun L => by
      simp [List.all_map]
  have hchk : ComputablePred (fun p : (ℕ × List ℕ) × ℕ => p.1.2.all isOddPrimeB = true) :=
    computable_eq (hchk_prim.to_comp.comp (Computable.snd.comp Computable.fst)) (Computable.const true)
  have hb0 : ComputablePred (fun p : (ℕ × List ℕ) × ℕ => p.2 = 0) :=
    computable_eq Computable.snd (Computable.const 0)
  exact computablePred_of_eq
    (computable_eq (computable_ite hchk hokB_comp.decide hb0.decide) (Computable.const true)) fun p => by
      dsimp only [okB_total_fn]
      split_ifs <;> simp

private def activeIdx_fn (W_stage : ℕ → ℕ → Bool) (s : ℕ) : List ℕ :=
  (List.range (s + 1)).filter (fun i => !W_stage s i)

private lemma primrec_activeIdx {W_stage : ℕ → ℕ → Bool} (hWs_prim : Primrec₂ W_stage) :
    Primrec (activeIdx_fn W_stage) := by
  have hr : Primrec List.range := by
    have hstep : Primrec₂ (fun (_ : Unit) (p : ℕ × List ℕ) => p.2 ++ [p.1]) :=
      Primrec.list_append.comp (snd.comp snd) (Primrec.list_cons.comp (fst.comp snd) (const []))
    exact ((Primrec.nat_rec (const ([] : List ℕ)) hstep).comp (const ()) Primrec.id).of_eq fun n => by
      induction n with
      | zero => rfl
      | succ k ih => rw [List.range_succ, ← ih]; rfl
  have hfilt : Primrec (fun s : ℕ => (List.range (s + 1)).foldr (fun i acc => if !W_stage s i then i :: acc else acc) []) :=
    Primrec.list_foldr (hr.comp Primrec.succ) (const ([] : List ℕ))
      (Primrec.ite (Primrec.eq.comp (Primrec.not.comp (hWs_prim.comp fst (fst.comp snd))) (const true))
        (Primrec.list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)).to₂
  refine hfilt.of_eq fun s => ?_
  clear hfilt
  have hgen : ∀ (L : List ℕ) (p : ℕ → Bool),
      L.foldr (fun i acc => if p i then i :: acc else acc) [] = L.filter p := by
    intro L p
    induction L with
    | nil => rfl
    | cons a t ih => cases hp : p a <;> simp [List.foldr_cons, hp, ih]
  exact hgen (List.range (s + 1)) (fun i => !W_stage s i)

private def reqAt_fn (s : ℕ) : Option Req := Encodable.decode (α := Req) (Nat.unpair s).1

private lemma primrec_reqAt : Primrec reqAt_fn :=
  Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)

private def reqReady_fn (l : ℕ → ℕ) (activeIdx : ℕ → List ℕ) (validReqB : Req → Bool)
    (p : ℕ × List ℕ) : Bool :=
  let s := p.1
  let bList' := p.2
  match reqAt_fn s with
  | none => false
  | some req =>
    validReqB req &&
    (activeIdx s).all (fun i =>
      (HMod.hMod (reqM req) (bList'.getD i 0) != 0) ||
      isPowModInt (bList'.getD i 0) (l i) (reqNorm req []))

private lemma computable_reqReady {l : ℕ → ℕ} (hl_comp : Computable l)
    {activeIdx : ℕ → List ℕ} (hactiveIdx_prim : Primrec activeIdx)
    {validReqB : Req → Bool} (hvalidReqB_prim : Primrec validReqB) :
    Computable (reqReady_fn l activeIdx validReqB) := by
  have hreqM_prim : Primrec reqM := by
    have htoNat : Primrec (fun z : ℤ => z.toNat) := by
      have h := Primrec.ite
        (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.encode (α := ℤ)) (const 2)) (const 0))
        (Primrec.nat_div.comp (Primrec.encode (α := ℤ)) (const 2))
        (const 0)
      refine h.of_eq fun z => ?_
      cases z with
      | ofNat n =>
        change (if HMod.hMod (2 * n) 2 = 0 then (2 * n) / 2 else 0) = (Int.ofNat n).toNat
        rw [Nat.mul_mod_right, ite_eq_left rfl, Nat.mul_div_cancel_left _ (by decide)]
        rfl
      | negSucc n =>
        change (if HMod.hMod (2 * n + 1) 2 = 0 then (2 * n + 1) / 2 else 0) = (Int.negSucc n).toNat
        have hmod : HMod.hMod (2 * n + 1) 2 ≠ 0 := by omega
        rw [ite_eq_right (fun h => absurd h hmod)]
        rfl
    have hgetDZ : Primrec₂ (fun (L : List ℤ) (i : ℕ) => L.getD i 0) :=
      (Primrec.option_casesOn Primrec.list_getElem? (const (0 : ℤ)) snd.to₂).of_eq fun p => by
        cases h : p.1[p.2]? <;> simp [h]
    have hgetDLZ : Primrec₂ (fun (L : List (List ℤ)) (i : ℕ) => L.getD i []) :=
      (Primrec.option_casesOn Primrec.list_getElem? (const ([] : List ℤ)) snd.to₂).of_eq fun p => by
        cases h : p.1[p.2]? <;> simp [h]
    have hmInt : Primrec reqMInt :=
      hgetDZ.comp (hgetDLZ.comp Primrec.id (const 1)) (const 3)
    exact htoNat.comp hmInt
  have hsome : Computable₂ (fun (p : ℕ × List ℕ) (req : Req) =>
      validReqB req &&
      (activeIdx p.1).all (fun i =>
        (HMod.hMod (reqM req) (p.2.getD i 0) != 0) ||
        isPowModInt (p.2.getD i 0) (l i) (reqNorm req []))) := by
    have h1 : Computable (fun q : (ℕ × List ℕ) × Req => validReqB q.2) :=
      hvalidReqB_prim.to_comp.comp Computable.snd
    have harg : Computable (fun q : (ℕ × List ℕ) × Req => (q.1, (reqM q.2, reqNorm q.2 []))) :=
      Computable.pair Computable.fst
        (Computable.pair (hreqM_prim.to_comp.comp Computable.snd)
          (primrec_reqNorm.to_comp.comp Computable.snd (Computable.const [])))
    have h2 : Computable (fun q : (ℕ × List ℕ) × Req =>
        (activeIdx q.1.1).all (fun i =>
          (HMod.hMod (reqM q.2) (q.1.2.getD i 0) != 0) ||
          isPowModInt (q.1.2.getD i 0) (l i) (reqNorm q.2 []))) :=
      (Computable.comp (computable_reqReady_all hl_comp hactiveIdx_prim) harg).of_eq fun _ => rfl
    exact Primrec.and.to_comp.comp h1 h2
  exact (Computable.option_casesOn (primrec_reqAt.to_comp.comp Computable.fst)
    (Computable.const false) hsome).of_eq fun p => by
      cases h : reqAt_fn p.1 <;> simp [reqReady_fn, h]

private def okQ_fn (B : ℕ → ℕ) (l : ℕ → ℕ) (activeIdx : ℕ → List ℕ) (validReqB : Req → Bool)
    (p : (ℕ × List ℕ) × ℕ) : Prop :=
  let s := p.1.1
  let bList' := p.1.2
  let code := p.2
  let q := (Nat.unpair code).1
  let zOpt := Encodable.decode (α := List ℤ) (Nat.unpair code).2
  q.Prime ∧ Odd q ∧ bList'.getD s 0 < q ∧ 2 ^ (s + 1) < q ∧ s + 1 ≤ B q ∧
    (activeIdx s).all (fun i => isPowMod (bList'.getD i 0) (l i) q) = true ∧
    if reqReady_fn l activeIdx validReqB (s, bList') = true then
      match reqAt_fn s, zOpt with
      | some req, some zVec => reqNorm req zVec = (q : ℤ)
      | _, _ => False
    else True

private lemma computablePred_okQ {B : ℕ → ℕ} (hB_comp : Computable B)
    {l : ℕ → ℕ} (hl_comp : Computable l)
    {activeIdx : ℕ → List ℕ} (hactiveIdx_prim : Primrec activeIdx)
    {validReqB : Req → Bool} (hvalidReqB_prim : Primrec validReqB) :
    ComputablePred (okQ_fn B l activeIdx validReqB) := by
  have hreqReady_comp := computable_reqReady hl_comp hactiveIdx_prim hvalidReqB_prim
  have hallL : Primrec (fun L : List Bool => L.all id) := by
    have h := Primrec.list_foldr Primrec.id (const true)
      (Primrec.and.comp (fst.comp snd) (snd.comp snd)).to₂
    refine h.of_eq fun L => ?_
    clear h
    change List.foldr (· && ·) true L = L.all id
    induction L with
    | nil => rfl
    | cons a t ih => simp [List.foldr_cons, ih]
  have hgetD : Primrec₂ (fun (L : List ℕ) (i : ℕ) => L.getD i 0) :=
    (Primrec.option_casesOn Primrec.list_getElem? (const 0) snd.to₂).of_eq fun p => by
      cases h : p.1[p.2]? <;> simp [h]
  have hs : Computable (fun p : (ℕ × List ℕ) × ℕ => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hq : Computable (fun p : (ℕ × List ℕ) × ℕ => (Nat.unpair p.2).1) :=
    (Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd
  have hzOpt : Computable (fun p : (ℕ × List ℕ) × ℕ => Encodable.decode (α := List ℤ) (Nat.unpair p.2).2) :=
    (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair)).to_comp.comp Computable.snd
  have hpow2 : Primrec (fun s : ℕ => 2 ^ (s + 1)) :=
    (primrec_natPow.comp (const 2) Primrec.succ).of_eq fun _ => rfl
  have hallQ : ComputablePred (fun p : (ℕ × List ℕ) × ℕ =>
      (activeIdx p.1.1).all (fun i => isPowMod (p.1.2.getD i 0) (l i) (Nat.unpair p.2).1) = true) := by
    have hact_p : Computable (fun p : (ℕ × List ℕ) × ℕ => activeIdx p.1.1) :=
      hactiveIdx_prim.to_comp.comp (Computable.fst.comp Computable.fst)
    have hbody_q : Computable (fun t : ((ℕ × List ℕ) × ℕ) × ℕ =>
        isPowMod (t.1.1.2.getD t.2 0) (l t.2) (Nat.unpair t.1.2).1) :=
      computable_isPowMod
        (hgetD.to_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd)
        (hl_comp.comp Computable.snd) (hq.comp Computable.fst)
    have hmap : Computable (fun p : (ℕ × List ℕ) × ℕ =>
        (activeIdx p.1.1).map (fun i => isPowMod (p.1.2.getD i 0) (l i) (Nat.unpair p.2).1)) :=
      (computable_list_map hact_p hbody_q).of_eq fun _ => rfl
    exact computablePred_of_eq (computable_eq (hallL.to_comp.comp hmap) (Computable.const true)) fun p => by
      simp [List.all_map]
  have hintCast : Primrec (fun n : ℕ => (n : ℤ)) := by
    have h := Primrec.nat_rec (f := fun _ : Unit => (0 : ℤ))
      (g := fun _ p => p.2 + 1) (const (0 : ℤ))
      (HilbertSingularDecisionAux.primrec_int_add.comp (snd.comp snd) (const (1 : ℤ))).to₂
    refine (h.comp (const ()) Primrec.id).of_eq fun n => ?_
    clear h
    change Nat.rec (0 : ℤ) (fun _ ih => ih + 1) n = (n : ℤ)
    induction n with
    | zero => rfl
    | succ k ih => simp [ih]
  have hmatch : Computable (fun p : (ℕ × List ℕ) × ℕ =>
      match reqAt_fn p.1.1, Encodable.decode (α := List ℤ) (Nat.unpair p.2).2 with
      | some req, some zVec => decide (reqNorm req zVec = ((Nat.unpair p.2).1 : ℤ))
      | _, _ => false) := by
    have hinner : Computable₂ (fun (p : (ℕ × List ℕ) × ℕ) (req : Req) =>
        match Encodable.decode (α := List ℤ) (Nat.unpair p.2).2 with
        | none => false
        | some zVec => decide (reqNorm req zVec = ((Nat.unpair p.2).1 : ℤ))) :=
      (Computable.option_casesOn (hzOpt.comp Computable.fst) (Computable.const false)
        (computable_eq
          (primrec_reqNorm.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
          (hintCast.to_comp.comp (hq.comp (Computable.fst.comp Computable.fst)))).decide.to₂).of_eq fun q => by
            cases h : Encodable.decode (α := List ℤ) (Nat.unpair q.1.2).2 with
            | none => rw [Denumerable.decode_eq_ofNat] at h; cases h
            | some v => rw [Denumerable.decode_eq_ofNat] at h; cases h; simp
    exact (Computable.option_casesOn (primrec_reqAt.to_comp.comp (Computable.fst.comp Computable.fst))
      (Computable.const false) hinner).of_eq fun p => by
        cases h1 : reqAt_fn p.1.1 <;> cases h2 : Encodable.decode (α := List ℤ) (Nat.unpair p.2).2 <;> simp [h1, h2]
  have hbranch : ComputablePred (fun p : (ℕ × List ℕ) × ℕ =>
      if reqReady_fn l activeIdx validReqB (p.1.1, p.1.2) = true then
        match reqAt_fn p.1.1, Encodable.decode (α := List ℤ) (Nat.unpair p.2).2 with
        | some req, some zVec => reqNorm req zVec = ((Nat.unpair p.2).1 : ℤ)
        | _, _ => False
      else True) := by
    have hite := computable_ite
      (computable_eq (hreqReady_comp.comp Computable.fst) (Computable.const true))
      hmatch (Computable.const true)
    exact computablePred_of_eq (computable_eq hite (Computable.const true)) fun p => by
      split_ifs with h
      · cases h1 : reqAt_fn p.1.1 <;> cases h2 : Encodable.decode (α := List ℤ) (Nat.unpair p.2).2 <;> simp [h1, h2]
      · simp
  exact computablePred_and (computablePred_comp (primrecPred_to_comp primrec_isPrime) hq)
    (computablePred_and (computablePred_comp (primrecPred_to_comp primrec_odd) hq)
      (computablePred_and (computablePred_comp (primrecPred_to_comp Primrec.nat_lt)
        (Computable.pair (hgetD.to_comp.comp (Computable.snd.comp Computable.fst) hs) hq))
        (computablePred_and (computablePred_comp (primrecPred_to_comp Primrec.nat_lt)
          (Computable.pair (hpow2.to_comp.comp hs) hq))
          (computablePred_and (computablePred_comp (primrecPred_to_comp Primrec.nat_le)
            (Computable.pair (Computable.succ.comp hs) (hB_comp.comp hq)))
            (computablePred_and hallQ hbranch)))))

private def okQ_total_fn (B : ℕ → ℕ) (l : ℕ → ℕ) (activeIdx : ℕ → List ℕ) (validReqB : Req → Bool)
    (p : (ℕ × List ℕ) × ℕ) : Prop :=
  if (activeIdx p.1.1).all (fun i => isPrimeB (p.1.2.getD i 0)) = true then
    okQ_fn B l activeIdx validReqB p
  else p.2 = 0

private lemma computablePred_okQ_total {B : ℕ → ℕ} (hB_comp : Computable B)
    {l : ℕ → ℕ} (hl_comp : Computable l)
    {activeIdx : ℕ → List ℕ} (hactiveIdx_prim : Primrec activeIdx)
    {validReqB : Req → Bool} (hvalidReqB_prim : Primrec validReqB) :
    ComputablePred (okQ_total_fn B l activeIdx validReqB) := by
  classical
  have hokQ_comp := computablePred_okQ hB_comp hl_comp hactiveIdx_prim hvalidReqB_prim
  have hallL : Primrec (fun L : List Bool => L.all id) := by
    have h := Primrec.list_foldr Primrec.id (const true)
      (Primrec.and.comp (fst.comp snd) (snd.comp snd)).to₂
    refine h.of_eq fun L => ?_
    clear h
    change List.foldr (· && ·) true L = L.all id
    induction L with
    | nil => rfl
    | cons a t ih => simp [List.foldr_cons, ih]
  have hgetD : Primrec₂ (fun (L : List ℕ) (i : ℕ) => L.getD i 0) :=
    (Primrec.option_casesOn Primrec.list_getElem? (const 0) snd.to₂).of_eq fun p => by
      cases h : p.1[p.2]? <;> simp [h]
  have hchk_prim : Primrec (fun p : (ℕ × List ℕ) × ℕ =>
      (activeIdx p.1.1).all (fun i => isPrimeB (p.1.2.getD i 0))) :=
    (hallL.comp (Primrec.list_map (hactiveIdx_prim.comp (fst.comp fst))
      (primrec_isPrimeB.comp (hgetD.comp (snd.comp (fst.comp fst)) snd)).to₂)).of_eq fun p => by
        simp [List.all_map]
  have hchk : ComputablePred (fun p : (ℕ × List ℕ) × ℕ =>
      (activeIdx p.1.1).all (fun i => isPrimeB (p.1.2.getD i 0)) = true) :=
    computable_eq hchk_prim.to_comp (Computable.const true)
  have hcode0 : ComputablePred (fun p : (ℕ × List ℕ) × ℕ => p.2 = 0) :=
    computable_eq Computable.snd (Computable.const 0)
  exact computablePred_of_eq
    (computable_eq (computable_ite hchk hokQ_comp.decide hcode0.decide) (Computable.const true)) fun p => by
      dsimp only [okQ_total_fn]
      split_ifs <;> simp

private lemma computable_range_mem {qseq : ℕ → ℕ} (hq_comp : Computable qseq)
    (hq_mono : StrictMono qseq) :
    ComputablePred (fun q : ℕ => q ∈ Set.range qseq) := by
  have hr : Primrec List.range := by
    have hstep : Primrec₂ (fun (_ : Unit) (p : ℕ × List ℕ) => p.2 ++ [p.1]) :=
      Primrec.list_append.comp (snd.comp snd) (Primrec.list_cons.comp (fst.comp snd) (const []))
    exact ((Primrec.nat_rec (const ([] : List ℕ)) hstep).comp (const ()) Primrec.id).of_eq fun n => by
      induction n with
      | zero => rfl
      | succ k ih => rw [List.range_succ, ← ih]; rfl
  have hany : Primrec (fun L : List Bool => L.any id) := by
    have h := Primrec.list_foldr Primrec.id (const false)
      (Primrec.or.comp (fst.comp snd) (snd.comp snd)).to₂
    refine h.of_eq fun L => ?_
    clear h
    change List.foldr (· || ·) false L = L.any id
    induction L with
    | nil => rfl
    | cons a t ih => simp [List.foldr_cons, ih]
  have hrange : Computable (fun q : ℕ => List.range (q + 1)) :=
    hr.to_comp.comp Computable.succ
  have hbody_s : Computable (fun p : ℕ × ℕ => decide (qseq p.2 = p.1)) :=
    (computable_eq (hq_comp.comp Computable.snd) Computable.fst).decide
  have hdec : Computable (fun q : ℕ => ((List.range (q + 1)).map (fun i => decide (qseq i = q))).any id) :=
    hany.to_comp.comp (computable_list_map hrange hbody_s)
  exact computablePred_of_eq (computable_eq hdec (Computable.const true)) fun q => by
    simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp_def, id_eq,
      decide_eq_true_eq, Set.mem_range]
    constructor
    · rintro ⟨i, _, hi⟩; exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, Nat.lt_succ_of_le (hq_mono.id_le i), rfl⟩

private lemma card_le_B_of_strictMono {qseq B : ℕ → ℕ}
    (hq_mono : StrictMono qseq) (hB_mono : Monotone B)
    (hq_B : ∀ s, s + 1 ≤ B (qseq s)) (x : ℕ) :
    Nat.card {q : ℕ // q ∈ Set.range qseq ∧ q ≤ x} ≤ B x := by
  classical
  let I : Finset ℕ := (Finset.range (x + 1)).filter fun i => qseq i ≤ x
  by_cases hI : I.Nonempty
  · let k := I.max' hI
    have hk_mem : k ∈ I := Finset.max'_mem I hI
    have hk_le : qseq k ≤ x := (Finset.mem_filter.mp hk_mem).2
    have hk_max : ∀ i, qseq i ≤ x → i ≤ k := fun i hi => by
      have hiI : i ∈ I := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (hq_mono.id_le i) hi)), hi⟩
      exact Finset.le_max' I i hiI
    let f : {q : ℕ // q ∈ Set.range qseq ∧ q ≤ x} → Fin (k + 1) := fun q =>
      ⟨Classical.choose q.2.1,
        Nat.lt_succ_of_le (hk_max _ (by rw [Classical.choose_spec q.2.1]; exact q.2.2))⟩
    have hf_inj : Function.Injective f := fun q1 q2 h => by
      have hidx : Classical.choose q1.2.1 = Classical.choose q2.2.1 := congrArg Fin.val h
      apply Subtype.ext
      rw [← Classical.choose_spec q1.2.1, ← Classical.choose_spec q2.2.1, hidx]
    have hcard_le : Nat.card {q : ℕ // q ∈ Set.range qseq ∧ q ≤ x} ≤ Nat.card (Fin (k + 1)) :=
      Nat.card_le_card_of_injective f hf_inj
    rw [Nat.card_eq_fintype_card (α := Fin (k + 1)), Fintype.card_fin] at hcard_le
    exact le_trans hcard_le (le_trans (hq_B k) (hB_mono hk_le))
  · have hno : ∀ q : {q : ℕ // q ∈ Set.range qseq ∧ q ≤ x}, False := fun ⟨q, ⟨i, hi⟩, hqx⟩ => by
      have hiI : i ∈ I := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (hq_mono.id_le i) (hi.symm ▸ hqx))), hi.symm ▸ hqx⟩
      exact hI ⟨i, hiI⟩
    have hcard_le : Nat.card {q : ℕ // q ∈ Set.range qseq ∧ q ≤ x} ≤ Nat.card (Fin 0) :=
      Nat.card_le_card_of_injective (fun q => (hno q).elim) (fun q => (hno q).elim)
    rw [Nat.card_eq_fintype_card (α := Fin 0), Fintype.card_fin] at hcard_le
    omega

private lemma summable_rpow_of_pow_lt {qseq : ℕ → ℕ}
    (hq_mono : StrictMono qseq) (hq_pow : ∀ s, 2 ^ (s + 1) < qseq s)
    (η : ℝ) (hη : 0 < η) :
    Summable (fun q : Set.range qseq => ((q.val : ℝ) ^ (-η))) := by
  let e : ℕ ≃ Set.range qseq :=
    Equiv.ofBijective (fun s => ⟨qseq s, ⟨s, rfl⟩⟩)
      ⟨fun _ _ h => hq_mono.injective (congrArg Subtype.val h),
       fun ⟨_, ⟨s, hs⟩⟩ => ⟨s, Subtype.ext hs⟩⟩
  rw [← e.summable_iff]
  let r : ℝ := (2 : ℝ) ^ (-η)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hη)
  have hgeom : Summable (fun s : ℕ => r ^ s) := summable_geometric_of_lt_one hr_nonneg hr_lt
  refine Summable.of_nonneg_of_le (fun s => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun s => ?_) hgeom
  have h2s : (2 : ℝ) ^ s ≤ (qseq s : ℝ) := by
    have h1 : 2 ^ s ≤ qseq s := le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ s)) (hq_pow s).le
    exact_mod_cast h1
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  calc ((qseq s : ℝ) ^ (-η))
      ≤ ((2 : ℝ) ^ s) ^ (-η) := Real.rpow_le_rpow_of_nonpos h2s_pos h2s (le_of_lt (neg_lt_zero.mpr hη))
    _ = ((2 : ℝ) ^ (-η)) ^ s := by
        rw [← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_mul (by norm_num),
          mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]

end PrimeSparseSupply

/-! ## Section 4: Main Dovetailing Construction & Theorem -/

section MainTheorem

open PrimeSparseSupply Primrec

theorem Conjectures.CenterManuscripts.PrimeSparseSupply : (by
  classical
  exact ∀ B : ℕ → ℕ, Computable B → Monotone B → (∀ n, ∃ x, n ≤ B x) → let l := fun i : ℕ => Nat.nth Nat.Prime (i+1); ∀ W : ℕ → Prop, REPred W → Set.Infinite {i | ¬ W i} → ∃ (b : ℕ → ℕ) (S : Set ℕ), Computable b ∧ StrictMono b ∧ ComputablePred (fun q => q ∈ S) ∧ S.Infinite ∧ (∀ i, Nat.Prime (b i) ∧ b i % l i = 1 ∧ b i ∉ S ∧ ¬ ∃ x : ZMod (b i), x^(l i) = 2) ∧ (∀ q ∈ S, Nat.Prime q ∧ Odd q ∧ ∀ i, ¬ W i → ∃ x : ZMod (b i), x^(l i) = q) ∧ (∀ x : ℕ, Nat.card {q : ℕ // q ∈ S ∧ q ≤ x} ≤ B x) ∧ (∀ η : ℝ, 0 < η → Summable (fun q : S => ((q.val : ℝ)^(-η)))) ∧ ∀ (K : Type) [Field K] [NumberField K] (O : Subalgebra ℤ K), Module.Finite ℤ O → (∀ x : K, ∃ d : ℕ, 0 < d ∧ (d:K)*x ∈ O) → ∀ (m : ℕ), 0 < m → ∀ a : K, a ∈ O → (∃ u ∈ O, ∃ z ∈ O, a*u = 1+m*z) → (∀ i, ¬ W i → b i ∣ m → ∃ v : ℤ, (Algebra.norm ℚ a) = v ∧ ∃ x : ZMod (b i), x^(l i) = v) → Set.Infinite {q : ℕ | q ∈ S ∧ ∃ z ∈ O, Algebra.norm ℚ (a+m*z) = q}) := by
  classical
  intro B hB_comp hB_mono hB_unb l W hW _hW_inf
  obtain ⟨W_stage, hWs_prim, hWs_iff, hWs_mono⟩ := exists_stage_enum hW
  obtain ⟨validReqB, hvalidReqB_prim, hvalidReqB_iff⟩ := exists_validReqB
  have hl_comp : Computable l := computable_nth_prime.comp (Computable.succ)
  have hl_prime : ∀ i, (l i).Prime := fun i => Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (i + 1)
  have hl_odd : ∀ i, Odd (l i) := fun i => by
    have hgt2 : 2 < l i := by
      rw [← Nat.nth_prime_zero_eq_two]
      exact Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.succ_pos i)
    exact (hl_prime i).odd_of_ne_two (by omega)
  -- Step 1 of stage `s`: given `(s, SList)`, pick `b_s > SList.getLastD 0`.
  let okB := okB_fn l
  have hex_B : ∀ (p : ℕ × List ℕ), (∀ q ∈ p.2, q.Prime ∧ Odd q) → ∃ b, okB (p, b) := by
    rintro ⟨s, SList⟩ hSL
    obtain ⟨b, hb_prime, hb_gt, hb_mod, hb_no2, hb_pow⟩ :=
      exists_kummer_prime (hl_prime s) (hl_odd s) SList.toFinset
        (fun q hq => hSL q (List.mem_toFinset.mp hq)) (SList.getLastD 0)
    refine ⟨b, hb_prime, hb_gt, hb_mod, ?_, ?_⟩
    · by_contra htrue
      have h1 : isPowMod b (l s) 2 = true := Bool.eq_true_of_not_eq_false htrue
      exact hb_no2 ((isPowMod_iff hb_prime.pos).mp h1)
    · rw [List.all_eq_true]
      intro q hq
      exact (isPowMod_iff hb_prime.pos).mpr (hb_pow q (List.mem_toFinset.mpr hq))
  let okB_total := okB_total_fn l
  have hokB_total_comp : ComputablePred okB_total := computablePred_okB_total hl_comp
  have hex_B_total : ∀ p : ℕ × List ℕ, ∃ b, okB_total (p, b) := fun p => by
    dsimp only [okB_total, okB_total_fn]
    by_cases h : p.2.all isOddPrimeB = true
    · simp only [h, ↓reduceIte]
      exact hex_B p (fun q hq => by simpa [isOddPrimeB] using (List.all_eq_true.mp h q hq))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨0, rfl⟩
  let pickB : ℕ × List ℕ → ℕ := fun p => Nat.find (hex_B_total p)
  have hpickB_comp : Computable pickB := computable_nat_find hokB_total_comp hex_B_total
  -- Step 2 of stage `s`: given `(s, bList')`, pick `q_s > bList'.getD s 0`.
  let activeIdx := activeIdx_fn W_stage
  let reqAt := reqAt_fn
  let reqReady := reqReady_fn l activeIdx validReqB
  let okQ := okQ_fn B l activeIdx validReqB
  have hex_Q : ∀ (p : ℕ × List ℕ), (∀ i ∈ activeIdx p.1, (p.2.getD i 0).Prime) → ∃ code, okQ (p, code) := by
    rintro ⟨s, bList'⟩ hb_prime
    let F : List (ℕ × ℕ) := (activeIdx s).map fun i => (bList'.getD i 0, l i)
    have hF_prime : ∀ pr ∈ F, pr.1.Prime := by
      intro pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hpr
      exact hb_prime i hi
    obtain ⟨x₀, hx₀⟩ := hB_unb (s + 1)
    let N : ℕ := max (max (bList'.getD s 0) (2 ^ (s + 1))) x₀
    by_cases hready : reqReady (s, bList') = true
    · cases hreq : reqAt s with
      | none => simp [reqReady, reqReady_fn, reqAt, hreq] at hready
      | some req =>
        have hready' := hready
        simp only [reqReady, reqReady_fn, reqAt, hreq, Bool.and_eq_true, hvalidReqB_iff, List.all_eq_true,
          Bool.or_eq_true, bne_iff_ne] at hready'
        obtain ⟨hvalid, hcond_all⟩ := hready'
        obtain ⟨K, _, _, O, a, hO_fin, hO_full, hm_pos, haO, ha_cop, hnorm_a, hsurj⟩ :=
          req_realize req hvalid
        have hF_cond : ∀ pr ∈ F, pr.1 ∣ reqM req →
            ∃ v : ℤ, Algebra.norm ℚ a = v ∧ ∃ x : ZMod pr.1, x ^ pr.2 = v := by
          intro pr hpr hdvd
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hpr
          rcases hcond_all i hi with hne | hpow
          · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hne
          · refine ⟨reqNorm req [], hnorm_a, (isPowModInt_iff (hb_prime i hi).pos _).mp hpow⟩
        obtain ⟨q, z, hq_prime, hq_odd, hq_gt, hzO, hq_norm, hq_pow⟩ :=
          exists_prime_norm_in_order O hO_fin hO_full (reqM req) hm_pos a haO ha_cop F hF_prime hF_cond N
        obtain ⟨zVec, hzVec_norm⟩ := hsurj z hzO
        have hq_eq_norm : reqNorm req zVec = (q : ℤ) := by
          have h1 : (reqNorm req zVec : ℚ) = (q : ℚ) := hzVec_norm.symm.trans hq_norm
          exact_mod_cast h1
        refine ⟨Nat.pair q (Encodable.encode zVec), ?_⟩
        dsimp only [okQ, okQ_fn]
        rw [Nat.unpair_pair, Encodable.encodek]
        refine ⟨hq_prime, hq_odd, lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hq_gt,
          lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hq_gt,
          le_trans hx₀ (hB_mono (le_trans (le_max_right _ _) hq_gt.le)), ?_, ?_⟩
        · rw [List.all_eq_true]
          intro i hi
          exact (isPowMod_iff (hb_prime i hi).pos).mpr (hq_pow (bList'.getD i 0, l i) (List.mem_map_of_mem hi))
        · rw [ite_eq_left hready]
          dsimp only [reqAt] at hreq
          rw [hreq]
          exact hq_eq_norm
    · obtain ⟨q, hq_prime, hq_odd, hq_gt, hq_pow⟩ :=
        exists_fallback_prime F hF_prime N
      refine ⟨Nat.pair q 0, ?_⟩
      dsimp only [okQ, okQ_fn]
      rw [Nat.unpair_pair]
      refine ⟨hq_prime, hq_odd, lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hq_gt,
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hq_gt,
        le_trans hx₀ (hB_mono (le_trans (le_max_right _ _) hq_gt.le)), ?_,
        by rw [ite_eq_right (fun h => absurd h hready)]; trivial⟩
      rw [List.all_eq_true]
      intro i hi
      exact (isPowMod_iff (hb_prime i hi).pos).mpr (hq_pow (bList'.getD i 0, l i) (List.mem_map_of_mem hi))
  let okQ_total := okQ_total_fn B l activeIdx validReqB
  have hokQ_total_comp : ComputablePred okQ_total :=
    computablePred_okQ_total hB_comp hl_comp (primrec_activeIdx hWs_prim) hvalidReqB_prim
  have hex_Q_total : ∀ p : ℕ × List ℕ, ∃ code, okQ_total (p, code) := fun p => by
    dsimp only [okQ_total, okQ_total_fn]
    by_cases h : (activeIdx p.1).all (fun i => isPrimeB (p.2.getD i 0)) = true
    · simp only [h, ↓reduceIte]
      exact hex_Q p (fun i hi => by simpa [isPrimeB] using (List.all_eq_true.mp h i hi))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨0, rfl⟩
  let pickQCode : ℕ × List ℕ → ℕ := fun p => Nat.find (hex_Q_total p)
  have hpickQCode_comp : Computable pickQCode := computable_nat_find hokQ_total_comp hex_Q_total
  -- Stage state `st s = (bList, SList)` with `bList.length = s`, `SList.length = s`.
  let step : ℕ × (List ℕ × List ℕ) → List ℕ × List ℕ := fun p =>
    let s := p.1
    let bList := p.2.1
    let SList := p.2.2
    let bs := pickB (s, SList)
    let bList' := bList ++ [bs]
    let qs := (Nat.unpair (pickQCode (s, bList'))).1
    (bList', SList ++ [qs])
  have hstep_comp : Computable step := by
    have hs : Computable (fun p : ℕ × (List ℕ × List ℕ) => p.1) := Computable.fst
    have hbL : Computable (fun p : ℕ × (List ℕ × List ℕ) => p.2.1) := Computable.fst.comp Computable.snd
    have hSL : Computable (fun p : ℕ × (List ℕ × List ℕ) => p.2.2) := Computable.snd.comp Computable.snd
    have hbs : Computable (fun p : ℕ × (List ℕ × List ℕ) => pickB (p.1, p.2.2)) :=
      hpickB_comp.comp (Computable.pair hs hSL)
    have hbL' : Computable (fun p : ℕ × (List ℕ × List ℕ) => p.2.1 ++ [pickB (p.1, p.2.2)]) :=
      Primrec.list_append.to_comp.comp hbL (Primrec.list_cons.to_comp.comp hbs (Computable.const []))
    have hqs : Computable (fun p : ℕ × (List ℕ × List ℕ) =>
        (Nat.unpair (pickQCode (p.1, p.2.1 ++ [pickB (p.1, p.2.2)]))).1) :=
      (Primrec.fst.comp Primrec.unpair).to_comp.comp (hpickQCode_comp.comp (Computable.pair hs hbL'))
    have hSL' : Computable (fun p : ℕ × (List ℕ × List ℕ) =>
        p.2.2 ++ [(Nat.unpair (pickQCode (p.1, p.2.1 ++ [pickB (p.1, p.2.2)]))).1]) :=
      Primrec.list_append.to_comp.comp hSL (Primrec.list_cons.to_comp.comp hqs (Computable.const []))
    exact Computable.pair hbL' hSL'
  let st : ℕ → List ℕ × List ℕ := fun s => Nat.rec ([], []) (fun k acc => step (k, acc)) s
  have hst_comp : Computable st := by
    have h := Computable.nat_rec (f := fun s : ℕ => s) (g := fun _ : ℕ => (([] : List ℕ), ([] : List ℕ)))
      (h := fun (_ : ℕ) (p : ℕ × (List ℕ × List ℕ)) => step p)
      Computable.id (Computable.const (([] : List ℕ), ([] : List ℕ))) (hstep_comp.comp Computable.snd).to₂
    exact h.of_eq fun _ => rfl
  -- Invariants of `st s` by induction on `s`.
  have hst_inv : ∀ s : ℕ,
      (st s).1.length = s ∧ (st s).2.length = s ∧
      (∀ i < s, ((st s).1.getD i 0).Prime) ∧
      (∀ q ∈ (st s).2, q.Prime ∧ Odd q) ∧
      (∀ i < s, (st s).1.getD i 0 < (st s).2.getD i 0) ∧
      (∀ i, i + 1 < s → (st s).2.getD i 0 < (st s).1.getD (i + 1) 0) := by
    intro s
    induction s with
    | zero => simp [st]
    | succ k ih =>
      obtain ⟨hblen, hslen, hb_pr, hS_pr, hbq, hqb⟩ := ih
      change (step (k, st k)).1.length = k + 1 ∧ _
      dsimp only [step]
      set bs := pickB (k, (st k).2)
      set bList' := (st k).1 ++ [bs]
      set code := pickQCode (k, bList')
      set qs := (Nat.unpair code).1
      have hS_all : (st k).2.all isOddPrimeB = true := by
        rw [List.all_eq_true]; intro q hq; simpa [isOddPrimeB] using hS_pr q hq
      have hbs_spec : okB ((k, (st k).2), bs) := by
        have h := Nat.find_spec (hex_B_total (k, (st k).2))
        dsimp only [okB_total, okB_total_fn] at h
        rw [ite_eq_left hS_all] at h
        exact h
      have hbL'_len : bList'.length = k + 1 := by simp [bList', hblen]
      have hbL'_get : ∀ i < k + 1, bList'.getD i 0 = if i < k then (st k).1.getD i 0 else bs := by
        intro i hi
        simp only [bList', List.getD_eq_getElem?_getD]
        by_cases hik : i < k
        · rw [if_pos hik, List.getElem?_append_left (by omega)]
        · have hik_eq : i = k := by omega
          subst hik_eq
          rw [if_neg (lt_irrefl _), List.getElem?_append_right (by omega), hblen, Nat.sub_self]
          rfl
      have hbL'_pr : ∀ i < k + 1, (bList'.getD i 0).Prime := by
        intro i hi
        rw [hbL'_get i hi]
        split_ifs with hik
        · exact hb_pr i hik
        · exact hbs_spec.1
      have hact_all : (activeIdx k).all (fun i => isPrimeB (bList'.getD i 0)) = true := by
        rw [List.all_eq_true]; intro i hi
        have hik : i < k + 1 := List.mem_range.mp (List.mem_filter.mp hi).1
        simpa [isPrimeB] using hbL'_pr i hik
      have hcode_spec : okQ ((k, bList'), code) := by
        have h := Nat.find_spec (hex_Q_total (k, bList'))
        dsimp only [okQ_total, okQ_total_fn] at h
        rw [ite_eq_left hact_all] at h
        exact h
      have hSL'_get : ∀ i < k + 1, ((st k).2 ++ [qs]).getD i 0 = if i < k then (st k).2.getD i 0 else qs := by
        intro i hi
        simp only [List.getD_eq_getElem?_getD]
        by_cases hik : i < k
        · rw [if_pos hik, List.getElem?_append_left (by omega)]
        · have hik_eq : i = k := by omega
          subst hik_eq
          rw [if_neg (lt_irrefl _), List.getElem?_append_right (by omega), hslen, Nat.sub_self]
          rfl
      have hSL'_len : ((st k).2 ++ [qs]).length = k + 1 := by simp [hslen]
      refine ⟨hbL'_len, hSL'_len, hbL'_pr, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq1 | hq2
        · exact hS_pr q hq1
        · rw [List.mem_singleton.mp hq2]
          exact ⟨hcode_spec.1, hcode_spec.2.1⟩
      · intro i hi
        rw [hbL'_get i hi, hSL'_get i hi]
        split_ifs with hik
        · exact hbq i hik
        · have h1 := hcode_spec.2.2.1
          rw [hbL'_get k (Nat.lt_succ_self k), if_neg (lt_irrefl _)] at h1
          exact h1
      · intro i hi
        rw [hSL'_get i (by omega), hbL'_get (i + 1) hi, if_pos (by omega)]
        by_cases hik : i + 1 < k
        · rw [if_pos hik]; exact hqb i hik
        · have hik_eq : i + 1 = k := by omega
          rw [if_neg hik]
          have hlast : (st k).2.getLastD 0 = (st k).2.getD i 0 := by
            rw [list_getLastD_eq_getD_nat, hslen]
            have : k - 1 = i := by omega
            rw [this]
          rw [← hlast]
          exact hbs_spec.2.1
  -- Prefix stability of `st`.
  have hst_prefix : ∀ s s' : ℕ, s ≤ s' →
      (∀ i < s, (st s').1.getD i 0 = (st s).1.getD i 0) ∧
      (∀ i < s, (st s').2.getD i 0 = (st s).2.getD i 0) := by
    intro s s' hle
    induction hle with
    | refl => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | @step m hsm ih =>
      obtain ⟨hblen, hslen, _, _, _, _⟩ := hst_inv m
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · change ((st m).1 ++ [_]).getD i 0 = (st s).1.getD i 0
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hblen]; exact Nat.lt_of_lt_of_le hi hsm), ← List.getD_eq_getElem?_getD]
        exact ih.1 i hi
      · change ((st m).2 ++ [_]).getD i 0 = (st s).2.getD i 0
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hslen]; exact Nat.lt_of_lt_of_le hi hsm), ← List.getD_eq_getElem?_getD]
        exact ih.2 i hi
  -- Define `b`, `q`, `S`.
  let b : ℕ → ℕ := fun i => (st (i + 1)).1.getD i 0
  let qseq : ℕ → ℕ := fun i => (st (i + 1)).2.getD i 0
  let S : Set ℕ := Set.range qseq
  have hb_at : ∀ s i, i < s → (st s).1.getD i 0 = b i := fun s i his =>
    (hst_prefix (i + 1) s his).1 i (Nat.lt_succ_self i)
  have hq_at : ∀ s i, i < s → (st s).2.getD i 0 = qseq i := fun s i his =>
    (hst_prefix (i + 1) s his).2 i (Nat.lt_succ_self i)
  have hgetD_prim : Primrec₂ (fun (L : List ℕ) (i : ℕ) => L.getD i 0) :=
    (Primrec.option_casesOn Primrec.list_getElem? (const 0) snd.to₂).of_eq fun p => by
      cases h : p.1[p.2]? <;> simp [h, List.getD_eq_getElem?_getD]
  have hb_comp : Computable b :=
    hgetD_prim.to_comp.comp (Computable.fst.comp (hst_comp.comp Computable.succ)) Computable.id
  have hq_comp : Computable qseq :=
    hgetD_prim.to_comp.comp (Computable.snd.comp (hst_comp.comp Computable.succ)) Computable.id
  have hbq_lt : ∀ i, b i < qseq i := fun i => (hst_inv (i + 1)).2.2.2.2.1 i (Nat.lt_succ_self i)
  have hqb_lt : ∀ i, qseq i < b (i + 1) := fun i => by
    have h := (hst_inv (i + 2)).2.2.2.2.2 i (Nat.lt_succ_self (i + 1))
    rw [hq_at (i + 2) i (by omega), hb_at (i + 2) (i + 1) (by omega)] at h
    exact h
  have hb_mono : StrictMono b := strictMono_nat_of_lt_succ fun i => lt_trans (hbq_lt i) (hqb_lt i)
  have hq_mono : StrictMono qseq := strictMono_nat_of_lt_succ fun i => lt_trans (hqb_lt i) (hbq_lt (i + 1))
  have hS_comp : ComputablePred (fun q => q ∈ S) := computable_range_mem hq_comp hq_mono
  have hS_inf : S.Infinite := Set.infinite_range_of_injective hq_mono.injective
  -- Stage `s` specs for `b s` and `qseq s`.
  have hb_spec_s : ∀ s, okB ((s, (st s).2), b s) := fun s => by
    have hS_all : (st s).2.all isOddPrimeB = true := by
      rw [List.all_eq_true]; intro q hq; simpa [isOddPrimeB] using (hst_inv s).2.2.2.1 q hq
    have h := Nat.find_spec (hex_B_total (s, (st s).2))
    dsimp only [okB_total, okB_total_fn] at h
    rw [ite_eq_left hS_all] at h
    have hbs_eq : b s = pickB (s, (st s).2) := by
      dsimp only [b]; change ((st s).1 ++ [pickB (s, (st s).2)]).getD s 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [(hst_inv s).1]),
        (hst_inv s).1, Nat.sub_self]
      rfl
    exact hbs_eq ▸ h
  have hq_spec_s : ∀ s, okQ ((s, (st (s + 1)).1), pickQCode (s, (st (s + 1)).1)) ∧
      qseq s = (Nat.unpair (pickQCode (s, (st (s + 1)).1))).1 := fun s => by
    have hact_all : (activeIdx s).all (fun i => isPrimeB ((st (s + 1)).1.getD i 0)) = true := by
      rw [List.all_eq_true]; intro i hi
      simpa [isPrimeB] using (hst_inv (s + 1)).2.2.1 i (List.mem_range.mp (List.mem_filter.mp hi).1)
    have h := Nat.find_spec (hex_Q_total (s, (st (s + 1)).1))
    dsimp only [okQ_total, okQ_total_fn] at h
    rw [ite_eq_left hact_all] at h
    have hqs_eq : qseq s = (Nat.unpair (pickQCode (s, (st (s + 1)).1))).1 := by
      dsimp only [qseq]
      change ((st s).2 ++ [(Nat.unpair (pickQCode (s, (st (s + 1)).1))).1]).getD s 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [(hst_inv s).2.1]),
        (hst_inv s).2.1, Nat.sub_self]
      rfl
    exact ⟨h, hqs_eq⟩
  refine ⟨b, S, hb_comp, hb_mono, hS_comp, hS_inf, ?_, ?_, ?_, ?_, ?_⟩
  · -- Properties of `b i`
    intro i
    have hbi := hb_spec_s i
    refine ⟨hbi.1, hbi.2.2.1, ?_, ?_⟩
    · rintro ⟨j, hj⟩
      by_cases hji : j < i
      · have hlt : qseq j < b i := lt_of_lt_of_le (hqb_lt j) (hb_mono.monotone hji)
        omega
      · have hlt : b i < qseq j := lt_of_lt_of_le (hbq_lt i) (hq_mono.monotone (Nat.le_of_not_lt hji))
        omega
    · intro h2
      have htrue := (isPowMod_iff hbi.1.pos).mpr h2
      rw [hbi.2.2.2.1] at htrue
      exact Bool.false_ne_true htrue
  · -- Properties of `q ∈ S`
    rintro q ⟨s, rfl⟩
    obtain ⟨hqs, hq_eq⟩ := hq_spec_s s
    refine ⟨hq_eq ▸ hqs.1, hq_eq ▸ hqs.2.1, fun i hWi => ?_⟩
    by_cases his : i ≤ s
    · have hmem : i ∈ activeIdx s := by
        dsimp only [activeIdx, activeIdx_fn]
        rw [List.mem_filter]
        refine ⟨List.mem_range.mpr (by omega), ?_⟩
        by_contra hnot
        have htrue : W_stage s i = true := by cases h : W_stage s i <;> simp_all
        exact hWi ((hWs_iff i).mpr ⟨s, htrue⟩)
      have hall := List.all_eq_true.mp hqs.2.2.2.2.2.1 i hmem
      rw [hb_at (s + 1) i (by omega), ← hq_eq] at hall
      exact (isPowMod_iff (hb_spec_s i).1.pos).mp hall
    · have hsi : s < i := Nat.lt_of_not_ge his
      have hbi := hb_spec_s i
      have hmem_S : qseq s ∈ (st i).2 := by
        have hlen := (hst_inv i).2.1
        have hget : (st i).2.getD s 0 = qseq s := hq_at i s hsi
        rw [← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem (by omega)
      have hall := List.all_eq_true.mp hbi.2.2.2.2 (qseq s) hmem_S
      exact (isPowMod_iff hbi.1.pos).mp hall
  · -- Counting bound `Nat.card {q // q ∈ S ∧ q ≤ x} ≤ B x`
    exact card_le_B_of_strictMono hq_mono hB_mono fun s => by
      obtain ⟨hqs, hq_eq⟩ := hq_spec_s s
      exact hq_eq ▸ hqs.2.2.2.2.1
  · -- Reciprocal power summability `Summable (fun q : S => (q.val : ℝ) ^ (-η))`
    exact summable_rpow_of_pow_lt hq_mono fun s => by
      obtain ⟨hqs, hq_eq⟩ := hq_spec_s s
      exact hq_eq ▸ hqs.2.2.2.1
  · -- Infinitely many `q ∈ S` with `∃ z ∈ O, Algebra.norm ℚ (a + m * z) = q`
    intro K _ _ O hO_fin hO_full m hm a haO ha_cop hres_cond
    obtain ⟨req, hvalid, hreqM, hnorm_a, hreq_z⟩ :=
      exists_req_of_order O hO_fin hO_full m hm a haO ha_cop
    -- All finitely many `i` with `b i ∣ m ∧ W i` are enumerated by some stage `s₀`.
    have hfin_bad : {i : ℕ | b i ∣ m ∧ W i}.Finite := by
      have hsub : {i : ℕ | b i ∣ m ∧ W i} ⊆ Set.Iic m := fun i hi =>
        le_trans (hb_mono.id_le i) (Nat.le_of_dvd hm hi.1)
      exact (Set.finite_Iic m).subset hsub
    have hex_stage : ∀ i : hfin_bad.toFinset, ∃ s, W_stage s i.1 = true := fun i =>
      (hWs_iff i.1).mp (hfin_bad.mem_toFinset.mp i.2).2
    choose stg hstg using hex_stage
    let s₀ : ℕ := Finset.univ.sup stg
    -- For every `k : ℕ`, at stage `s := Nat.pair (Encodable.encode req) (s₀ + k)`, `reqReady` holds!
    have hhit : ∀ k : ℕ,
        let s := Nat.pair (Encodable.encode req) (s₀ + k)
        qseq s ∈ {q : ℕ | q ∈ S ∧ ∃ z ∈ O, Algebra.norm ℚ (a + (m : K) * z) = q} := by
      intro k
      set s := Nat.pair (Encodable.encode req) (s₀ + k)
      have hs_ge : s₀ ≤ s := le_trans (Nat.le_add_right s₀ k) (Nat.right_le_pair _ _)
      have hreq_s : reqAt s = some req := by
        simp only [reqAt, reqAt_fn, s, Nat.unpair_pair, Encodable.encodek]
      have hready_s : reqReady (s, (st (s + 1)).1) = true := by
        simp only [reqReady, reqReady_fn, show reqAt_fn s = some req from hreq_s,
          Bool.and_eq_true, hvalidReqB_iff, List.all_eq_true, Bool.or_eq_true, bne_iff_ne]
        refine ⟨hvalid, fun i hi => ?_⟩
        have hik : i < s + 1 := List.mem_range.mp (List.mem_filter.mp hi).1
        rw [hb_at (s + 1) i hik, hreqM]
        by_cases hdvd : b i ∣ m
        · right
          have hnotW : ¬ W i := by
            intro hWi
            have hmem : i ∈ hfin_bad.toFinset := hfin_bad.mem_toFinset.mpr ⟨hdvd, hWi⟩
            have hle : stg ⟨i, hmem⟩ ≤ s := le_trans (Finset.le_sup (Finset.mem_univ _)) hs_ge
            have htrue := hWs_mono _ _ _ hle (hstg ⟨i, hmem⟩)
            have hfalse := (List.mem_filter.mp hi).2
            simp [htrue] at hfalse
          obtain ⟨v, hv_norm, x, hx⟩ := hres_cond i hnotW hdvd
          have hv_eq : reqNorm req [] = v := by
            have h1 : (reqNorm req [] : ℚ) = (v : ℚ) := hnorm_a.symm.trans hv_norm
            exact_mod_cast h1
          rw [hv_eq]
          exact (isPowModInt_iff (hb_spec_s i).1.pos v).mpr ⟨x, hx⟩
        · left
          intro h0
          exact hdvd (Nat.dvd_of_mod_eq_zero h0)
      obtain ⟨hqs, hq_eq⟩ := hq_spec_s s
      have hbranch := hqs.2.2.2.2.2.2
      dsimp only [okQ, okQ_fn] at hbranch
      rw [ite_eq_left hready_s, show reqAt_fn s = some req from hreq_s] at hbranch
      cases hz : Encodable.decode (α := List ℤ) (Nat.unpair (pickQCode (s, (st (s + 1)).1))).2 with
      | none =>
        rw [hz] at hbranch
        exact False.elim hbranch
      | some zVec =>
        rw [hz] at hbranch
        obtain ⟨z, hzO, hz_norm⟩ := hreq_z zVec
        refine ⟨⟨s, rfl⟩, z, hzO, ?_⟩
        rw [hz_norm, hbranch, ← hq_eq]
        simp
    let f : ℕ → ℕ := fun k => qseq (Nat.pair (Encodable.encode req) (s₀ + k))
    have hf_inj : Function.Injective f := fun k1 k2 h => by
      have hpair : Nat.pair (Encodable.encode req) (s₀ + k1) = Nat.pair (Encodable.encode req) (s₀ + k2) :=
        hq_mono.injective h
      have h2 := congrArg (fun x => (Nat.unpair x).2) hpair
      simp only [Nat.unpair_pair] at h2
      omega
    exact (Set.infinite_range_of_injective hf_inj).mono (by rintro _ ⟨k, rfl⟩; exact hhit k)

end MainTheorem
