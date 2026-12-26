import Mathlib

open Encodable

theorem hqqE_encode_toSum (z : ℤ) : encode (Equiv.intEquivNatSumNat z) = encode z := by
  cases z <;> rfl

theorem hqqE_prim_toSum : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun z => (hqqE_encode_toSum z).symm)

theorem hqqE_prim_ofSum : Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun s => by
    rw [← hqqE_encode_toSum, Equiv.apply_symm_apply])

theorem hqqE_prim_pos : Primrec (fun z : ℤ => z.toNat) :=
  (Primrec.sumCasesOn hqqE_prim_toSum (Primrec₂.right : Primrec₂ fun (_ : ℤ) (m : ℕ) => m)
    (Primrec₂.const 0 : Primrec₂ fun (_ : ℤ) (_ : ℕ) => (0 : ℕ))).of_eq fun z => by
    cases z <;> rfl

theorem hqqE_prim_neg : Primrec (fun z : ℤ => (-z).toNat) :=
  (Primrec.sumCasesOn hqqE_prim_toSum (Primrec₂.const 0 : Primrec₂ fun (_ : ℤ) (_ : ℕ) => (0 : ℕ))
    (Primrec.succ.comp₂ Primrec₂.right : Primrec₂ fun (_ : ℤ) (m : ℕ) => m.succ)).of_eq fun z => by
    rcases z with m | m
    · show (0 : ℕ) = (-(Int.ofNat m)).toNat
      simp
    · rfl

theorem hqqE_prim_subNat : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) :=
  (hqqE_prim_ofSum.comp (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (Primrec.sumInr.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
      (Primrec.const 1))))).of_eq fun p => by
    rcases p with ⟨a, b⟩
    dsimp only
    split_ifs with h
    · simp [Equiv.intEquivNatSumNat]
      omega
    · simp [Equiv.intEquivNatSumNat, Int.negSucc_eq]
      omega

theorem hqqE_prim_mul : Primrec₂ (fun a b : ℤ => a * b) :=
  (hqqE_prim_subNat.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (hqqE_prim_pos.comp Primrec.fst)
      (hqqE_prim_pos.comp Primrec.snd)) (Primrec.nat_mul.comp (hqqE_prim_neg.comp Primrec.fst)
      (hqqE_prim_neg.comp Primrec.snd)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (hqqE_prim_pos.comp Primrec.fst)
      (hqqE_prim_neg.comp Primrec.snd)) (Primrec.nat_mul.comp (hqqE_prim_neg.comp Primrec.fst)
      (hqqE_prim_pos.comp Primrec.snd)))).of_eq fun p => by
    rcases p with ⟨a, b⟩
    have ha := Int.toNat_sub_toNat_neg a
    have hb := Int.toNat_sub_toNat_neg b
    dsimp only
    push_cast
    linear_combination ((b.toNat : ℤ) - ((-b).toNat : ℤ)) * ha + a * hb

theorem hqqE_prim_add : Primrec₂ (fun a b : ℤ => a + b) :=
  (hqqE_prim_subNat.comp
    (Primrec.nat_add.comp (hqqE_prim_pos.comp Primrec.fst) (hqqE_prim_pos.comp Primrec.snd))
    (Primrec.nat_add.comp (hqqE_prim_neg.comp Primrec.fst)
      (hqqE_prim_neg.comp Primrec.snd))).of_eq fun p => by
    rcases p with ⟨a, b⟩
    have ha := Int.toNat_sub_toNat_neg a
    have hb := Int.toNat_sub_toNat_neg b
    dsimp only
    push_cast
    linear_combination ha + hb

theorem hqqE_prim_cast : Primrec (fun n : ℕ => (n : ℤ)) :=
  (hqqE_prim_ofSum.comp Primrec.sumInl).of_eq fun _ => rfl

/-- numerator of the value of variable `i` (encoded as `num / (den + 1)`) -/
def hqqE_vn (n : ℕ) (l : List (ℤ × ℕ)) (i : ℕ) : ℤ :=
  if i < n then (l.getD i (0, 0)).1 else 0

/-- denominator of the value of variable `i` -/
def hqqE_vd (n : ℕ) (l : List (ℤ × ℕ)) (i : ℕ) : ℤ :=
  if i < n then ((l.getD i (0, 0)).2 : ℤ) + 1 else 1

def hqqE_tn (n : ℕ) (l : List (ℤ × ℕ)) (w : List ℕ) : ℤ :=
  w.foldr (fun i acc => hqqE_vn n l i * acc) 1

def hqqE_td (n : ℕ) (l : List (ℤ × ℕ)) (w : List ℕ) : ℤ :=
  w.foldr (fun i acc => hqqE_vd n l i * acc) 1

def hqqE_sf (n : ℕ) (l : List (ℤ × ℕ)) (p : List (ℤ × List ℕ)) : ℤ × ℤ :=
  p.foldr (fun t acc => (t.1 * hqqE_tn n l t.2 * acc.2 + acc.1 * hqqE_td n l t.2,
    hqqE_td n l t.2 * acc.2)) (0, 1)

section prim

variable {α : Type} [Primcodable α]

theorem hqqE_vn_prim {n : α → ℕ} {l : α → List (ℤ × ℕ)} {i : α → ℕ} (hn : Primrec n)
    (hl : Primrec l) (hi : Primrec i) : Primrec fun a => hqqE_vn (n a) (l a) (i a) :=
  (Primrec.ite (Primrec.nat_lt.comp hi hn)
    (Primrec.fst.comp ((Primrec.list_getD ((0 : ℤ), (0 : ℕ))).comp hl hi))
    (Primrec.const (0 : ℤ))).of_eq fun _ => rfl

theorem hqqE_vd_prim {n : α → ℕ} {l : α → List (ℤ × ℕ)} {i : α → ℕ} (hn : Primrec n)
    (hl : Primrec l) (hi : Primrec i) : Primrec fun a => hqqE_vd (n a) (l a) (i a) :=
  (Primrec.ite (Primrec.nat_lt.comp hi hn)
    (hqqE_prim_add.comp (hqqE_prim_cast.comp
      (Primrec.snd.comp ((Primrec.list_getD ((0 : ℤ), (0 : ℕ))).comp hl hi)))
      (Primrec.const (1 : ℤ)))
    (Primrec.const (1 : ℤ))).of_eq fun _ => rfl

theorem hqqE_tn_prim {n : α → ℕ} {l : α → List (ℤ × ℕ)} {w : α → List ℕ} (hn : Primrec n)
    (hl : Primrec l) (hw : Primrec w) : Primrec fun a => hqqE_tn (n a) (l a) (w a) := by
  have hh : Primrec₂ fun (a : α) (q : ℕ × ℤ) => hqqE_vn (n a) (l a) q.1 * q.2 :=
    hqqE_prim_mul.comp (hqqE_vn_prim (hn.comp Primrec.fst) (hl.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldr hw (Primrec.const (1 : ℤ)) hh).of_eq fun _ => rfl

theorem hqqE_td_prim {n : α → ℕ} {l : α → List (ℤ × ℕ)} {w : α → List ℕ} (hn : Primrec n)
    (hl : Primrec l) (hw : Primrec w) : Primrec fun a => hqqE_td (n a) (l a) (w a) := by
  have hh : Primrec₂ fun (a : α) (q : ℕ × ℤ) => hqqE_vd (n a) (l a) q.1 * q.2 :=
    hqqE_prim_mul.comp (hqqE_vd_prim (hn.comp Primrec.fst) (hl.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldr hw (Primrec.const (1 : ℤ)) hh).of_eq fun _ => rfl

theorem hqqE_sf_prim {n : α → ℕ} {l : α → List (ℤ × ℕ)} {p : α → List (ℤ × List ℕ)}
    (hn : Primrec n) (hl : Primrec l) (hp : Primrec p) :
    Primrec fun a => hqqE_sf (n a) (l a) (p a) := by
  have htn : Primrec fun (q : α × ((ℤ × List ℕ) × (ℤ × ℤ))) =>
      hqqE_tn (n q.1) (l q.1) q.2.1.2 :=
    hqqE_tn_prim (hn.comp Primrec.fst) (hl.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have htd : Primrec fun (q : α × ((ℤ × List ℕ) × (ℤ × ℤ))) =>
      hqqE_td (n q.1) (l q.1) q.2.1.2 :=
    hqqE_td_prim (hn.comp Primrec.fst) (hl.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hc : Primrec fun (q : α × ((ℤ × List ℕ) × (ℤ × ℤ))) => q.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hA : Primrec fun (q : α × ((ℤ × List ℕ) × (ℤ × ℤ))) => q.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hB : Primrec fun (q : α × ((ℤ × List ℕ) × (ℤ × ℤ))) => q.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hh : Primrec₂ fun (a : α) (q : (ℤ × List ℕ) × (ℤ × ℤ)) =>
      (q.1.1 * hqqE_tn (n a) (l a) q.1.2 * q.2.2 + q.2.1 * hqqE_td (n a) (l a) q.1.2,
        hqqE_td (n a) (l a) q.1.2 * q.2.2) :=
    Primrec.pair
      (hqqE_prim_add.comp (hqqE_prim_mul.comp (hqqE_prim_mul.comp hc htn) hB)
        (hqqE_prim_mul.comp hA htd))
      (hqqE_prim_mul.comp htd hB)
  exact (Primrec.list_foldr hp (Primrec.const ((0 : ℤ), (1 : ℤ))) hh).of_eq fun _ => rfl

end prim

theorem hqqE_re :
    REPred fun d : ℕ × List (ℤ × List ℕ) => ∃ l : List (ℤ × ℕ), (hqqE_sf d.1 l d.2).1 = 0 := by
  have hc : PrimrecPred fun q : ((ℕ × List (ℤ × List ℕ)) × ℕ) × List (ℤ × ℕ) =>
      (hqqE_sf q.1.1.1 q.2 q.1.1.2).1 = 0 :=
    Primrec.eq.comp (Primrec.fst.comp (hqqE_sf_prim
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))) (Primrec.const (0 : ℤ))
  have hg : Primrec fun q : ((ℕ × List (ℤ × List ℕ)) × ℕ) × List (ℤ × ℕ) =>
      if (hqqE_sf q.1.1.1 q.2 q.1.1.2).1 = 0 then some q.2 else none :=
    Primrec.ite hc (Primrec.option_some.comp Primrec.snd)
      (Primrec.const (none : Option (List (ℤ × ℕ))))
  have hf : Primrec₂ fun (d : ℕ × List (ℤ × List ℕ)) (k : ℕ) =>
      (decode (α := List (ℤ × ℕ)) k).bind fun l =>
        if (hqqE_sf d.1 l d.2).1 = 0 then some l else none :=
    Primrec.option_bind (Primrec.decode.comp Primrec.snd) hg
  refine (Partrec.rfindOpt hf.to_comp).dom_re.of_eq fun d => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨k, l, hl⟩
    refine ⟨l, ?_⟩
    simp only [Option.mem_def, Option.bind_eq_some_iff] at hl
    obtain ⟨l', _, hl'⟩ := hl
    split_ifs at hl' with h
    · cases hl'
      exact h
  · rintro ⟨l, hl⟩
    exact ⟨encode l, l, by simp [hl]⟩

theorem hqqE_aeval (n : ℕ) (p : List (ℤ × List ℕ)) (x : Fin n → ℚ) :
    MvPolynomial.aeval x ((p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i =>
      if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum)
    = (p.map fun t => (t.1 : ℚ) * (t.2.map fun i => if h : i < n then x ⟨i, h⟩ else 0).prod).sum := by
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [map_mul, MvPolynomial.aeval_C, map_list_prod, List.map_map]
    have e : (⇑(MvPolynomial.aeval x) ∘ fun i => if h : i < n then
        (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0) =
        fun i => if h : i < n then x ⟨i, h⟩ else 0 := by
      funext i
      simp only [Function.comp_apply]
      split_ifs <;> simp
    rw [e]
    rfl

section math

variable (n : ℕ) (l : List (ℤ × ℕ)) (x : Fin n → ℚ)
  (hx : ∀ i : Fin n, x i = ((l.getD i (0, 0)).1 : ℚ) / (((l.getD i (0, 0)).2 : ℚ) + 1))

include hx in
theorem hqqE_v_eq (i : ℕ) :
    (hqqE_vn n l i : ℚ) = (if h : i < n then x ⟨i, h⟩ else 0) * hqqE_vd n l i ∧
      0 < hqqE_vd n l i := by
  unfold hqqE_vn hqqE_vd
  split_ifs with h
  · rw [hx ⟨i, h⟩]
    refine ⟨?_, by positivity⟩
    have : ((l.getD i (0, 0)).2 : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  · simp

include hx in
theorem hqqE_t_eq (w : List ℕ) :
    (hqqE_tn n l w : ℚ) = (w.map fun i => if h : i < n then x ⟨i, h⟩ else 0).prod * hqqE_td n l w ∧
      0 < hqqE_td n l w := by
  induction w with
  | nil => simp [hqqE_tn, hqqE_td]
  | cons i w ih =>
    obtain ⟨h1, h2⟩ := hqqE_v_eq n l x hx i
    obtain ⟨ih1, ih2⟩ := ih
    have e1 : hqqE_tn n l (i :: w) = hqqE_vn n l i * hqqE_tn n l w := rfl
    have e2 : hqqE_td n l (i :: w) = hqqE_vd n l i * hqqE_td n l w := rfl
    rw [e1, e2, List.map_cons, List.prod_cons]
    refine ⟨?_, mul_pos h2 ih2⟩
    push_cast
    rw [h1, ih1]
    ring

include hx in
theorem hqqE_s_eq (p : List (ℤ × List ℕ)) :
    ((hqqE_sf n l p).1 : ℚ) = (p.map fun t => (t.1 : ℚ) *
      (t.2.map fun i => if h : i < n then x ⟨i, h⟩ else 0).prod).sum * (hqqE_sf n l p).2 ∧
      0 < (hqqE_sf n l p).2 := by
  induction p with
  | nil => simp [hqqE_sf]
  | cons t p ih =>
    obtain ⟨h1, h2⟩ := hqqE_t_eq n l x hx t.2
    obtain ⟨ih1, ih2⟩ := ih
    have e : hqqE_sf n l (t :: p) = (t.1 * hqqE_tn n l t.2 * (hqqE_sf n l p).2 +
        (hqqE_sf n l p).1 * hqqE_td n l t.2, hqqE_td n l t.2 * (hqqE_sf n l p).2) := rfl
    rw [e, List.map_cons, List.sum_cons]
    refine ⟨?_, mul_pos h2 ih2⟩
    push_cast
    rw [h1, ih1]
    ring

end math

theorem hqqE_iff (n : ℕ) (p : List (ℤ × List ℕ)) :
    (∃ x : Fin n → ℚ, (p.map fun t => (t.1 : ℚ) *
      (t.2.map fun i => if h : i < n then x ⟨i, h⟩ else 0).prod).sum = 0) ↔
      ∃ l : List (ℤ × ℕ), (hqqE_sf n l p).1 = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨List.ofFn fun i => ((x i).num, (x i).den - 1), ?_⟩
    have hrep : ∀ i : Fin n, x i =
        (((List.ofFn fun i => ((x i).num, (x i).den - 1)).getD i (0, 0)).1 : ℚ) /
          ((((List.ofFn fun i => ((x i).num, (x i).den - 1)).getD i (0, 0)).2 : ℚ) + 1) := by
      intro i
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp only [List.getElem_ofFn]
      have h1 : (x i).den - 1 + 1 = (x i).den := Nat.sub_add_cancel (x i).pos
      have h2 : (((x i).den - 1 : ℕ) : ℚ) + 1 = (x i).den := by exact_mod_cast h1
      rw [h2, Rat.num_div_den]
    obtain ⟨h1, -⟩ := hqqE_s_eq n _ x hrep p
    rw [hx, zero_mul] at h1
    exact_mod_cast h1
  · rintro ⟨l, hl⟩
    refine ⟨fun i => ((l.getD i (0, 0)).1 : ℚ) / (((l.getD i (0, 0)).2 : ℚ) + 1), ?_⟩
    obtain ⟨h1, h2⟩ := hqqE_s_eq n l _ (fun i => rfl) p
    rw [hl] at h1
    have h3 : ((hqqE_sf n l p).2 : ℚ) ≠ 0 := by exact_mod_cast h2.ne'
    push_cast at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right h3

theorem hqqE_main : REPred (fun d : ℕ × List (ℤ × List ℕ) => ∃ x : Fin d.1 → ℚ,
    MvPolynomial.aeval x ((d.2.map fun t => MvPolynomial.C t.1 * (t.2.map fun i =>
      if h : i < d.1 then (MvPolynomial.X (⟨i,h⟩ : Fin d.1) : MvPolynomial (Fin d.1) ℤ)
      else 0).prod).sum) = 0) :=
  hqqE_re.of_eq fun d => by
    simp only [hqqE_aeval]
    exact (hqqE_iff d.1 d.2).symm

theorem Conjectures.CenterManuscripts.HqqEnumeration : (by
  classical
  exact let C := List (ℤ × List ℕ); let poly := fun (n : ℕ) (p : C) => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; let Q := fun d : ℕ × C => ∃ x : Fin d.1 → ℚ, MvPolynomial.aeval x (poly d.1 d.2) = 0; REPred Q) := by
  exact hqqE_main
