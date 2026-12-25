import Mathlib
import Conjectures.CenterManuscripts.QuarticUniversalRelations.DprmCore.BrFinal
import Conjectures.CenterManuscripts.QuarticUniversalRelations.Hyp
import Conjectures.CenterManuscripts.QuarticUniversalRelations.Pairing

/-!
Manuscript Thm 3.2 from Thm 2.1. Take the universal Diophantine pair `U` (DPRM, T4),
let `K1` be the set of `p` with `U(bfst p, bsnd p)` solvable, write `K1` as a
quadratic integer system `H` (DPRM, T3) and feed `H` to quartic-system-fibres.
A relation `V` of arity k is reduced to `U` through the iterated pairing
polynomial: `V n` iff `U(i, pn n)` iff `K1 (bn i (pn n))`.
-/

namespace QUR

theorem main (hq : QsfHyp) : Target := by
  classical
  unfold QsfHyp at hq
  unfold Target
  obtain ⟨mU, U, hUniv, hURE⟩ := DprmCore.dprm_universal'
  let K1 : (Fin 1 → ℕ) → Prop := fun v =>
    ∃ t : Fin mU → ℕ, MvPolynomial.eval (DprmCore.asg ![bfst (v 0), bsnd (v 0)] t) U = 0
  have hc : Computable fun v : Fin 1 → ℕ => Nat.pair (bfst (v 0)) (bsnd (v 0)) := by
    have h0 : Primrec fun v : Fin 1 → ℕ => v 0 :=
      Primrec.fin_app.comp Primrec.id (Primrec.const 0)
    exact (Primrec₂.natPair.comp (bfst_primrec.comp h0) (bsnd_primrec.comp h0)).to_comp
  have hK1 : REPred K1 := by
    have h1 : REPred fun v : Fin 1 → ℕ =>
        (fun p : ℕ => ∃ t : Fin mU → ℕ,
          MvPolynomial.eval (DprmCore.asg ![p.unpair.1, p.unpair.2] t) U = 0)
          (Nat.pair (bfst (v 0)) (bsnd (v 0))) := Partrec.comp hURE hc
    refine REPred.of_eq h1 fun v => ?_
    simp only [Nat.unpair_pair, K1]
  obtain ⟨mq, Qs, hdeg, hQs⟩ := DprmCore.dprm_quad' 1 K1 hK1
  let σ : Fin 1 ⊕ Fin mq → Fin (mq + 1) := Sum.elim (fun _ => 0) Fin.succ
  let H : Finset (MvPolynomial (Fin (mq + 1)) ℤ) := (Qs.map (MvPolynomial.rename σ)).toFinset
  have hmemH : ∀ g, g ∈ H ↔ ∃ q ∈ Qs, MvPolynomial.rename σ q = g := by
    intro g
    simp only [H, List.mem_toFinset, List.mem_map]
  have hHdeg : ∀ g ∈ H, g.totalDegree ≤ 2 := by
    intro g hg
    obtain ⟨q, hq', rfl⟩ := (hmemH g).1 hg
    exact (MvPolynomial.totalDegree_rename_le σ q).trans (hdeg q hq')
  have hK : ∀ e : ℕ, K1 ![e] ↔
      ∃ z : Fin (mq + 1) → ℤ, z 0 = (e : ℤ) ∧ ∀ g ∈ H, MvPolynomial.eval z g = 0 := by
    intro e
    rw [hQs]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨Fin.cons (e : ℤ) t, rfl, ?_⟩
      intro g hg
      obtain ⟨q, hq', rfl⟩ := (hmemH g).1 hg
      rw [MvPolynomial.eval_rename]
      convert ht q hq' using 3
      funext x
      rcases x with x | x
      · fin_cases x
        simp [σ]
      · simp [σ]
    · rintro ⟨z, hz0, hz⟩
      refine ⟨fun j => z j.succ, fun q hq' => ?_⟩
      have h2 := hz (MvPolynomial.rename σ q) ((hmemH _).2 ⟨q, hq', rfl⟩)
      rw [MvPolynomial.eval_rename] at h2
      convert h2 using 3
      funext x
      rcases x with x | x
      · fin_cases x
        simp [σ, hz0]
      · simp [σ]
  obtain ⟨A, hFG, hQ, hrest⟩ := hq mq H hHdeg
  refine ⟨A, hFG, hQ, ?_⟩
  dsimp only at hrest ⊢
  obtain ⟨f, hf, hD⟩ := hrest
  refine ⟨f, hf, ?_⟩
  intro k V hV
  have hV' : Partrec fun a => Part.assert (V a) fun _ => Part.some () := hV
  have hW : REPred fun e => V (dec k e) := Partrec.comp hV' (dec_primrec k).to_comp
  obtain ⟨i, hi⟩ := hUniv _ hW
  let G : MvPolynomial (Fin k) ℤ := bp (MvPolynomial.C (i : ℤ)) (pp k)
  refine ⟨G, ?_⟩
  intro w n hwn
  have e1 : MvPolynomial.aeval (fun j => (w j).val) G =
      ((MvPolynomial.aeval w G : A) : RatFunc ℚ) :=
    (MvPolynomial.comp_aeval_apply w A.val G).symm
  have eG : MvPolynomial.eval (fun j => (n j : ℤ)) G = (bn i (pn k n) : ℤ) := by
    simp only [G, bp, map_add, map_pow, MvPolynomial.eval_C, eval_pp, bn]
    push_cast
    ring
  have e2 : f (MvPolynomial.aeval w G) = ((bn i (pn k n) : ℤ) : ℚ) := by
    rw [MvPolynomial.map_aeval, RingHom.ext_int (f.comp (algebraMap ℤ A)) (Int.castRingHom ℚ)]
    have hw : (fun j => f (w j)) = fun j => (((n j : ℤ)) : ℚ) := by
      funext j
      rw [hwn j, Int.cast_natCast]
    rw [hw, eval₂Hom_intCast, eG]
  rw [e1, hD]
  have step1 : V n ↔ K1 ![bn i (pn k n)] := by
    have h3 := hi (pn k n)
    rw [dec_pn] at h3
    rw [h3]
    simp only [K1, Matrix.cons_val_zero, bfst_bn, bsnd_bn]
  rw [step1, hK, e2]
  constructor
  · rintro ⟨z, hz0, hz⟩
    exact ⟨z, by rw [hz0], hz⟩
  · rintro ⟨z, hz0, hz⟩
    exact ⟨z, by exact_mod_cast hz0, hz⟩

end QUR
