import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildRegular

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

namespace Build

open Polynomial Computable
def jet (g : A) : A × A :=
  g.foldr (fun q t => (q :: t.1,addA t.1 (mulA gen t.2))) ([],[])

lemma jetC : Computable jet := by
  have h : Computable fun t : A × ℚ × A × A =>
      (t.2.1 :: t.2.2.1,addA t.2.2.1 (mulA gen t.2.2.2)) :=
    (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd))).pair
      (addAC.comp (fst.comp (snd.comp snd)) (mulAC.comp (const gen) (snd.comp (snd.comp snd))))
  exact foldC Computable.id (const ([],[])) h.to₂

lemma jet_spec (g : A) : (jet g).1 = g ∧ pol (jet g).2 = derivative (pol g) := by
  induction g with
  | nil => simp [jet,pol]
  | cons q g ih =>
    change q :: (jet g).1 = q :: g ∧ pol (addA (jet g).1 (mulA gen (jet g).2)) = _
    rw [ih.1,pol_addA,pol_mulA,ih.2,pol_gen,pol_cons]
    simp [derivative_mul,add_comm,mul_comm]

variable (T : Ops)
def discCheck (g : A) (d : ℕ) := denom T g [T.inv g (jet g).2] d

lemma discC : Computable₂ (discCheck T) :=
  (denomC T fst (list_cons.comp (T.invC.comp fst (snd.comp (jetC.comp fst))) (const [])) snd).to₂

variable {T} {F : Type} [Field F] [NumberField F] {g : A} {a : F}

lemma disc_exists (T : Ops) (ha : valid a g) : ∃ d, discCheck T g d = true :=
  denom_exists T ha _

lemma discr_bound (ha : valid a g) (ht : IsIntegral ℤ a) {d : ℕ}
    (hd : discCheck T g d = true) :
    (discr F).natAbs ≤ d^(T.deg g) := by
  obtain ⟨hd,hx⟩ := (denom_iff ha).mp hd
  have hi := hx _ List.mem_cons_self
  rw [T.inv_spec a ha,val,(jet_spec g).2,← div_eq_mul_inv] at hi
  let pb := RankPlane.genBasis a ha
  have hw := (RankPlane.gen_weight pb ht).2
  have he : RankPlane.weight pb = aeval a (derivative (pol g)) := by
    rw [RankPlane.weight,show pb.gen = a by rfl,ha.1]
  have h := RankPlane.disc_bound pb ht hw d hd (by rw [he];exact hi)
  rw [T.deg_eq,← show Module.finrank ℚ F = (pol g).natDegree from RankPlane.dim_eq ha]
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

end Build

end
end PRank
